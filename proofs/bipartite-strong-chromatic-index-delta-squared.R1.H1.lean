import OMAReductions.R_bipartite_strong_chromatic_index_delta_squared_R1

-- Step bipartite-strong-chromatic-index-delta-squared.R1.H1: hypothesis H1 of reduction bipartite-strong-chromatic-index-delta-squared.R1
-- Credit: @Nyovelt

namespace BipartiteStrongChromaticIndexH1

open SimpleGraph OMA.S_bipartite_strong_chromatic_index_delta_squared
  OMA.R_bipartite_strong_chromatic_index_delta_squared_R1

section Helpers

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma mod_succ_eq {k L : ℕ} (hk : k < L) :
    (k + 1) % L = if k + 1 < L then k + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : k + 1 = L := by omega
    rw [this, Nat.mod_self]

private lemma mod_add_two_eq {k L : ℕ} (hk : k < L) (hL : 2 ≤ L) :
    (k + 2) % L = if k + 2 < L then k + 2 else k + 2 - L := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def walkSeq {V : Type*} (f : V → V → V) (v₀ v₁ : V) : ℕ → V
  | 0 => v₀
  | 1 => v₁
  | k + 2 => f (walkSeq f v₀ v₁ (k + 1)) (walkSeq f v₀ v₁ k)

private lemma colorable_of_bipartite_fn {V : Type} [Fintype V]
    (G : SimpleGraph V) (bip : G.Coloring (Fin 2)) (k : ℕ)
    (col : V → V → Fin k)
    (hcol : ∀ a₁ b₁ a₂ b₂, bip a₁ = 0 → G.Adj a₁ b₁ → bip a₂ = 0 → G.Adj a₂ b₂ →
      (a₁, b₁) ≠ (a₂, b₂) → G.Adj a₁ b₂ → col a₁ b₁ ≠ col a₂ b₂) :
    strongChromaticIndex G ≤ (k : ℕ∞) := by
  classical
  have hrep : ∀ e : G.edgeSet, ∃ p : V × V,
      bip p.1 = 0 ∧ bip p.2 = 1 ∧ G.Adj p.1 p.2 ∧ (e : Sym2 V) = s(p.1, p.2) := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      have hne : bip u ≠ bip v := bip.valid hadj
      rcases fin2_cases (bip u) with hu | hu <;>
      rcases fin2_cases (bip v) with hv | hv
      · exact (hne (hu.trans hv.symm)).elim
      · exact ⟨(u, v), hu, hv, hadj, rfl⟩
      · exact ⟨(v, u), hv, hu, hadj.symm, Sym2.eq_swap⟩
      · exact (hne (hu.trans hv.symm)).elim
  let rep : G.edgeSet → V × V := fun e => Classical.choose (hrep e)
  have hrep_spec : ∀ e, bip (rep e).1 = 0 ∧ bip (rep e).2 = 1 ∧
      G.Adj (rep e).1 (rep e).2 ∧ (e : Sym2 V) = s((rep e).1, (rep e).2) :=
    fun e => Classical.choose_spec (hrep e)
  refine SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk
    (fun e => col (rep e).1 (rep e).2) ?_⟩
  intro e₁ e₂ hconf
  obtain ⟨hne, u, hu, v, hv, huv⟩ := hconf
  obtain ⟨ha₁, hb₁, hadj₁, he₁⟩ := hrep_spec e₁
  obtain ⟨ha₂, hb₂, hadj₂, he₂⟩ := hrep_spec e₂
  have hne_pair : ((rep e₁).1, (rep e₁).2) ≠ ((rep e₂).1, (rep e₂).2) := by
    intro heq
    apply hne
    apply Subtype.ext
    rw [he₁, he₂]
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    rw [h1, h2]
  rw [he₁, Sym2.mem_iff] at hu
  rw [he₂, Sym2.mem_iff] at hv
  have hcross : G.Adj (rep e₁).1 (rep e₂).2 ∨ G.Adj (rep e₂).1 (rep e₁).2 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rcases huv with heq | h
      · exact Or.inl (heq ▸ hadj₂)
      · exact (bip.valid h (ha₁.trans ha₂.symm)).elim
    · rcases huv with heq | h
      · exfalso; rw [heq] at ha₁; exact absurd (ha₁.symm.trans hb₂) (by decide)
      · exact Or.inl h
    · rcases huv with heq | h
      · exfalso; rw [heq] at hb₁; exact absurd (ha₂.symm.trans hb₁) (by decide)
      · exact Or.inr h.symm
    · rcases huv with heq | h
      · exact Or.inl (heq ▸ hadj₁)
      · exact (bip.valid h (hb₁.trans hb₂.symm)).elim
  rcases hcross with h | h
  · exact hcol _ _ _ _ ha₁ hadj₁ ha₂ hadj₂ hne_pair h
  · exact (hcol _ _ _ _ ha₂ hadj₂ ha₁ hadj₁ (Ne.symm hne_pair) h).symm

private lemma card_filter_eq_add_sub {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (S : Finset α)
    (h : ∀ x, x ∉ S → (P x ↔ Q x)) :
    (Finset.univ.filter P).card + (S.filter Q).card =
    (Finset.univ.filter Q).card + (S.filter P).card := by
  have h1 : (Finset.univ.filter P).card = (S.filter P).card + (Sᶜ.filter P).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_compl]
      tauto
    · exact Finset.disjoint_filter_filter disjoint_compl_right
  have h2 : (Finset.univ.filter Q).card = (S.filter Q).card + (Sᶜ.filter Q).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_compl]
      tauto
    · exact Finset.disjoint_filter_filter disjoint_compl_right
  have heq : Sᶜ.filter P = Sᶜ.filter Q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_compl]
    exact ⟨fun ⟨hx, hp⟩ => ⟨hx, (h x hx).mp hp⟩, fun ⟨hx, hq⟩ => ⟨hx, (h x hx).mpr hq⟩⟩
  rw [h1, h2, heq]
  omega

private lemma colorable_three_of_deg_le_two {V : Type} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hdeg : ∀ v, Γ.degree v ≤ 2) :
    ∃ f : V → Fin 3, ∀ u v, Γ.Adj u v → f u ≠ f v := by
  have haux : ∀ S : Finset V, ∃ f : V → Fin 3,
      ∀ u ∈ S, ∀ v ∈ S, Γ.Adj u v → f u ≠ f v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert x S hx ih =>
      obtain ⟨f, hf⟩ := ih
      let used : Finset (Fin 3) := (Γ.neighborFinset x ∩ S).image f
      have hcard : used.card < (Finset.univ : Finset (Fin 3)).card := by
        calc used.card ≤ (Γ.neighborFinset x ∩ S).card := Finset.card_image_le
          _ ≤ (Γ.neighborFinset x).card := Finset.card_le_card Finset.inter_subset_left
          _ = Γ.degree x := Γ.card_neighborFinset_eq_degree x
          _ ≤ 2 := hdeg x
          _ < 3 := by decide
          _ = (Finset.univ : Finset (Fin 3)).card := by decide
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update f x c, ?_⟩
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact (Γ.loopless.irrefl _ hadj).elim
      · have hvu : v ≠ u := fun h => hx (h ▸ hvS)
        simp only [Function.update_self, Function.update_of_ne hvu]
        intro hEq
        apply hc
        exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
          ⟨(Γ.mem_neighborFinset u v).mpr hadj, hvS⟩, hEq.symm⟩
      · have huv : u ≠ v := fun h => hx (h ▸ huS)
        simp only [Function.update_self, Function.update_of_ne huv]
        intro hEq
        apply hc
        exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
          ⟨(Γ.mem_neighborFinset v u).mpr hadj.symm, huS⟩, hEq⟩
      · have hux : u ≠ x := fun h => hx (h ▸ huS)
        have hvx : v ≠ x := fun h => hx (h ▸ hvS)
        simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
        exact hf u huS v hvS hadj
  obtain ⟨f, hf⟩ := haux Finset.univ
  exact ⟨f, fun u v hadj => hf u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩

end Helpers

section SmallDegrees

private lemma case_zero {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hreg : G.IsRegularOfDegree 0) :
    strongChromaticIndex G ≤ ((0 ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨bip⟩ := hBip
  have hno : ∀ u v, ¬ G.Adj u v := by
    intro u v hadj
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    have hcard : (G.neighborFinset u).card = 0 := by
      rw [G.card_neighborFinset_eq_degree, hreg u]
    exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard ▸ hmem)
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | _ u v => exact hno u v he⟩
  refine SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk
    (fun e => (hempty.false e).elim) (fun {e} _ _ => (hempty.false e).elim)⟩

private lemma case_one {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hreg : G.IsRegularOfDegree 1) :
    strongChromaticIndex G ≤ ((1 ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨bip⟩ := hBip
  refine colorable_of_bipartite_fn G bip 1 (fun _ _ => 0) ?_
  intro a₁ b₁ a₂ b₂ _ hadj₁ _ hadj₂ hne hcross
  have hb : b₁ = b₂ := by
    have hcard : (G.neighborFinset a₁).card = 1 := by
      rw [G.card_neighborFinset_eq_degree, hreg a₁]
    exact Finset.card_le_one.mp hcard.le b₁
      ((G.mem_neighborFinset a₁ b₁).mpr hadj₁) b₂
      ((G.mem_neighborFinset a₁ b₂).mpr hcross)
  have ha : a₁ = a₂ := by
    have hcard : (G.neighborFinset b₂).card = 1 := by
      rw [G.card_neighborFinset_eq_degree, hreg b₂]
    exact Finset.card_le_one.mp hcard.le a₁
      ((G.mem_neighborFinset b₂ a₁).mpr hcross.symm) a₂
      ((G.mem_neighborFinset b₂ a₂).mpr hadj₂.symm)
  exact (hne (by rw [ha, hb])).elim

private def cycleColorNat (L k : ℕ) : ℕ :=
  if L = 4 then k % 4
  else if L % 3 = 0 then k % 3
  else if L % 3 = 1 then
    if k < L - 4 then k % 3
    else if k = L - 4 then 3
    else if k = L - 3 then 0
    else if k = L - 2 then 1
    else 3
  else
    if k < L - 5 then k % 3
    else if k = L - 5 then 3
    else if k = L - 4 then 0
    else if k = L - 3 then 1
    else if k = L - 2 then 2
    else 3

private lemma cycleColorNat_lt (L k : ℕ) : cycleColorNat L k < 4 := by
  unfold cycleColorNat
  split_ifs <;> omega

private def cycleColor (L k : ℕ) : Fin 4 :=
  ⟨cycleColorNat L k, cycleColorNat_lt L k⟩

private lemma cycleColorNat_ne_step_mod1 (L k s : ℕ) (hL10 : 10 ≤ L) (h1 : L % 3 = 1)
    (hk : k < L) (hs : s = 1 ∨ s = 2) (hw : k + s < L) :
    (if k < L - 4 then k % 3 else if k = L - 4 then 3 else if k = L - 3 then 0 else if k = L - 2 then 1 else 3) ≠
    (if k + s < L - 4 then (k + s) % 3 else if k + s = L - 4 then 3 else if k + s = L - 3 then 0 else if k + s = L - 2 then 1 else 3) := by
  by_cases hlt : k + s < L - 4
  · rw [if_pos (by omega : k < L - 4), if_pos hlt]; omega
  · have hks : k = L - 6 ∨ k = L - 5 ∨ k = L - 4 ∨ k = L - 3 ∨ k = L - 2 := by omega
    rcases hs with rfl | rfl <;> rcases hks with rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    all_goals omega

private lemma cycleColorNat_ne_step_mod2 (L k s : ℕ) (hL8 : 8 ≤ L) (h2 : L % 3 = 2)
    (hk : k < L) (hs : s = 1 ∨ s = 2) (hw : k + s < L) :
    (if k < L - 5 then k % 3 else if k = L - 5 then 3 else if k = L - 4 then 0 else if k = L - 3 then 1 else if k = L - 2 then 2 else 3) ≠
    (if k + s < L - 5 then (k + s) % 3 else if k + s = L - 5 then 3 else if k + s = L - 4 then 0 else if k + s = L - 3 then 1 else if k + s = L - 2 then 2 else 3) := by
  by_cases hlt : k + s < L - 5
  · rw [if_pos (by omega : k < L - 5), if_pos hlt]; omega
  · have hks : k = L - 7 ∨ k = L - 6 ∨ k = L - 5 ∨ k = L - 4 ∨ k = L - 3 ∨ k = L - 2 := by omega
    rcases hs with rfl | rfl <;> rcases hks with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    all_goals omega

private lemma cycleColorNat_ne_step (L : ℕ) (hL4 : 4 ≤ L) (hLeven : L % 2 = 0)
    (k : ℕ) (hk : k < L) (s : ℕ) (hs : s = 1 ∨ s = 2) :
    cycleColorNat L k ≠ cycleColorNat L ((k + s) % L) := by
  by_cases hw : k + s < L
  · rw [Nat.mod_eq_of_lt hw]
    by_cases h4 : L = 4
    · subst h4; unfold cycleColorNat; simp only [ite_true]; omega
    · by_cases h0 : L % 3 = 0
      · unfold cycleColorNat; simp only [if_neg h4, if_pos h0]; omega
      · by_cases h1 : L % 3 = 1
        · have hL10 : 10 ≤ L := by omega
          unfold cycleColorNat; simp only [if_neg h4, if_neg h0, if_pos h1]
          exact cycleColorNat_ne_step_mod1 L k s hL10 h1 hk hs hw
        · have hL8 : 8 ≤ L := by omega
          have h2 : L % 3 = 2 := by omega
          unfold cycleColorNat; simp only [if_neg h4, if_neg h0, if_neg h1]
          exact cycleColorNat_ne_step_mod2 L k s hL8 h2 hk hs hw
  · have hmod : (k + s) % L = k + s - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases h4 : L = 4
    · subst h4; unfold cycleColorNat; simp only [ite_true]; omega
    · by_cases h0 : L % 3 = 0
      · unfold cycleColorNat; simp only [if_neg h4, if_pos h0]; omega
      · by_cases h1 : L % 3 = 1
        · have hL10 : 10 ≤ L := by omega
          have hlt : k + s - L < L - 4 := by omega
          unfold cycleColorNat; simp only [if_neg h4, if_neg h0, if_pos h1, if_pos hlt]
          split_ifs <;> omega
        · have hL8 : 8 ≤ L := by omega
          have hlt : k + s - L < L - 5 := by omega
          unfold cycleColorNat; simp only [if_neg h4, if_neg h0, if_neg h1, if_pos hlt]
          split_ifs <;> omega

private lemma cycleColor_ne (L : ℕ) (hL4 : 4 ≤ L) (hLeven : L % 2 = 0)
    (k : ℕ) (hk : k < L) :
    cycleColor L k ≠ cycleColor L ((k + 1) % L) ∧
    cycleColor L k ≠ cycleColor L ((k + 2) % L) := by
  constructor
  · intro h; exact cycleColorNat_ne_step L hL4 hLeven k hk 1 (Or.inl rfl) (congrArg Fin.val h)
  · intro h; exact cycleColorNat_ne_step L hL4 hLeven k hk 2 (Or.inr rfl) (congrArg Fin.val h)

private lemma mod_succ_inj {L a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (a + 1) % L = (b + 1) % L) : a = b := by
  rw [mod_succ_eq ha, mod_succ_eq hb] at h
  split_ifs at h <;> omega

private lemma cycle_edge_dist {L a₁ b₁ a₂ b₂ p q : ℕ}
    (hL : 4 ≤ L) (hpL : p < L) (hqL : q < L) (hpq : p ≠ q)
    (hp : (a₁ = p ∧ b₁ = (p + 1) % L) ∨ (b₁ = p ∧ a₁ = (p + 1) % L))
    (hq : (a₂ = q ∧ b₂ = (q + 1) % L) ∨ (b₂ = q ∧ a₂ = (q + 1) % L))
    (hc : b₂ = (a₁ + 1) % L ∨ a₁ = (b₂ + 1) % L) :
    q = (p + 1) % L ∨ q = (p + 2) % L ∨ p = (q + 1) % L ∨ p = (q + 2) % L := by
  have hstep2 : ∀ x, ((x + 1) % L + 1) % L = (x + 2) % L := fun x => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have ha₁ : a₁ = p ∨ a₁ = (p + 1) % L := hp.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hb₂ : b₂ = q ∨ b₂ = (q + 1) % L := hq.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  rcases ha₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> rcases hc with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact (hpq (mod_succ_inj hpL hqL h.symm)).elim
  · rw [hstep2] at h; exact Or.inr (Or.inr (Or.inr h))
  · rw [hstep2] at h; exact Or.inr (Or.inl h)
  · exact (hpq (mod_succ_inj hpL hqL h)).elim
  · rw [hstep2] at h
    have hp1L : (p + 1) % L < L := Nat.mod_lt _ (by omega)
    have heq : (q + 1) % L = ((p + 1) % L + 1) % L := by rwa [hstep2]
    exact Or.inl (mod_succ_inj hqL hp1L heq)
  · rw [hstep2] at h
    have hq1L : (q + 1) % L < L := Nat.mod_lt _ (by omega)
    have heq : (p + 1) % L = ((q + 1) % L + 1) % L := by rwa [hstep2]
    exact Or.inr (Or.inr (Or.inl (mod_succ_inj hpL hq1L heq)))

private lemma exists_even_cycle_of_deg_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Coloring (Fin 2))
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 0)
    (v₀ : V) (hv₀deg : G.degree v₀ = 2) :
    ∃ (L : ℕ) (seq : ℕ → V),
      4 ≤ L ∧ L % 2 = 0 ∧ seq 0 = v₀ ∧
      (∀ u ∈ (Finset.range L).image seq, ∀ w, G.Adj u w → w ∈ (Finset.range L).image seq) ∧
      (∀ j < L, ∀ k < L, G.Adj (seq j) (seq k) ↔ k = (j + 1) % L ∨ j = (k + 1) % L) := by
  classical
  have hdeg2_of_adj : ∀ {u w}, G.Adj u w → G.degree u = 2 ∧ G.degree w = 2 := by
    intro u w hadj
    have hu : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    have hw : 0 < G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr hadj.symm⟩
    exact ⟨(hdeg u).resolve_right (by omega), (hdeg w).resolve_right (by omega)⟩
  have hex_v1 : (G.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hv₀deg]
    omega
  obtain ⟨v₁, hv₁mem⟩ := hex_v1
  have hv₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁mem
  have hex_other : ∀ u w, G.Adj u w → ∃ z, G.Adj u z ∧ z ≠ w := by
    intro u w hadj
    have hdu : (G.neighborFinset u).card = 2 := by
      rw [G.card_neighborFinset_eq_degree]
      exact (hdeg2_of_adj hadj).1
    have hcard1 : ((G.neighborFinset u).erase w).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj), hdu]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase w).card)
    rw [Finset.mem_erase, G.mem_neighborFinset] at hz
    exact ⟨z, hz.2, hz.1⟩
  let otherNbr : V → V → V := fun u w =>
    if h : ∃ z, G.Adj u z ∧ z ≠ w then Classical.choose h else u
  have hother_spec : ∀ u w, G.Adj u w →
      G.Adj u (otherNbr u w) ∧ otherNbr u w ≠ w := by
    intro u w hadj
    have h := hex_other u w hadj
    change (if h' : ∃ z, G.Adj u z ∧ z ≠ w then Classical.choose h' else u) |>
      fun r => G.Adj u r ∧ r ≠ w
    rw [dif_pos h]
    exact Classical.choose_spec h
  let seq : ℕ → V := walkSeq otherNbr v₀ v₁
  have hseq_adj : ∀ k, G.Adj (seq k) (seq (k + 1)) := by
    intro k
    induction k with
    | zero => exact hv₀₁
    | succ k ihk => exact (hother_spec (seq (k + 1)) (seq k) ihk.symm).1
  have hseq_ne2 : ∀ k, seq (k + 2) ≠ seq k := fun k =>
    (hother_spec (seq (k + 1)) (seq k) (hseq_adj k).symm).2
  have hseq_nbr : ∀ k, G.neighborFinset (seq (k + 1)) = {seq k, seq (k + 2)} := by
    intro k
    have hsub : ({seq k, seq (k + 2)} : Finset V) ⊆ G.neighborFinset (seq (k + 1)) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact (hseq_adj k).symm
      · exact hseq_adj (k + 1)
    have hcard_eq : ({seq k, seq (k + 2)} : Finset V).card =
        (G.neighborFinset (seq (k + 1))).card := by
      rw [Finset.card_pair (hseq_ne2 k).symm, G.card_neighborFinset_eq_degree]
      exact ((hdeg2_of_adj (hseq_adj k)).2).symm
    exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
  have hrepeat : ∃ j, ∃ i < j, seq i = seq j := by
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨b, a, h, hab⟩
    · exact ⟨a, b, h, hab.symm⟩
  let L := Nat.find hrepeat
  have hL_spec : ∃ i < L, seq i = seq L := Nat.find_spec hrepeat
  have hL_min : ∀ j < L, ∀ i < j, seq i ≠ seq j := by
    intro j hj i hij heq
    exact Nat.find_min hrepeat hj ⟨i, hij, heq⟩
  have hL_ge3 : 3 ≤ L := by
    obtain ⟨i, hi, heq⟩ := hL_spec
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with hL1 | hL2
    · have hi0 : i = 0 := by omega
      rw [hi0, hL1] at heq
      exact G.ne_of_adj (hseq_adj 0) heq
    · have hcases2 : i = 0 ∨ i = 1 := by omega
      rcases hcases2 with rfl | rfl
      · rw [hL2] at heq
        exact hseq_ne2 0 heq.symm
      · rw [hL2] at heq
        exact G.ne_of_adj (hseq_adj 1) heq
  have hseq_L0 : seq 0 = seq L := by
    obtain ⟨i, hi, heq⟩ := hL_spec
    by_cases hi0 : i = 0
    · exact hi0 ▸ heq
    · have hi_lt : i < L - 1 := by
        by_contra hge
        have hEq : i = L - 1 := by omega
        have hL1 : L - 1 + 1 = L := by omega
        have hadj := hseq_adj (L - 1)
        rw [hL1] at hadj
        exact G.ne_of_adj hadj (hEq ▸ heq)
      have hmem : seq (L - 1) ∈ G.neighborFinset (seq i) := by
        rw [G.mem_neighborFinset, heq]
        have h1 : L - 1 + 1 = L := by omega
        have hadj := (hseq_adj (L - 1)).symm
        rwa [h1] at hadj
      have hi1 : i - 1 + 1 = i := by omega
      have hi2 : i - 1 + 2 = i + 1 := by omega
      have hnbr : G.neighborFinset (seq i) = {seq (i - 1), seq (i + 1)} := by
        have h := hseq_nbr (i - 1)
        rwa [hi1, hi2] at h
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1
      · exact (hL_min (L - 1) (by omega) (i - 1) (by omega) h1.symm).elim
      · by_cases heqi : i + 1 = L - 1
        · have h2 : i + 2 = L := by omega
          rw [← h2] at heq
          exact (hseq_ne2 i heq.symm).elim
        · exact (hL_min (L - 1) (by omega) (i + 1) (by omega) h1.symm).elim
  have hbip_step : ∀ k, bip (seq (k + 2)) = bip (seq k) := by
    intro k
    have h1 : bip (seq k) ≠ bip (seq (k + 1)) := bip.valid (hseq_adj k)
    have h2 : bip (seq (k + 1)) ≠ bip (seq (k + 2)) := bip.valid (hseq_adj (k + 1))
    rcases fin2_cases (bip (seq k)) with ha | ha <;>
    rcases fin2_cases (bip (seq (k + 1))) with hb | hb <;>
    rcases fin2_cases (bip (seq (k + 2))) with hc | hc <;>
    simp_all
  have hbip_mod : ∀ k, bip (seq k) = bip (seq (k % 2)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      by_cases hk2 : k < 2
      · simp [Nat.mod_eq_of_lt hk2]
      · have h1 : k = (k - 2) + 2 := by omega
        have h2 : (k - 2) % 2 = k % 2 := by omega
        conv_lhs => rw [h1]
        rw [hbip_step (k - 2), ihk (k - 2) (by omega), h2]
  have hL_even : L % 2 = 0 := by
    by_contra hodd
    have hm : L % 2 = 1 := by omega
    have h1 : bip (seq 0) = bip (seq L) := congrArg bip hseq_L0
    rw [hbip_mod L, hm] at h1
    exact bip.valid (hseq_adj 0) h1
  have hL_ge4 : 4 ≤ L := by omega
  have hseq_inj : ∀ a < L, ∀ b < L, seq a = seq b → a = b := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hL_min b hb a hlt heq).elim
    · rfl
    · exact (hL_min a ha b hgt heq.symm).elim
  have hseq0_nbr : G.neighborFinset (seq 0) = {seq 1, seq (L - 1)} := by
    have h1 : seq 1 ∈ G.neighborFinset (seq 0) := (G.mem_neighborFinset _ _).mpr (hseq_adj 0)
    have h2 : seq (L - 1) ∈ G.neighborFinset (seq 0) := by
      rw [G.mem_neighborFinset, hseq_L0]
      have hL1 : L - 1 + 1 = L := by omega
      simpa [hL1] using (hseq_adj (L - 1)).symm
    have hne1 : seq 1 ≠ seq (L - 1) := fun h => by
      have := hseq_inj 1 (by omega) (L - 1) (by omega) h
      omega
    have hsub : ({seq 1, seq (L - 1)} : Finset V) ⊆ G.neighborFinset (seq 0) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_eq : ({seq 1, seq (L - 1)} : Finset V).card = (G.neighborFinset (seq 0)).card := by
      rw [Finset.card_pair hne1, G.card_neighborFinset_eq_degree]
      exact hv₀deg.symm
    exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
  refine ⟨L, seq, hL_ge4, hL_even, rfl, ?_, ?_⟩
  · intro u hu w hadj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_range] at hk
    have hw : w ∈ G.neighborFinset (seq k) := (G.mem_neighborFinset _ _).mpr hadj
    by_cases hk0 : k = 0
    · subst hk0
      rw [hseq0_nbr, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hk1 : k - 1 + 1 = k := by omega
      have hk2 : k - 1 + 2 = k + 1 := by omega
      have hnbr : G.neighborFinset (seq k) = {seq (k - 1), seq (k + 1)} := by
        have h := hseq_nbr (k - 1)
        rwa [hk1, hk2] at h
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hkl : k + 1 = L
        · rw [hkl, ← hseq_L0]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  · intro j hj k hk
    constructor
    · intro hadj
      have hmem : seq k ∈ G.neighborFinset (seq j) := (G.mem_neighborFinset _ _).mpr hadj
      by_cases hj0 : j = 0
      · subst hj0
        rw [hseq0_nbr, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · have := hseq_inj k hk 1 (by omega) h
          left; rw [this, Nat.mod_eq_of_lt (by omega)]
        · have := hseq_inj k hk (L - 1) (by omega) h
          right; subst this; simp [Nat.sub_add_cancel (by omega : 1 ≤ L)]
      · have hj1 : j - 1 + 1 = j := by omega
        have hj2 : j - 1 + 2 = j + 1 := by omega
        have hnbr : G.neighborFinset (seq j) = {seq (j - 1), seq (j + 1)} := by
          have h := hseq_nbr (j - 1)
          rwa [hj1, hj2] at h
        rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · have := hseq_inj k hk (j - 1) (by omega) h
          right; rw [this, mod_succ_eq (by omega)]; split_ifs <;> omega
        · by_cases hjl : j + 1 = L
          · rw [hjl, ← hseq_L0] at h
            have := hseq_inj k hk 0 (by omega) h
            left; rw [this, hjl, Nat.mod_self]
          · have := hseq_inj k hk (j + 1) (by omega) h
            left; rw [this, Nat.mod_eq_of_lt (by omega)]
    · intro h
      rcases h with rfl | rfl
      · by_cases hjl : j + 1 = L
        · have hm : (j + 1) % L = 0 := by rw [hjl, Nat.mod_self]
          rw [hm, hseq_L0, ← hjl]; exact hseq_adj j
        · rw [Nat.mod_eq_of_lt (by omega)]; exact hseq_adj j
      · by_cases hkl : k + 1 = L
        · have hm : (k + 1) % L = 0 := by rw [hkl, Nat.mod_self]
          rw [hm, hseq_L0, ← hkl]; exact (hseq_adj k).symm
        · rw [Nat.mod_eq_of_lt (by omega)]; exact (hseq_adj k).symm

private lemma cycle_component_color {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Coloring (Fin 2))
    (L : ℕ) (hL_ge4 : 4 ≤ L) (hL_even : L % 2 = 0) (seq : ℕ → V)
    (hS_closed : ∀ u ∈ (Finset.range L).image seq, ∀ w, G.Adj u w → w ∈ (Finset.range L).image seq)
    (hseq_adj_iff : ∀ j < L, ∀ k < L,
      G.Adj (seq j) (seq k) ↔ k = (j + 1) % L ∨ j = (k + 1) % L) :
    ∃ colS : V → V → Fin 4,
      ∀ a₁ b₁ a₂ b₂, a₁ ∈ (Finset.range L).image seq →
        bip a₁ = 0 → G.Adj a₁ b₁ → bip a₂ = 0 → G.Adj a₂ b₂ →
        (a₁, b₁) ≠ (a₂, b₂) → G.Adj a₁ b₂ → colS a₁ b₁ ≠ colS a₂ b₂ := by
  classical
  set S : Finset V := (Finset.range L).image seq
  let idx : V → ℕ := fun v => if h : ∃ k < L, seq k = v then Classical.choose h else 0
  have hidx_spec : ∀ v ∈ S, idx v < L ∧ seq (idx v) = v := by
    intro v hv
    obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hv
    have hex : ∃ k < L, seq k = v := ⟨k, Finset.mem_range.mp hk, hkv⟩
    change (if h : ∃ k < L, seq k = v then Classical.choose h else 0) |>
      fun r => r < L ∧ seq r = v
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let edgeIdx : V → V → ℕ := fun a b =>
    if idx b = (idx a + 1) % L then idx a else idx b
  refine ⟨fun a b => cycleColor L (edgeIdx a b), ?_⟩
  intro a₁ b₁ a₂ b₂ ha₁S ha₁ hadj₁ ha₂ hadj₂ hne hcross
  have hb₁S : b₁ ∈ S := hS_closed a₁ ha₁S b₁ hadj₁
  have hb₂S : b₂ ∈ S := hS_closed a₁ ha₁S b₂ hcross
  have ha₂S : a₂ ∈ S := hS_closed b₂ hb₂S a₂ hadj₂.symm
  obtain ⟨hi1, hs1⟩ := hidx_spec a₁ ha₁S
  obtain ⟨hj1, hsb1⟩ := hidx_spec b₁ hb₁S
  obtain ⟨hi2, hs2⟩ := hidx_spec a₂ ha₂S
  obtain ⟨hj2, hsb2⟩ := hidx_spec b₂ hb₂S
  have hadj1' : idx b₁ = (idx a₁ + 1) % L ∨ idx a₁ = (idx b₁ + 1) % L := by
    rw [← hseq_adj_iff (idx a₁) hi1 (idx b₁) hj1, hs1, hsb1]; exact hadj₁
  have hadj2' : idx b₂ = (idx a₂ + 1) % L ∨ idx a₂ = (idx b₂ + 1) % L := by
    rw [← hseq_adj_iff (idx a₂) hi2 (idx b₂) hj2, hs2, hsb2]; exact hadj₂
  have hcross' : idx b₂ = (idx a₁ + 1) % L ∨ idx a₁ = (idx b₂ + 1) % L := by
    rw [← hseq_adj_iff (idx a₁) hi1 (idx b₂) hj2, hs1, hsb2]; exact hcross
  set p := edgeIdx a₁ b₁
  set q := edgeIdx a₂ b₂
  have hpL : p < L := by dsimp [p, edgeIdx]; split_ifs <;> omega
  have hqL : q < L := by dsimp [q, edgeIdx]; split_ifs <;> omega
  have hp_end : (idx a₁ = p ∧ idx b₁ = (p + 1) % L) ∨
      (idx b₁ = p ∧ idx a₁ = (p + 1) % L) := by
    dsimp [p, edgeIdx]
    split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, hadj1'.resolve_left h⟩
  have hq_end : (idx a₂ = q ∧ idx b₂ = (q + 1) % L) ∨
      (idx b₂ = q ∧ idx a₂ = (q + 1) % L) := by
    dsimp [q, edgeIdx]
    split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, hadj2'.resolve_left h⟩
  have hpq_ne : p ≠ q := by
    intro heq
    rw [heq] at hp_end
    rcases hp_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have haeq : a₁ = a₂ := by rw [← hs1, ← hs2, h1, h3]
      have hbeq : b₁ = b₂ := by rw [← hsb1, ← hsb2, h2, h4]
      exact hne (by rw [haeq, hbeq])
    · have hab : a₁ = b₂ := by rw [← hs1, ← hsb2, h1, h3]
      have hb₂1 : bip b₂ = 1 := by
        have hne2 := bip.valid hadj₂
        rcases fin2_cases (bip b₂) with h | h
        · exact (hne2 (ha₂.trans h.symm)).elim
        · exact h
      rw [hab] at ha₁
      exact absurd (ha₁.symm.trans hb₂1) (by decide)
    · have hab : b₁ = a₂ := by rw [← hsb1, ← hs2, h1, h3]
      have hb₁1 : bip b₁ = 1 := by
        have hne1 := bip.valid hadj₁
        rcases fin2_cases (bip b₁) with h | h
        · exact (hne1 (ha₁.trans h.symm)).elim
        · exact h
      rw [hab] at hb₁1
      exact absurd (ha₂.symm.trans hb₁1) (by decide)
    · have haeq : a₁ = a₂ := by rw [← hs1, ← hs2, h2, h4]
      have hbeq : b₁ = b₂ := by rw [← hsb1, ← hsb2, h1, h3]
      exact hne (by rw [haeq, hbeq])
  have hdist : q = (p + 1) % L ∨ q = (p + 2) % L ∨ p = (q + 1) % L ∨ p = (q + 2) % L :=
    cycle_edge_dist hL_ge4 hpL hqL hpq_ne hp_end hq_end hcross'
  change cycleColor L p ≠ cycleColor L q
  rcases hdist with h | h | h | h
  · rw [h]; exact (cycleColor_ne L hL_ge4 hL_even p hpL).1
  · rw [h]; exact (cycleColor_ne L hL_ge4 hL_even p hpL).2
  · rw [h]; exact (cycleColor_ne L hL_ge4 hL_even q hqL).1.symm
  · rw [h]; exact (cycleColor_ne L hL_ge4 hL_even q hqL).2.symm

private lemma case_two_aux {V : Type} [Fintype V] :
    ∀ n : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Coloring (Fin 2)),
      (∀ v, G.degree v = 2 ∨ G.degree v = 0) →
      (Finset.univ.filter (fun v => G.degree v = 2)).card = n →
      ∃ col : V → V → Fin 4,
        ∀ a₁ b₁ a₂ b₂, bip a₁ = 0 → G.Adj a₁ b₁ → bip a₂ = 0 → G.Adj a₂ b₂ →
          (a₁, b₁) ≠ (a₂, b₂) → G.Adj a₁ b₂ → col a₁ b₁ ≠ col a₂ b₂ := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ bip hdeg hcardn
    by_cases hn : n = 0
    · refine ⟨fun _ _ => 0, ?_⟩
      intro a₁ b₁ _ _ _ hadj₁
      have hpos : 0 < G.degree a₁ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b₁, (G.mem_neighborFinset a₁ b₁).mpr hadj₁⟩
      have hd2 : G.degree a₁ = 2 := (hdeg a₁).resolve_right (by omega)
      have hmem : a₁ ∈ Finset.univ.filter (fun v => G.degree v = 2) := by simp [hd2]
      have hemp : (Finset.univ.filter (fun v => G.degree v = 2)) = ∅ :=
        Finset.card_eq_zero.mp (hcardn.trans hn)
      exact (Finset.notMem_empty a₁ (hemp ▸ hmem)).elim
    · have hnonemp : (Finset.univ.filter (fun v => G.degree v = 2)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀mem⟩ := hnonemp
      have hv₀deg : G.degree v₀ = 2 := (Finset.mem_filter.mp hv₀mem).2
      obtain ⟨L, seq, hL_ge4, hL_even, hseq0, hS_closed, hseq_adj_iff⟩ :=
        exists_even_cycle_of_deg_two G bip hdeg v₀ hv₀deg
      set S : Finset V := (Finset.range L).image seq
      let G' : SimpleGraph V :=
        { Adj := fun u v => G.Adj u v ∧ u ∉ S ∧ v ∉ S
          symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
      let bip' : G'.Coloring (Fin 2) := SimpleGraph.Coloring.mk bip (fun ⟨h, _⟩ => bip.valid h)
      have hG'_deg : ∀ v, G'.degree v = if v ∈ S then 0 else G.degree v := by
        intro v
        by_cases hv : v ∈ S
        · simp only [hv, ite_true]
          rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp [G', hv]
        · simp only [hv, ite_false]
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          congr 1
          ext w
          simp only [SimpleGraph.mem_neighborFinset, G', hv, not_false_eq_true, true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hw => hv (hS_closed w hw v h.symm)⟩⟩
      have hG'_deg20 : ∀ v, G'.degree v = 2 ∨ G'.degree v = 0 := by
        intro v
        rw [hG'_deg v]
        split_ifs
        · exact Or.inr rfl
        · exact hdeg v
      have hG'_lt : (Finset.univ.filter (fun v => G'.degree v = 2)).card < n := by
        rw [← hcardn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          by_cases hvS : v ∈ S
          · rw [hG'_deg v, if_pos hvS] at hv; omega
          · rw [hG'_deg v, if_neg hvS] at hv; exact hv
        · intro heq
          have hv0S : v₀ ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hseq0⟩
          have hv0in : v₀ ∈ Finset.univ.filter (fun v => G'.degree v = 2) := heq.symm ▸ hv₀mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0in
          rw [hG'_deg v₀, if_pos hv0S] at hv0in
          omega
      obtain ⟨col', hcol'⟩ := ih _ hG'_lt G' bip' hG'_deg20 rfl
      obtain ⟨colS, hcolS⟩ := cycle_component_color G bip L hL_ge4 hL_even seq hS_closed hseq_adj_iff
      refine ⟨fun a b => if a ∈ S then colS a b else col' a b, ?_⟩
      intro a₁ b₁ a₂ b₂ ha₁ hadj₁ ha₂ hadj₂ hne hcross
      by_cases ha₁S : a₁ ∈ S
      · have hb₂S : b₂ ∈ S := hS_closed a₁ ha₁S b₂ hcross
        have ha₂S : a₂ ∈ S := hS_closed b₂ hb₂S a₂ hadj₂.symm
        simp only [ha₁S, ha₂S, ite_true]
        exact hcolS a₁ b₁ a₂ b₂ ha₁S ha₁ hadj₁ ha₂ hadj₂ hne hcross
      · have hb₁S : b₁ ∉ S := fun h => ha₁S (hS_closed b₁ h a₁ hadj₁.symm)
        have hb₂S : b₂ ∉ S := fun h => ha₁S (hS_closed b₂ h a₁ hcross.symm)
        have ha₂S : a₂ ∉ S := fun h => hb₂S (hS_closed a₂ h b₂ hadj₂)
        simp only [ha₁S, ha₂S, ite_false]
        exact hcol' a₁ b₁ a₂ b₂ ha₁ ⟨hadj₁, ha₁S, hb₁S⟩ ha₂ ⟨hadj₂, ha₂S, hb₂S⟩
          hne ⟨hcross, ha₁S, hb₂S⟩

private lemma case_two {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hreg : G.IsRegularOfDegree 2) :
    strongChromaticIndex G ≤ ((2 ^ 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨bip⟩ := hBip
  obtain ⟨col, hcol⟩ := case_two_aux (Finset.univ.filter (fun v => G.degree v = 2)).card
    G bip (fun v => Or.inl (hreg v)) rfl
  exact colorable_of_bipartite_fn G bip 4 col hcol

end SmallDegrees

section PartialDynamics

private def stepN {V : Type*} (f : V → Option V) : ℕ → V → Option V
  | 0, x => some x
  | n + 1, x => (stepN f n x).bind f

private lemma stepN_one {V : Type*} (f : V → Option V) (x : V) : stepN f 1 x = f x := rfl

private lemma stepN_add {V : Type*} (f : V → Option V) (m n : ℕ) (x : V) :
    stepN f (m + n) x = (stepN f m x).bind (stepN f n) := by
  induction n with
  | zero =>
    cases stepN f m x <;> rfl
  | succ n ihn =>
    rw [← Nat.add_assoc, stepN, ihn]
    cases stepN f m x <;> rfl

private lemma stepN_succ_left {V : Type*} (f : V → Option V) (n : ℕ) (x : V) :
    stepN f (n + 1) x = (f x).bind (stepN f n) := by
  rw [Nat.add_comm, stepN_add, stepN_one]

private def isPer {V : Type*} (f : V → Option V) (x : V) : Prop :=
  ∃ k > 0, stepN f k x = some x

private noncomputable def minPeriod {V : Type*} (f : V → Option V) (x : V) : ℕ :=
  open Classical in if h : isPer f x then Nat.find h else 0

private def isOddPer {V : Type*} (f : V → Option V) (x : V) : Prop :=
  isPer f x ∧ Odd (minPeriod f x)

private lemma minPeriod_pos {V : Type*} {f : V → Option V} {x : V} (hx : isPer f x) :
    0 < minPeriod f x := by
  classical
  unfold minPeriod
  rw [dif_pos hx]
  exact (Nat.find_spec hx).1

private lemma stepN_minPeriod {V : Type*} {f : V → Option V} {x : V} (hx : isPer f x) :
    stepN f (minPeriod f x) x = some x := by
  classical
  unfold minPeriod
  rw [dif_pos hx]
  exact (Nat.find_spec hx).2

private lemma minPeriod_le {V : Type*} {f : V → Option V} {x : V} {k : ℕ}
    (hk : 0 < k) (hstep : stepN f k x = some x) : minPeriod f x ≤ k := by
  classical
  have hx : isPer f x := ⟨k, hk, hstep⟩
  unfold minPeriod
  rw [dif_pos hx]
  exact Nat.find_min' hx ⟨hk, hstep⟩

private lemma isPer_step {V : Type*} {f : V → Option V} {x y : V}
    (hx : isPer f x) (hxy : f x = some y) :
    isPer f y ∧ minPeriod f y = minPeriod f x := by
  have hiff : ∀ m > 0, stepN f m x = some x ↔ stepN f m y = some y := by
    intro m hm
    constructor
    · intro hmx
      have h1 : stepN f (m + 1) x = some y := by rw [stepN, hmx]; exact hxy
      rw [stepN_succ_left, hxy] at h1
      exact h1
    · intro hmy
      obtain ⟨k, hk, hkx⟩ := hx
      have hkm : stepN f (k - 1) y = some x := by
        have h1 : stepN f ((k - 1) + 1) x = some x := by
          rwa [Nat.sub_add_cancel hk]
        rw [stepN_succ_left, hxy] at h1
        exact h1
      have h2 : stepN f (m + (k - 1)) y = some x := by
        rw [stepN_add, hmy]; exact hkm
      rw [Nat.add_comm, stepN_add, hkm] at h2
      exact h2
  have hy : isPer f y := by
    obtain ⟨k, hk, hkx⟩ := hx
    exact ⟨k, hk, (hiff k hk).mp hkx⟩
  refine ⟨hy, le_antisymm ?_ ?_⟩
  · exact minPeriod_le (minPeriod_pos hx) ((hiff _ (minPeriod_pos hx)).mp (stepN_minPeriod hx))
  · exact minPeriod_le (minPeriod_pos hy) ((hiff _ (minPeriod_pos hy)).mpr (stepN_minPeriod hy))

private lemma isPer_stepN {V : Type*} {f : V → Option V} {x y : V} {n : ℕ}
    (hx : isPer f x) (hxy : stepN f n x = some y) :
    isPer f y ∧ minPeriod f y = minPeriod f x := by
  induction n generalizing y with
  | zero =>
    simp [stepN] at hxy
    subst hxy
    exact ⟨hx, rfl⟩
  | succ n ihn =>
    rw [stepN] at hxy
    cases hprev : stepN f n x with
    | none => simp [hprev] at hxy
    | some z =>
      rw [hprev] at hxy
      obtain ⟨hz, hzp⟩ := ihn hprev
      obtain ⟨hy, hyp⟩ := isPer_step hz hxy
      exact ⟨hy, hyp.trans hzp⟩

private lemma stepN_isSome_of_isPer {V : Type*} {f : V → Option V} {x : V}
    (hx : isPer f x) (n : ℕ) : ∃ y, stepN f n x = some y := by
  obtain ⟨p, hp, hpx⟩ := hx
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ihn =>
    obtain ⟨z, hz⟩ := ihn
    have hzp : isPer f z := (isPer_stepN ⟨p, hp, hpx⟩ hz).1
    obtain ⟨q, hq, hqz⟩ := hzp
    have hq1 : stepN f ((q - 1) + 1) z = some z := by rwa [Nat.sub_add_cancel hq]
    rw [stepN_succ_left] at hq1
    cases hfz : f z with
    | none => simp [hfz] at hq1
    | some w =>
      refine ⟨w, ?_⟩
      rw [stepN, hz]
      exact hfz

private lemma stepN_mod_minPeriod {V : Type*} {f : V → Option V} {x : V}
    (hx : isPer f x) (n : ℕ) :
    stepN f (n % minPeriod f x) x = stepN f n x := by
  set p := minPeriod f x
  have hp : 0 < p := minPeriod_pos hx
  have hpx : stepN f p x = some x := stepN_minPeriod hx
  have hmul : ∀ q, stepN f (p * q) x = some x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ihq =>
      rw [Nat.mul_succ, stepN_add, ihq]
      exact hpx
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  conv_rhs => rw [← hdiv]
  rw [stepN_add, hmul (n / p)]
  rfl

private lemma stepN_inj_of_isPer {V : Type*} {f : V → Option V} {x : V}
    (hx : isPer f x) {a b : ℕ} (ha : a < minPeriod f x) (hb : b < minPeriod f x)
    (heq : stepN f a x = stepN f b x) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨y, hy⟩ := stepN_isSome_of_isPer hx a
    have hyb : stepN f b x = some y := heq.symm.trans hy
    have hdiff : stepN f (b - a) y = some y := by
      have h1 : stepN f (a + (b - a)) x = some y := by rwa [Nat.add_sub_cancel' hlt.le]
      rw [stepN_add, hy] at h1
      exact h1
    have hper_y := isPer_stepN hx hy
    have hle : minPeriod f y ≤ b - a := minPeriod_le (by omega) hdiff
    rw [hper_y.2] at hle
    omega
  · rfl
  · obtain ⟨y, hy⟩ := stepN_isSome_of_isPer hx b
    have hya : stepN f a x = some y := heq.trans hy
    have hdiff : stepN f (a - b) y = some y := by
      have h1 : stepN f (b + (a - b)) x = some y := by rwa [Nat.add_sub_cancel' hgt.le]
      rw [stepN_add, hy] at h1
      exact h1
    have hper_y := isPer_stepN hx hy
    have hle : minPeriod f y ≤ a - b := minPeriod_le (by omega) hdiff
    rw [hper_y.2] at hle
    omega

private lemma isPer_pred_unique {V : Type*} {f : V → Option V} {x y z : V}
    (hx : isPer f x) (hy : isPer f y) (hxz : f x = some z) (hyz : f y = some z) :
    x = y := by
  have hpx := isPer_step hx hxz
  have hpy := isPer_step hy hyz
  set p := minPeriod f z
  have hp : 0 < p := minPeriod_pos hpx.1
  have h1 : stepN f (p - 1) z = some x := by
    have h := stepN_minPeriod hx
    rw [← hpx.2] at h
    have h' : stepN f ((p - 1) + 1) x = some x := by rwa [Nat.sub_add_cancel hp]
    rw [stepN_succ_left, hxz] at h'
    exact h'
  have h2 : stepN f (p - 1) z = some y := by
    have h := stepN_minPeriod hy
    rw [← hpy.2] at h
    have h' : stepN f ((p - 1) + 1) y = some y := by rwa [Nat.sub_add_cancel hp]
    rw [stepN_succ_left, hyz] at h'
    exact h'
  exact Option.some.inj (h1.symm.trans h2)

private noncomputable def orbit {V : Type*} [Fintype V] (f : V → Option V) (a : V) : Finset V :=
  open Classical in Finset.univ.filter (fun x => ∃ t : ℕ, stepN f t a = some x)

private lemma mem_orbit_iff {V : Type*} [Fintype V] (f : V → Option V) (a x : V) :
    x ∈ orbit f a ↔ ∃ t : ℕ, stepN f t a = some x := by
  classical
  simp [orbit]

private lemma orbit_self {V : Type*} [Fintype V] (f : V → Option V) (a : V) :
    a ∈ orbit f a :=
  (mem_orbit_iff f a a).mpr ⟨0, rfl⟩

private lemma orbit_eq_of_mem {V : Type*} [Fintype V] {f : V → Option V} {a b : V}
    (ha : isPer f a) (hb : b ∈ orbit f a) : orbit f b = orbit f a := by
  obtain ⟨t, ht⟩ := (mem_orbit_iff f a b).mp hb
  have hper_b := (isPer_stepN ha ht).1
  set p := minPeriod f a
  have hp : 0 < p := minPeriod_pos ha
  have hba : a ∈ orbit f b := by
    have htm : stepN f (t % p) a = some b := by rwa [stepN_mod_minPeriod ha]
    have hback : stepN f (p - t % p) b = some a := by
      have h1 : stepN f (t % p + (p - t % p)) a = some a := by
        rw [Nat.add_sub_cancel' (Nat.mod_lt t hp).le]
        exact stepN_minPeriod ha
      rw [stepN_add, htm] at h1
      exact h1
    exact (mem_orbit_iff f b a).mpr ⟨p - t % p, hback⟩
  ext x
  rw [mem_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨t + s, by rw [stepN_add, ht]; exact hs⟩
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr⟩ := (mem_orbit_iff f b a).mp hba
    exact ⟨r + s, by rw [stepN_add, hr]; exact hs⟩

private lemma orbit_disjoint_of_ne {V : Type*} [Fintype V] {f : V → Option V} {a b : V}
    (ha : isPer f a) (hb : isPer f b) (hne : orbit f a ≠ orbit f b) :
    Disjoint (orbit f a) (orbit f b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  exact hne ((orbit_eq_of_mem ha hxa).symm.trans (orbit_eq_of_mem hb hxb))

private def reachesStop {V : Type*} (f : V → Option V) (x : V) (n : ℕ) : Prop :=
  stepN f n x = none ∨ ∃ y, stepN f n x = some y ∧ isPer f y

private lemma exists_stop_le_card {V : Type*} [Fintype V] (f : V → Option V) (x : V) :
    ∃ n ≤ Fintype.card V, reachesStop f x n := by
  by_cases hnone : ∃ n ≤ Fintype.card V, stepN f n x = none
  · obtain ⟨n, hn, hsn⟩ := hnone
    exact ⟨n, hn, Or.inl hsn⟩
  · push_neg at hnone
    have hsome : ∀ k : Fin (Fintype.card V + 1), ∃ y, stepN f k.val x = some y := by
      intro k
      have hk := hnone k.val (by omega)
      cases hs : stepN f k.val x with
      | none => exact (hk hs).elim
      | some y => exact ⟨y, rfl⟩
    let g : Fin (Fintype.card V + 1) → V := fun k => Classical.choose (hsome k)
    have hg : ∀ k, stepN f k.val x = some (g k) := fun k => Classical.choose_spec (hsome k)
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hper : isPer f (g i) := by
        refine ⟨j.val - i.val, by omega, ?_⟩
        have h1 : stepN f (i.val + (j.val - i.val)) x = some (g j) := by
          rw [Nat.add_sub_cancel' hlt.le]; exact hg j
        rw [stepN_add, hg i, ← hij] at h1
        exact h1
      exact ⟨i.val, by omega, Or.inr ⟨g i, hg i, hper⟩⟩
    · have hper : isPer f (g j) := by
        refine ⟨i.val - j.val, by omega, ?_⟩
        have h1 : stepN f (j.val + (i.val - j.val)) x = some (g i) := by
          rw [Nat.add_sub_cancel' hgt.le]; exact hg i
        rw [stepN_add, hg j, hij] at h1
        exact h1
      exact ⟨j.val, by omega, Or.inr ⟨g j, hg j, hper⟩⟩

private noncomputable def depth {V : Type*} [Fintype V] (f : V → Option V) (x : V) : ℕ :=
  open Classical in Nat.find (let ⟨n, _, h⟩ := exists_stop_le_card f x; ⟨n, h⟩)

private lemma depth_le_card {V : Type*} [Fintype V] (f : V → Option V) (x : V) :
    depth f x ≤ Fintype.card V := by
  classical
  obtain ⟨n, hn, h⟩ := exists_stop_le_card f x
  exact (Nat.find_min' _ h).trans hn

private lemma depth_pos_of_not_isPer {V : Type*} [Fintype V] {f : V → Option V} {x : V}
    (hx : ¬ isPer f x) : 0 < depth f x := by
  classical
  by_contra h0
  have hd0 : depth f x = 0 := by omega
  have hspec : reachesStop f x 0 := hd0 ▸ Nat.find_spec (let ⟨n, _, h⟩ := exists_stop_le_card f x; ⟨n, h⟩)
  rcases hspec with h | ⟨y, hy, hpy⟩
  · simp [stepN] at h
  · simp [stepN] at hy
    subst hy
    exact hx hpy

private lemma depth_eq_succ_of_step {V : Type*} [Fintype V] {f : V → Option V} {x y : V}
    (hx : ¬ isPer f x) (hy : ¬ isPer f y) (hxy : f x = some y) :
    depth f x = depth f y + 1 := by
  classical
  have hiff : ∀ n, reachesStop f x (n + 1) ↔ reachesStop f y n := by
    intro n
    simp [reachesStop, stepN_succ_left, hxy]
  have hpos : 0 < depth f x := depth_pos_of_not_isPer hx
  have hle1 : depth f x ≤ depth f y + 1 := by
    apply Nat.find_min'
    rw [hiff]
    exact Nat.find_spec _
  have hle2 : depth f y ≤ depth f x - 1 := by
    apply Nat.find_min'
    rw [← hiff]
    have h1 : depth f x - 1 + 1 = depth f x := by omega
    rw [h1]
    exact Nat.find_spec _
  omega

private lemma isOddPer_of_agree {V : Type*} {f f' : V → Option V} {x : V}
    (hx : isOddPer f' x)
    (hagree : ∀ y, (∃ t, stepN f' t x = some y) → f y = f' y) :
    isOddPer f x := by
  have hstep : ∀ t, stepN f t x = stepN f' t x := by
    intro t
    induction t with
    | zero => rfl
    | succ t iht =>
      rw [stepN, stepN, iht]
      cases h : stepN f' t x with
      | none => rfl
      | some y => exact hagree y ⟨t, h⟩
  have hper : isPer f x := by
    obtain ⟨k, hk, hkx⟩ := hx.1
    exact ⟨k, hk, (hstep k).trans hkx⟩
  have hp_eq : minPeriod f x = minPeriod f' x := by
    refine le_antisymm ?_ ?_
    · exact minPeriod_le (minPeriod_pos hx.1) ((hstep _).trans (stepN_minPeriod hx.1))
    · exact minPeriod_le (minPeriod_pos hper) ((hstep _).symm.trans (stepN_minPeriod hper))
  exact ⟨hper, hp_eq ▸ hx.2⟩

end PartialDynamics

section CubicBipartite

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (bip : G.Coloring (Fin 2))

private abbrev isA (v : V) : Prop := bip v = 0
private abbrev isB (v : V) : Prop := bip v = 1

private lemma isB_of_adj_isA {a b : V} (ha : isA G bip a) (hadj : G.Adj a b) : isB G bip b := by
  have hne := bip.valid hadj
  rcases fin2_cases (bip b) with h | h
  · exact (hne (ha.trans h.symm)).elim
  · exact h

private lemma isA_of_adj_isB {a b : V} (hb : isB G bip b) (hadj : G.Adj a b) : isA G bip a := by
  have hne := bip.valid hadj
  rcases fin2_cases (bip a) with h | h
  · exact h
  · exact (hne (h.trans hb.symm)).elim

private def IsBSing (c : V → V → Fin 3) : Prop :=
  ∀ b, isB G bip b → ∀ a₁ a₂, G.Adj a₁ b → G.Adj a₂ b → c a₁ b = c a₂ b → a₁ = a₂

private lemma exists_isBSing (hreg : G.IsRegularOfDegree 3) :
    ∃ c : V → V → Fin 3, IsBSing G bip c := by
  classical
  have heq : ∀ b : V, (G.neighborFinset b).card = 3 := fun b => by
    rw [G.card_neighborFinset_eq_degree, hreg b]
  let e : ∀ b : V, (G.neighborFinset b) ≃ Fin 3 := fun b => Finset.equivFinOfCardEq (heq b)
  refine ⟨fun a b => if h : G.Adj a b then e b ⟨a, (G.mem_neighborFinset b a).mpr h.symm⟩ else 0, ?_⟩
  intro b _ a₁ a₂ h₁ h₂ hcol
  simp only [h₁, h₂, dif_pos] at hcol
  exact congrArg Subtype.val ((e b).injective hcol)

private lemma bsing_exists_unique (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {b : V} (hb : isB G bip b) (i : Fin 3) :
    ∃! a, G.Adj a b ∧ c a b = i := by
  classical
  let f : G.neighborFinset b → Fin 3 := fun x => c x.1 b
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact hc b hb x.1 y.1 ((G.mem_neighborFinset b x.1).mp x.2).symm
      ((G.mem_neighborFinset b y.1).mp y.2).symm hxy
  have hcard : Fintype.card (G.neighborFinset b) = Fintype.card (Fin 3) := by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg b, Fintype.card_fin]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  obtain ⟨⟨a, ha⟩, hfa⟩ := hbij.2 i
  refine ⟨a, ⟨((G.mem_neighborFinset b a).mp ha).symm, hfa⟩, ?_⟩
  intro a' ⟨ha', hca'⟩
  exact hc b hb a' a ha' ((G.mem_neighborFinset b a).mp ha).symm (hca'.trans hfa.symm)

private noncomputable def owner (c : V → V → Fin 3) (i : Fin 3) (b : V) : V :=
  open Classical in if h : ∃ a, G.Adj a b ∧ c a b = i then Classical.choose h else Classical.arbitrary V

private lemma owner_spec (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {b : V} (hb : isB G bip b) (i : Fin 3) :
    G.Adj (owner G c i b) b ∧ c (owner G c i b) b = i := by
  classical
  obtain ⟨a, ha, _⟩ := bsing_exists_unique G bip hreg hc hb i
  have hex : ∃ a, G.Adj a b ∧ c a b = i := ⟨a, ha⟩
  unfold owner
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma owner_isA (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {b : V} (hb : isB G bip b) (i : Fin 3) :
    isA G bip (owner G c i b) :=
  isA_of_adj_isB G bip hb (owner_spec G bip hreg hc hb i).1

private lemma owner_eq_of (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {a b : V} (hb : isB G bip b) (hadj : G.Adj a b)
    (hcol : c a b = i) : owner G c i b = a := by
  obtain ⟨hadj', hcol'⟩ := owner_spec G bip hreg hc hb i
  exact hc b hb _ a hadj' hadj (hcol'.trans hcol.symm)

private def swapAt (c : V → V → Fin 3) (b a₁ a₂ : V) : V → V → Fin 3 :=
  fun a b' => if b' = b then (if a = a₁ then c a₂ b else if a = a₂ then c a₁ b else c a b) else c a b'

private lemma swapAt_isBSing {c : V → V → Fin 3} (hc : IsBSing G bip c)
    {b a₁ a₂ : V} (h₁ : G.Adj a₁ b) (h₂ : G.Adj a₂ b) :
    IsBSing G bip (swapAt c b a₁ a₂) := by
  intro b' hb' x y hx hy hcol
  unfold swapAt at hcol
  by_cases hbb : b' = b
  · rw [hbb] at hb' hx hy hcol
    simp only [ite_true] at hcol
    by_cases hx1 : x = a₁
    · rw [hx1] at hx hcol; simp only [ite_true] at hcol
      by_cases hy1 : y = a₁
      · exact hx1.trans hy1.symm
      · simp only [hy1, ite_false] at hcol
        by_cases hy2 : y = a₂
        · rw [hy2] at hy hcol; simp only [ite_true] at hcol
          exact hx1.trans ((hc b hb' a₂ a₁ h₂ h₁ hcol).symm.trans hy2.symm)
        · simp only [hy2, ite_false] at hcol
          exact (hy2 (hc b hb' a₂ y h₂ hy hcol).symm).elim
    · simp only [hx1, ite_false] at hcol
      by_cases hx2 : x = a₂
      · rw [hx2] at hx hcol; simp only [ite_true] at hcol
        by_cases hy1 : y = a₁
        · rw [hy1] at hy hcol; simp only [ite_true] at hcol
          exact hx2.trans ((hc b hb' a₁ a₂ h₁ h₂ hcol).symm.trans hy1.symm)
        · simp only [hy1, ite_false] at hcol
          by_cases hy2 : y = a₂
          · exact hx2.trans hy2.symm
          · simp only [hy2, ite_false] at hcol
            exact (hy1 (hc b hb' a₁ y h₁ hy hcol).symm).elim
      · simp only [hx2, ite_false] at hcol
        by_cases hy1 : y = a₁
        · rw [hy1] at hy hcol; simp only [ite_true] at hcol
          exact (hx2 (hc b hb' x a₂ hx h₂ hcol)).elim
        · simp only [hy1, ite_false] at hcol
          by_cases hy2 : y = a₂
          · rw [hy2] at hy hcol; simp only [ite_true] at hcol
            exact (hx1 (hc b hb' x a₁ hx h₁ hcol)).elim
          · simp only [hy2, ite_false] at hcol
            exact hc b hb' x y hx hy hcol
  · simp only [hbb, ite_false] at hcol
    exact hc b' hb' x y hx hy hcol

private def degIn (c : V → V → Fin 3) (i : Fin 3) (a : V) : ℕ :=
  ((G.neighborFinset a).filter (fun b => c a b = i)).card

private lemma degIn_sum (hreg : G.IsRegularOfDegree 3) (c : V → V → Fin 3) (a : V) :
    degIn G c 0 a + degIn G c 1 a + degIn G c 2 a = 3 := by
  have hsum : ∑ i : Fin 3, degIn G c i a = (G.neighborFinset a).card := by
    unfold degIn
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hbi hbj
      simp only [Finset.mem_filter] at hbi hbj
      exact hij (hbi.2.symm.trans hbj.2)
  rw [G.card_neighborFinset_eq_degree, hreg a] at hsum
  simpa [Fin.sum_univ_three, add_assoc] using hsum

private lemma degIn_pos_of_adj {c : V → V → Fin 3} {a b : V} {i : Fin 3}
    (hadj : G.Adj a b) (hcol : c a b = i) : 1 ≤ degIn G c i a :=
  Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr hadj, hcol⟩⟩

private lemma degIn_swapAt_other {c : V → V → Fin 3} {b a₁ a₂ a : V} (i : Fin 3)
    (h1 : a ≠ a₁) (h2 : a ≠ a₂) :
    degIn G (swapAt c b a₁ a₂) i a = degIn G c i a := by
  unfold degIn swapAt
  congr 1
  ext b'
  by_cases hb : b' = b <;> simp [hb, h1, h2]

private lemma degIn_swapAt_left {c : V → V → Fin 3} {b a₁ a₂ : V}
    (h1 : G.Adj a₁ b) (hne : c a₁ b ≠ c a₂ b) (k : Fin 3) :
    degIn G (swapAt c b a₁ a₂) k a₁ =
      if k = c a₁ b then degIn G c k a₁ - 1
      else if k = c a₂ b then degIn G c k a₁ + 1
      else degIn G c k a₁ := by
  have hmem : b ∈ G.neighborFinset a₁ := (G.mem_neighborFinset a₁ b).mpr h1
  unfold degIn swapAt
  by_cases hk1 : k = c a₁ b
  · subst hk1
    simp only [ite_true]
    have hset : (G.neighborFinset a₁).filter (fun b' =>
        (if b' = b then c a₂ b else c a₁ b') = c a₁ b) =
        ((G.neighborFinset a₁).filter (fun b' => c a₁ b' = c a₁ b)).erase b := by
      ext b'
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases hb' : b' = b
      · subst hb'; simp [hne.symm]
      · simp [hb']
    have hmem_f : b ∈ (G.neighborFinset a₁).filter (fun b' => c a₁ b' = c a₁ b) :=
      Finset.mem_filter.mpr ⟨hmem, rfl⟩
    rw [hset, Finset.card_erase_of_mem hmem_f]
  · by_cases hk2 : k = c a₂ b
    · subst hk2
      simp only [hk1, ite_false, ite_true]
      have hset : (G.neighborFinset a₁).filter (fun b' =>
          (if b' = b then c a₂ b else c a₁ b') = c a₂ b) =
          insert b ((G.neighborFinset a₁).filter (fun b' => c a₁ b' = c a₂ b)) := by
        ext b'
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hb' : b' = b
        · subst hb'; simp [hmem]
        · simp [hb']
      have hnotmem : b ∉ (G.neighborFinset a₁).filter (fun b' => c a₁ b' = c a₂ b) := by
        simp [hne]
      rw [hset, Finset.card_insert_of_notMem hnotmem]
    · simp only [hk1, hk2, ite_false]
      congr 1
      ext b'
      simp only [Finset.mem_filter]
      by_cases hb' : b' = b
      · subst hb'; simp [Ne.symm hk1, Ne.symm hk2]
      · simp [hb']

private lemma degIn_swapAt_right {c : V → V → Fin 3} {b a₁ a₂ : V}
    (h2 : G.Adj a₂ b) (hne : a₁ ≠ a₂) (hcol : c a₁ b ≠ c a₂ b) (k : Fin 3) :
    degIn G (swapAt c b a₁ a₂) k a₂ =
      if k = c a₂ b then degIn G c k a₂ - 1
      else if k = c a₁ b then degIn G c k a₂ + 1
      else degIn G c k a₂ := by
  have hsym : swapAt c b a₁ a₂ = swapAt c b a₂ a₁ := by
    funext a b'
    unfold swapAt
    by_cases hbb : b' = b
    · subst hbb
      by_cases ha1 : a = a₁
      · subst ha1; simp [hne]
      · by_cases ha2 : a = a₂
        · subst ha2; simp [ha1]
        · simp [ha1, ha2]
    · simp [hbb]
  rw [hsym]
  exact degIn_swapAt_left G h2 hcol.symm k

private def isType1 (c : V → V → Fin 3) (a : V) : Prop :=
  isA G bip a ∧ ∃ i : Fin 3, degIn G c i a = 3

private def isType2 (c : V → V → Fin 3) (a : V) : Prop :=
  isA G bip a ∧ ∃ i : Fin 3, degIn G c i a = 2

private def isType3 (c : V → V → Fin 3) (a : V) : Prop :=
  isA G bip a ∧ ∀ i : Fin 3, degIn G c i a = 1

private lemma type_trichotomy (hreg : G.IsRegularOfDegree 3) (c : V → V → Fin 3)
    {a : V} (ha : isA G bip a) :
    isType1 G bip c a ∨ isType2 G bip c a ∨ isType3 G bip c a := by
  have hs := degIn_sum G hreg c a
  by_cases h3 : degIn G c 0 a = 3 ∨ degIn G c 1 a = 3 ∨ degIn G c 2 a = 3
  · left; rcases h3 with h | h | h
    · exact ⟨ha, 0, h⟩
    · exact ⟨ha, 1, h⟩
    · exact ⟨ha, 2, h⟩
  · by_cases h2 : degIn G c 0 a = 2 ∨ degIn G c 1 a = 2 ∨ degIn G c 2 a = 2
    · right; left; rcases h2 with h | h | h
      · exact ⟨ha, 0, h⟩
      · exact ⟨ha, 1, h⟩
      · exact ⟨ha, 2, h⟩
    · right; right
      refine ⟨ha, fun i => ?_⟩
      fin_cases i <;> simp_all <;> omega

private lemma not_type1_and_type2 (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3} {a : V}
    (h1 : isType1 G bip c a) (h2 : isType2 G bip c a) : False := by
  have hs := degIn_sum G hreg c a
  obtain ⟨_, i, hi⟩ := h1
  obtain ⟨_, j, hj⟩ := h2
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

private lemma degIn_eq_three_of_type1 (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    {a b : V} {i : Fin 3} (h1 : isType1 G bip c a) (hadj : G.Adj a b) (hcol : c a b = i) :
    degIn G c i a = 3 := by
  have hs := degIn_sum G hreg c a
  have hpos := degIn_pos_of_adj G hadj hcol
  obtain ⟨_, j, hj⟩ := h1
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

private lemma color_eq_of_degIn_three (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    {a b : V} {i : Fin 3} (h3 : degIn G c i a = 3) (hadj : G.Adj a b) : c a b = i := by
  have hsub : (G.neighborFinset a).filter (fun b' => c a b' = i) ⊆ G.neighborFinset a :=
    Finset.filter_subset _ _
  have hcard : ((G.neighborFinset a).filter (fun b' => c a b' = i)).card =
      (G.neighborFinset a).card := by
    rw [G.card_neighborFinset_eq_degree, hreg a]
    exact h3
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hmem : b ∈ (G.neighborFinset a).filter (fun b' => c a b' = i) := by
    rw [heq]; exact (G.mem_neighborFinset a b).mpr hadj
  exact (Finset.mem_filter.mp hmem).2

private def inL (c : V → V → Fin 3) (i : Fin 3) (a : V) : Prop :=
  isType2 G bip c a ∧ degIn G c i a = 1

private noncomputable def mate (c : V → V → Fin 3) (i : Fin 3) (a : V) : V :=
  open Classical in if h : ∃ b, G.Adj a b ∧ c a b = i then Classical.choose h else Classical.arbitrary V

private lemma mate_spec {c : V → V → Fin 3} {i : Fin 3} {a : V} (ha : inL G bip c i a) :
    G.Adj a (mate G c i a) ∧ c a (mate G c i a) = i := by
  classical
  have hpos : 0 < ((G.neighborFinset a).filter (fun b => c a b = i)).card := by
    change 0 < degIn G c i a; rw [ha.2]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, G.mem_neighborFinset] at hb
  have hex : ∃ b, G.Adj a b ∧ c a b = i := ⟨b, hb⟩
  unfold mate
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma mate_eq_of {c : V → V → Fin 3} {i : Fin 3} {a b : V}
    (ha : inL G bip c i a) (hadj : G.Adj a b) (hcol : c a b = i) : mate G c i a = b := by
  obtain ⟨hadj', hcol'⟩ := mate_spec G bip ha
  exact Finset.card_le_one.mp ha.2.le (mate G c i a)
    (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr hadj', hcol'⟩) b
    (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr hadj, hcol⟩)

private lemma mate_isB {c : V → V → Fin 3} {i : Fin 3} {a : V} (ha : inL G bip c i a) :
    isB G bip (mate G c i a) :=
  isB_of_adj_isA G bip ha.1.1 (mate_spec G bip ha).1

private lemma mate_inj {c : V → V → Fin 3} (hc : IsBSing G bip c) {i : Fin 3}
    {a₁ a₂ : V} (h₁ : inL G bip c i a₁) (h₂ : inL G bip c i a₂)
    (heq : mate G c i a₁ = mate G c i a₂) : a₁ = a₂ := by
  obtain ⟨hadj₁, hcol₁⟩ := mate_spec G bip h₁
  obtain ⟨hadj₂, hcol₂⟩ := mate_spec G bip h₂
  rw [heq] at hadj₁ hcol₁
  exact hc (mate G c i a₂) (mate_isB G bip h₂) a₁ a₂ hadj₁ hadj₂ (hcol₁.trans hcol₂.symm)

private lemma owner_mate (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {i : Fin 3} {a : V} (ha : inL G bip c i a) :
    owner G c i (mate G c i a) = a :=
  owner_eq_of G bip hreg hc (mate_isB G bip ha) (mate_spec G bip ha).1 (mate_spec G bip ha).2

private def isNext (c : V → V → Fin 3) (i : Fin 3) (a a' : V) : Prop :=
  inL G bip c i a ∧ inL G bip c i a' ∧ a ≠ a' ∧ G.Adj a (mate G c i a')

private noncomputable def nextFn (c : V → V → Fin 3) (i : Fin 3) (a : V) : Option V :=
  open Classical in if h : ∃ a', isNext G bip c i a a' then some (Classical.choose h) else none

private lemma nextFn_eq_some_iff {c : V → V → Fin 3} {i : Fin 3} {a a' : V}
    (huniq : ∀ x y₁ y₂, isNext G bip c i x y₁ → isNext G bip c i x y₂ → y₁ = y₂) :
    nextFn G bip c i a = some a' ↔ isNext G bip c i a a' := by
  classical
  constructor
  · intro h
    unfold nextFn at h
    by_cases hex : ∃ a', isNext G bip c i a a'
    · rw [dif_pos hex] at h
      have := Option.some.inj h
      subst this
      exact Classical.choose_spec hex
    · rw [dif_neg hex] at h
      cases h
  · intro h
    unfold nextFn
    rw [dif_pos ⟨a', h⟩]
    congr 1
    exact huniq a _ a' (Classical.choose_spec ⟨a', h⟩) h

private lemma isNext_of_nextFn_eq_some {c : V → V → Fin 3} {i : Fin 3} {a a' : V}
    (h : nextFn G bip c i a = some a') : isNext G bip c i a a' := by
  classical
  unfold nextFn at h
  by_cases hex : ∃ a', isNext G bip c i a a'
  · rw [dif_pos hex] at h
    have := Option.some.inj h
    subst this
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    cases h

private noncomputable def type1Count (c : V → V → Fin 3) : ℕ :=
  open Classical in (Finset.univ.filter (fun a => isType1 G bip c a)).card

private lemma type1Count_eq (c : V → V → Fin 3) [DecidablePred (isType1 G bip c)] :
    type1Count G bip c = (Finset.univ.filter (isType1 G bip c)).card := by
  unfold type1Count; congr 1; ext x; simp

private noncomputable def type2Count (c : V → V → Fin 3) : ℕ :=
  open Classical in (Finset.univ.filter (fun a => isType2 G bip c a)).card

private lemma type2Count_eq (c : V → V → Fin 3) [DecidablePred (isType2 G bip c)] :
    type2Count G bip c = (Finset.univ.filter (isType2 G bip c)).card := by
  unfold type2Count; congr 1; ext x; simp

private noncomputable def oddPerCount (c : V → V → Fin 3) : ℕ :=
  open Classical in ∑ i : Fin 3, (Finset.univ.filter (fun a => isOddPer (nextFn G bip c i) a)).card

private lemma oddPerCount_eq (c : V → V → Fin 3)
    [∀ i : Fin 3, DecidablePred (fun a => isOddPer (nextFn G bip c i) a)] :
    oddPerCount G bip c = ∑ i : Fin 3, (Finset.univ.filter (fun a => isOddPer (nextFn G bip c i) a)).card := by
  unfold oddPerCount
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ext x; simp

private lemma oddPerCount_le (c : V → V → Fin 3) : oddPerCount G bip c ≤ 3 * Fintype.card V := by
  classical
  unfold oddPerCount
  calc ∑ i : Fin 3, (Finset.univ.filter (fun a => isOddPer (nextFn G bip c i) a)).card
      ≤ ∑ _i : Fin 3, (Finset.univ : Finset V).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
    _ = 3 * Fintype.card V := by simp

private noncomputable def score (c : V → V → Fin 3) : ℕ :=
  let M := 3 * Fintype.card V + 1
  type1Count G bip c * (M * M) + type2Count G bip c * M + (3 * Fintype.card V - oddPerCount G bip c)

private def IsOptimal (c : V → V → Fin 3) : Prop :=
  IsBSing G bip c ∧ ∀ c', IsBSing G bip c' → score G bip c' ≤ score G bip c

private def IsTop2 (c : V → V → Fin 3) : Prop :=
  IsBSing G bip c ∧ ∀ c', IsBSing G bip c' →
    type1Count G bip c' ≤ type1Count G bip c ∧
    (type1Count G bip c' = type1Count G bip c → type2Count G bip c' ≤ type2Count G bip c)

private lemma isTop2_of_isOptimal {c : V → V → Fin 3} (hopt : IsOptimal G bip c) :
    IsTop2 G bip c := by
  refine ⟨hopt.1, fun c' hc' => ?_⟩
  have hsc := hopt.2 c' hc'
  unfold score at hsc
  have h2c : type2Count G bip c ≤ Fintype.card V := by
    classical exact Finset.card_filter_le _ _
  have h2c' : type2Count G bip c' ≤ Fintype.card V := by
    classical exact Finset.card_filter_le _ _
  have h3c := oddPerCount_le G bip c
  have h3c' := oddPerCount_le G bip c'
  set M := 3 * Fintype.card V + 1
  have hsc' : type1Count G bip c' * (M * M) + type2Count G bip c' * M +
      (3 * Fintype.card V - oddPerCount G bip c') ≤
      type1Count G bip c * (M * M) + type2Count G bip c * M +
      (3 * Fintype.card V - oddPerCount G bip c) := hsc
  have hrem_c : type2Count G bip c * M + (3 * Fintype.card V - oddPerCount G bip c) < M * M := by
    calc type2Count G bip c * M + (3 * Fintype.card V - oddPerCount G bip c)
        < type2Count G bip c * M + M := by omega
      _ = (type2Count G bip c + 1) * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
  have ht1 : type1Count G bip c' ≤ type1Count G bip c := by
    by_contra hlt
    have hge : type1Count G bip c + 1 ≤ type1Count G bip c' := by omega
    have hmul : type1Count G bip c * (M * M) + M * M ≤ type1Count G bip c' * (M * M) := by
      have := Nat.mul_le_mul_right (M * M) hge
      rwa [Nat.add_mul, one_mul] at this
    omega
  refine ⟨ht1, fun heq => ?_⟩
  rw [heq] at hsc'
  by_contra hlt2
  have hge2 : type2Count G bip c + 1 ≤ type2Count G bip c' := by omega
  have hmul2 : type2Count G bip c * M + M ≤ type2Count G bip c' * M := by
    have := Nat.mul_le_mul_right M hge2
    rwa [Nat.add_mul, one_mul] at this
  omega

private lemma exists_optimal (hreg : G.IsRegularOfDegree 3) :
    ∃ c : V → V → Fin 3, IsOptimal G bip c := by
  classical
  let valid : Finset (V → V → Fin 3) := Finset.univ.filter (fun c => IsBSing G bip c)
  obtain ⟨c₀, hc₀⟩ := exists_isBSing G bip hreg
  have hne : valid.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image valid (score G bip) hne
  exact ⟨c, (Finset.mem_filter.mp hc).2, fun c' hc' =>
    hmax c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)⟩

-- Swap Lemma 1: paired_no_other_paired
private lemma paired_no_other_paired (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (htop : IsTop2 G bip c) {i : Fin 3} {a b a₁ : V}
    (ha : isA G bip a) (hab : G.Adj a b) (hcab : c a b = i) (hdeg2 : degIn G c i a = 2)
    (ha1b : G.Adj a₁ b) (hne : a₁ ≠ a) : degIn G c i a₁ ≤ 1 := by
  classical
  by_contra hgt
  have hb : isB G bip b := isB_of_adj_isA G bip ha hab
  have ha1 : isA G bip a₁ := isA_of_adj_isB G bip hb ha1b
  have hcol_ne : c a₁ b ≠ i := fun h => hne (htop.1 b hb a₁ a ha1b hab (h.trans hcab.symm))
  have hdeg_pos_j : 1 ≤ degIn G c (c a₁ b) a₁ := degIn_pos_of_adj G ha1b rfl
  have hsum1 := degIn_sum G hreg c a₁
  have hdeg1_eq2 : degIn G c i a₁ = 2 := by
    generalize hj : c a₁ b = j at hcol_ne hdeg_pos_j
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  let c' := swapAt c b a a₁
  have hc' : IsBSing G bip c' := swapAt_isBSing G bip htop.1 hab ha1b
  have ha_not1 : ¬ isType1 G bip c a :=
    fun h => not_type1_and_type2 G bip hreg h ⟨ha, i, hdeg2⟩
  have ha1_not1 : ¬ isType1 G bip c a₁ :=
    fun h => not_type1_and_type2 G bip hreg h ⟨ha1, i, hdeg1_eq2⟩
  have ha1_is1 : isType1 G bip c' a₁ := by
    refine ⟨ha1, i, ?_⟩
    rw [degIn_swapAt_right G ha1b hne.symm (by rw [hcab]; exact hcol_ne.symm) i]
    rw [if_neg hcol_ne.symm, if_pos hcab.symm, hdeg1_eq2]
  have hcnt := card_filter_eq_add_sub (isType1 G bip c) (isType1 G bip c') {a, a₁} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [isType1]
    exact ⟨fun ⟨h, k, hk⟩ => ⟨h, k, by rwa [degIn_swapAt_other G k hx.1 hx.2]⟩,
      fun ⟨h, k, hk⟩ => ⟨h, k, by rwa [degIn_swapAt_other G k hx.1 hx.2] at hk⟩⟩)
  have hS0 : (({a, a₁} : Finset V).filter (isType1 G bip c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS1 : 1 ≤ (({a, a₁} : Finset V).filter (isType1 G bip c')).card :=
    Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨by simp, ha1_is1⟩⟩
  have hle := (htop.2 c' hc').1
  rw [type1Count_eq, type1Count_eq] at hle
  omega

-- Swap Lemma 2: le00 (with complete Type-2 / Type-3 case split)
private lemma le00 (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (htop : IsTop2 G bip c) {i : Fin 3} {a b a₁ : V}
    (ha : isA G bip a) (hab : G.Adj a b) (hcab : c a b = i) (hdeg1 : degIn G c i a = 1)
    (ha1b : G.Adj a₁ b) (hne : a₁ ≠ a) (hpos : 1 ≤ degIn G c i a₁) :
    inL G bip c i a₁ := by
  classical
  have hb : isB G bip b := isB_of_adj_isA G bip ha hab
  have ha1 : isA G bip a₁ := isA_of_adj_isB G bip hb ha1b
  set j := c a₁ b
  have hji : j ≠ i := fun h => hne (htop.1 b hb a₁ a ha1b hab (h.trans hcab.symm))
  have hdeg_j1 : 1 ≤ degIn G c j a₁ := degIn_pos_of_adj G ha1b rfl
  have hsum1 := degIn_sum G hreg c a₁
  have hsum0 := degIn_sum G hreg c a
  have ha_not1 : ¬ isType1 G bip c a := by
    rintro ⟨_, k, hk⟩
    fin_cases i <;> fin_cases k <;> simp_all <;> omega
  have ha1_not1 : ¬ isType1 G bip c a₁ := by
    rintro ⟨_, k, hk⟩
    have hj' : j ≠ i := hji
    have hd1 : 1 ≤ degIn G c j a₁ := hdeg_j1
    generalize hjdef : j = j' at hj' hd1
    fin_cases i <;> fin_cases j' <;> fin_cases k <;> simp_all <;> omega
  let c' := swapAt c b a a₁
  have hc' : IsBSing G bip c' := swapAt_isBSing G bip htop.1 hab ha1b
  have hcnt1 := card_filter_eq_add_sub (isType1 G bip c) (isType1 G bip c') {a, a₁} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [isType1]
    exact ⟨fun ⟨h, k, hk⟩ => ⟨h, k, by rwa [degIn_swapAt_other G k hx.1 hx.2]⟩,
      fun ⟨h, k, hk⟩ => ⟨h, k, by rwa [degIn_swapAt_other G k hx.1 hx.2] at hk⟩⟩)
  have hcnt2 := card_filter_eq_add_sub (isType2 G bip c) (isType2 G bip c') {a, a₁} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [isType2]
    exact ⟨fun ⟨h, k, hk⟩ => ⟨h, k, by rwa [degIn_swapAt_other G k hx.1 hx.2]⟩,
      fun ⟨h, k, hk⟩ => ⟨h, k, by rwa [degIn_swapAt_other G k hx.1 hx.2] at hk⟩⟩)
  have hS1_0 : (({a, a₁} : Finset V).filter (isType1 G bip c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle1 := (htop.2 c' hc').1
  have hle2 := (htop.2 c' hc').2
  rw [type1Count_eq, type1Count_eq] at hle1 hle2
  rw [type2Count_eq, type2Count_eq] at hle2
  have hdeg1_le1 : degIn G c i a₁ = 1 := by
    by_contra hne1
    have hdeg1_eq2 : degIn G c i a₁ = 2 := by
      have hj' : j ≠ i := hji
      have hd1 : 1 ≤ degIn G c j a₁ := hdeg_j1
      generalize hjdef : j = j' at hj' hd1
      fin_cases i <;> fin_cases j' <;> simp_all <;> omega
    have ha1_is1 : isType1 G bip c' a₁ := by
      refine ⟨ha1, i, ?_⟩
      rw [degIn_swapAt_right G ha1b hne.symm (by rw [hcab]; exact hji.symm) i]
      rw [if_neg hji.symm, if_pos hcab.symm, hdeg1_eq2]
    have hS1_pos : 1 ≤ (({a, a₁} : Finset V).filter (isType1 G bip c')).card :=
      Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨by simp, ha1_is1⟩⟩
    omega
  refine ⟨?_, hdeg1_le1⟩
  rcases type_trichotomy G bip hreg c ha1 with h1 | h2 | h3
  · exact (ha1_not1 h1).elim
  · exact h2
  · exfalso
    have ha1_not2 : ¬ isType2 G bip c a₁ := by
      rintro ⟨_, k, hk⟩
      have := h3.2 k
      omega
    have ha1_is2' : isType2 G bip c' a₁ := by
      refine ⟨ha1, i, ?_⟩
      rw [degIn_swapAt_right G ha1b hne.symm (by rw [hcab]; exact hji.symm) i]
      rw [if_neg hji.symm, if_pos hcab.symm, hdeg1_le1]
    have ha1_not1' : ¬ isType1 G bip c' a₁ :=
      fun h => not_type1_and_type2 G bip hreg h ha1_is2'
    by_cases hj2 : degIn G c j a = 2
    · have ha_is1' : isType1 G bip c' a := by
        refine ⟨ha, j, ?_⟩
        rw [degIn_swapAt_left G hab (by rw [hcab]; exact hji.symm) j]
        rw [if_neg (by rw [hcab]; exact hji), if_pos rfl, hj2]
      have hS1_pos : 1 ≤ (({a, a₁} : Finset V).filter (isType1 G bip c')).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ha_is1'⟩⟩
      omega
    · have ha_not1' : ¬ isType1 G bip c' a := by
        rintro ⟨_, k, hk⟩
        rw [degIn_swapAt_left G hab (by rw [hcab]; exact hji.symm) k] at hk
        by_cases hki : k = i
        · subst hki; rw [if_pos hcab.symm, hdeg1] at hk; omega
        · by_cases hkj : k = j
          · subst hkj; rw [if_neg (by rw [hcab]; exact hji), if_pos rfl] at hk
            exact hj2 (by omega)
          · rw [if_neg (by rw [hcab]; exact hki), if_neg hkj] at hk
            exact ha_not1 ⟨ha, k, hk⟩
      have hS1'_0 : (({a, a₁} : Finset V).filter (isType1 G bip c')).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq1 : (Finset.univ.filter (isType1 G bip c')).card =
          (Finset.univ.filter (isType1 G bip c)).card := by omega
      have hle2' := hle2 heq1
      have ha_is2' : isType2 G bip c' a := by
        by_cases hj1 : degIn G c j a = 1
        · refine ⟨ha, j, ?_⟩
          rw [degIn_swapAt_left G hab (by rw [hcab]; exact hji.symm) j]
          rw [if_neg (by rw [hcab]; exact hji), if_pos rfl, hj1]
        · have hj0 : degIn G c j a = 0 := by
            have hj' : j ≠ i := hji
            have hj1' : degIn G c j a ≠ 1 := hj1
            have hj2' : degIn G c j a ≠ 2 := hj2
            generalize hjdef : j = j' at hj' hj1' hj2'
            fin_cases i <;> fin_cases j' <;> simp_all <;> omega
          obtain ⟨m, hm2, hmi, hmj⟩ : ∃ m : Fin 3, degIn G c m a = 2 ∧ m ≠ i ∧ m ≠ j := by
            have hj' : j ≠ i := hji
            have hj0' : degIn G c j a = 0 := hj0
            generalize hjdef : j = j' at hj' hj0'
            fin_cases i <;> fin_cases j'
            all_goals try exact (hj' rfl).elim
            · exact ⟨2, by simp_all; omega, by decide, by decide⟩
            · exact ⟨1, by simp_all; omega, by decide, by decide⟩
            · exact ⟨2, by simp_all; omega, by decide, by decide⟩
            · exact ⟨0, by simp_all, by decide, by decide⟩
            · exact ⟨1, by simp_all, by decide, by decide⟩
            · exact ⟨0, by simp_all, by decide, by decide⟩
          refine ⟨ha, m, ?_⟩
          rw [degIn_swapAt_left G hab (by rw [hcab]; exact hji.symm) m]
          rw [if_neg (by rw [hcab]; exact hmi), if_neg hmj, hm2]
      have hS2_le1 : (({a, a₁} : Finset V).filter (isType2 G bip c)).card ≤ 1 := by
        have hsub : (({a, a₁} : Finset V).filter (isType2 G bip c)) ⊆ {a} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl
          · rfl
          · exact (ha1_not2 hx.2).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      have hS2'_eq2 : (({a, a₁} : Finset V).filter (isType2 G bip c')).card = 2 := by
        have heqS : (({a, a₁} : Finset V).filter (isType2 G bip c')) = {a, a₁} := by
          rw [Finset.filter_eq_self]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [heqS, Finset.card_pair hne.symm]
      omega

-- Swap Lemma 3: next_unique
private lemma next_unique (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (htop : IsTop2 G bip c) {i : Fin 3} {a a₁ a₂ : V}
    (h₁ : isNext G bip c i a a₁) (h₂ : isNext G bip c i a a₂) : a₁ = a₂ := by
  classical
  by_contra hne
  set b₀ := mate G c i a
  set b₁ := mate G c i a₁
  set b₂ := mate G c i a₂
  have hb₀₁ : b₀ ≠ b₁ := fun h => h₁.2.2.1 (mate_inj G bip htop.1 h₁.1 h₁.2.1 h)
  have hb₀₂ : b₀ ≠ b₂ := fun h => h₂.2.2.1 (mate_inj G bip htop.1 h₂.1 h₂.2.1 h)
  have hb₁₂ : b₁ ≠ b₂ := fun h => hne (mate_inj G bip htop.1 h₁.2.1 h₂.2.1 h)
  let c₁ := swapAt c b₁ a a₁
  have hc₁ : IsBSing G bip c₁ := swapAt_isBSing G bip htop.1 h₁.2.2.2 (mate_spec G bip h₁.2.1).1
  let c₂ := swapAt c₁ b₂ a a₂
  have hc₂ : IsBSing G bip c₂ := swapAt_isBSing G bip hc₁ h₂.2.2.2 (mate_spec G bip h₂.2.1).1
  have ha_is1 : isType1 G bip c₂ a := by
    refine ⟨h₁.1.1.1, i, ?_⟩
    have hsub : ({b₀, b₁, b₂} : Finset V) ⊆ (G.neighborFinset a).filter (fun b => c₂ a b = i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, G.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · refine ⟨(mate_spec G bip h₁.1).1, ?_⟩
        simp only [c₂, c₁, swapAt, hb₀₁, hb₀₂, ite_false]
        exact (mate_spec G bip h₁.1).2
      · refine ⟨h₁.2.2.2, ?_⟩
        simp only [c₂, c₁, swapAt, hb₁₂, ite_false, ite_true]
        exact (mate_spec G bip h₁.2.1).2
      · refine ⟨h₂.2.2.2, ?_⟩
        simp only [c₂, c₁, swapAt, hb₁₂.symm, ite_true, ite_false]
        exact (mate_spec G bip h₂.2.1).2
    have h3 : ({b₀, b₁, b₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hb₀₁, hb₀₂]), Finset.card_pair hb₁₂]
    have hle : degIn G c₂ i a ≤ 3 := by
      unfold degIn
      calc ((G.neighborFinset a).filter (fun b => c₂ a b = i)).card
          ≤ (G.neighborFinset a).card := Finset.card_filter_le _ _
        _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg a]
    have hge : 3 ≤ degIn G c₂ i a := h3 ▸ Finset.card_le_card hsub
    omega
  have hcnt := card_filter_eq_add_sub (isType1 G bip c) (isType1 G bip c₂) {a, a₁, a₂} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hdeg_eq : ∀ k, degIn G c₂ k x = degIn G c k x := fun k => by
      rw [degIn_swapAt_other G k hx.1 hx.2.2, degIn_swapAt_other G k hx.1 hx.2.1]
    simp only [isType1, hdeg_eq])
  have hS0 : (({a, a₁, a₂} : Finset V).filter (isType1 G bip c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact fun h => not_type1_and_type2 G bip hreg h h₁.1.1
    · exact fun h => not_type1_and_type2 G bip hreg h h₁.2.1.1
    · exact fun h => not_type1_and_type2 G bip hreg h h₂.2.1.1
  have hS1 : 1 ≤ (({a, a₁, a₂} : Finset V).filter (isType1 G bip c₂)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ha_is1⟩⟩
  have hle := (htop.2 c₂ hc₂).1
  rw [type1Count_eq, type1Count_eq] at hle
  omega

private noncomputable def thirdNbr (c : V → V → Fin 3) (i : Fin 3) (a : V) : V :=
  open Classical in
  if h : ∃ a₁, nextFn G bip c i a = some a₁ ∧
      ∃ b', G.Adj a b' ∧ b' ≠ mate G c i a ∧ b' ≠ mate G c i a₁
  then Classical.choose (Classical.choose_spec h).2
  else Classical.arbitrary V

private lemma thirdNbr_spec (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {i : Fin 3} {a a₁ : V} (hnext : nextFn G bip c i a = some a₁) :
    G.Adj a (thirdNbr G bip c i a) ∧
    thirdNbr G bip c i a ≠ mate G c i a ∧
    thirdNbr G bip c i a ≠ mate G c i a₁ ∧
    G.neighborFinset a = {mate G c i a, mate G c i a₁, thirdNbr G bip c i a} := by
  classical
  have hisN := isNext_of_nextFn_eq_some G bip hnext
  have hb01 : mate G c i a ≠ mate G c i a₁ :=
    fun h => hisN.2.2.1 (mate_inj G bip hc hisN.1 hisN.2.1 h)
  have hex_b : ∃ b', G.Adj a b' ∧ b' ≠ mate G c i a ∧ b' ≠ mate G c i a₁ := by
    have hcard : ((G.neighborFinset a).erase (mate G c i a) |>.erase (mate G c i a₁)).card = 1 := by
      have hm1 : mate G c i a₁ ∈ (G.neighborFinset a).erase (mate G c i a) :=
        Finset.mem_erase.mpr ⟨hb01.symm, (G.mem_neighborFinset a _).mpr hisN.2.2.2⟩
      rw [Finset.card_erase_of_mem hm1,
        Finset.card_erase_of_mem ((G.mem_neighborFinset a _).mpr (mate_spec G bip hisN.1).1),
        G.card_neighborFinset_eq_degree, hreg a]
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [hcard]; omega :
      0 < ((G.neighborFinset a).erase (mate G c i a) |>.erase (mate G c i a₁)).card)
    rw [Finset.mem_erase, Finset.mem_erase, G.mem_neighborFinset] at hb'
    exact ⟨b', hb'.2.2, hb'.2.1, hb'.1⟩
  have hex : ∃ a₁', nextFn G bip c i a = some a₁' ∧
      ∃ b', G.Adj a b' ∧ b' ≠ mate G c i a ∧ b' ≠ mate G c i a₁' := ⟨a₁, hnext, hex_b⟩
  have hch : Classical.choose hex = a₁ := Option.some.inj ((Classical.choose_spec hex).1.symm.trans hnext)
  have hspec : G.Adj a (thirdNbr G bip c i a) ∧
      thirdNbr G bip c i a ≠ mate G c i a ∧ thirdNbr G bip c i a ≠ mate G c i a₁ := by
    unfold thirdNbr
    rw [dif_pos hex]
    simpa [hch] using Classical.choose_spec (Classical.choose_spec hex).2
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  have hsub : ({mate G c i a, mate G c i a₁, thirdNbr G bip c i a} : Finset V) ⊆ G.neighborFinset a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact (mate_spec G bip hisN.1).1
    · exact hisN.2.2.2
    · exact hspec.1
  have hcard : ({mate G c i a, mate G c i a₁, thirdNbr G bip c i a} : Finset V).card =
      (G.neighborFinset a).card := by
    rw [Finset.card_insert_of_notMem (by simp [hb01, hspec.2.1.symm]),
      Finset.card_pair hspec.2.2.symm, G.card_neighborFinset_eq_degree, hreg a]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

-- Swap Lemma 4: le2
private lemma le2 (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (htop : IsTop2 G bip c) {i : Fin 3} {a a₁ : V} (hnext : nextFn G bip c i a = some a₁) :
    isType1 G bip c (owner G c i (thirdNbr G bip c i a)) ∧
    degIn G c i (owner G c i (thirdNbr G bip c i a)) = 3 := by
  classical
  have hisN := isNext_of_nextFn_eq_some G bip hnext
  obtain ⟨hb'_adj, hb'_ne0, hb'_ne1, _⟩ := thirdNbr_spec G bip hreg htop.1 hnext
  set b₀ := mate G c i a
  set b₁ := mate G c i a₁
  set b' := thirdNbr G bip c i a
  have hb'B : isB G bip b' := isB_of_adj_isA G bip hisN.1.1.1 hb'_adj
  set v := owner G c i b'
  obtain ⟨hv_adj, hv_col⟩ := owner_spec G bip hreg htop.1 hb'B i
  have h1 : isType1 G bip c v := by
    by_contra hv_not1
    have hb₀₁ : b₀ ≠ b₁ := fun h => hisN.2.2.1 (mate_inj G bip htop.1 hisN.1 hisN.2.1 h)
    let c₁ := swapAt c b₁ a a₁
    have hc₁ : IsBSing G bip c₁ := swapAt_isBSing G bip htop.1 hisN.2.2.2 (mate_spec G bip hisN.2.1).1
    let c₂ := swapAt c₁ b' a v
    have hc₂ : IsBSing G bip c₂ := swapAt_isBSing G bip hc₁ hb'_adj hv_adj
    have ha_is1 : isType1 G bip c₂ a := by
      refine ⟨hisN.1.1.1, i, ?_⟩
      have hsub : ({b₀, b₁, b'} : Finset V) ⊆ (G.neighborFinset a).filter (fun b => c₂ a b = i) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter, G.mem_neighborFinset]
        rcases hx with rfl | rfl | rfl
        · refine ⟨(mate_spec G bip hisN.1).1, ?_⟩
          simp only [c₂, c₁, swapAt, hb₀₁, hb'_ne0.symm, ite_false]
          exact (mate_spec G bip hisN.1).2
        · refine ⟨hisN.2.2.2, ?_⟩
          simp only [c₂, c₁, swapAt, hb'_ne1.symm, ite_false, ite_true]
          exact (mate_spec G bip hisN.2.1).2
        · refine ⟨hb'_adj, ?_⟩
          simp only [c₂, c₁, swapAt, hb'_ne1, ite_true, ite_false]
          exact hv_col
      have h3 : ({b₀, b₁, b'} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hb₀₁, hb'_ne0.symm]), Finset.card_pair hb'_ne1.symm]
      have hle : degIn G c₂ i a ≤ 3 := by
        unfold degIn
        calc ((G.neighborFinset a).filter (fun b => c₂ a b = i)).card
            ≤ (G.neighborFinset a).card := Finset.card_filter_le _ _
          _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg a]
      have hge : 3 ≤ degIn G c₂ i a := h3 ▸ Finset.card_le_card hsub
      omega
    have hcnt := card_filter_eq_add_sub (isType1 G bip c) (isType1 G bip c₂) {a, a₁, v} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hdeg_eq : ∀ k, degIn G c₂ k x = degIn G c k x := fun k => by
        rw [degIn_swapAt_other G k hx.1 hx.2.2, degIn_swapAt_other G k hx.1 hx.2.1]
      simp only [isType1, hdeg_eq])
    have hS0 : (({a, a₁, v} : Finset V).filter (isType1 G bip c)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact fun h => not_type1_and_type2 G bip hreg h hisN.1.1
      · exact fun h => not_type1_and_type2 G bip hreg h hisN.2.1.1
      · exact hv_not1
    have hS1 : 1 ≤ (({a, a₁, v} : Finset V).filter (isType1 G bip c₂)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ha_is1⟩⟩
    have hle := (htop.2 c₂ hc₂).1
    rw [type1Count_eq, type1Count_eq] at hle
    omega
  exact ⟨h1, degIn_eq_three_of_type1 G bip hreg h1 hv_adj hv_col⟩

-- Swap Lemma 5: le20
private lemma le20 (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (htop : IsTop2 G bip c) {i : Fin 3} {x₁ x₂ y₁ y₂ : V}
    (hper1 : isPer (nextFn G bip c i) x₁) (hper2 : isPer (nextFn G bip c i) x₂)
    (hdisj : Disjoint (orbit (nextFn G bip c i) x₁) (orbit (nextFn G bip c i) x₂))
    (hn1 : nextFn G bip c i x₁ = some y₁) (hn2 : nextFn G bip c i x₂ = some y₂)
    (hv_eq : owner G c i (thirdNbr G bip c i x₁) = owner G c i (thirdNbr G bip c i x₂)) :
    thirdNbr G bip c i x₁ = thirdNbr G bip c i x₂ := by
  classical
  by_contra hb_ne
  have hisN1 := isNext_of_nextFn_eq_some G bip hn1
  have hisN2 := isNext_of_nextFn_eq_some G bip hn2
  obtain ⟨hb'1_adj, hb'1_ne0, hb'1_ne1, _⟩ := thirdNbr_spec G bip hreg htop.1 hn1
  obtain ⟨hb'2_adj, hb'2_ne0, hb'2_ne1, _⟩ := thirdNbr_spec G bip hreg htop.1 hn2
  obtain ⟨hv_t1, _⟩ := le2 G bip hreg htop hn1
  set v := owner G c i (thirdNbr G bip c i x₁)
  set mx1 := mate G c i x₁
  set my1 := mate G c i y₁
  set b'1 := thirdNbr G bip c i x₁
  set mx2 := mate G c i x₂
  set my2 := mate G c i y₂
  set b'2 := thirdNbr G bip c i x₂
  have hx1_orb : x₁ ∈ orbit (nextFn G bip c i) x₁ := orbit_self _ _
  have hy1_orb : y₁ ∈ orbit (nextFn G bip c i) x₁ := (mem_orbit_iff _ _ _).mpr ⟨1, hn1⟩
  have hx2_orb : x₂ ∈ orbit (nextFn G bip c i) x₂ := orbit_self _ _
  have hy2_orb : y₂ ∈ orbit (nextFn G bip c i) x₂ := (mem_orbit_iff _ _ _).mpr ⟨1, hn2⟩
  have hne_x1x2 : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hdisj hx1_orb (h ▸ hx2_orb)
  have hne_x1y2 : x₁ ≠ y₂ := fun h => Finset.disjoint_left.mp hdisj hx1_orb (h ▸ hy2_orb)
  have hne_y1x2 : y₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hdisj hy1_orb (h ▸ hx2_orb)
  have hne_y1y2 : y₁ ≠ y₂ := fun h => Finset.disjoint_left.mp hdisj hy1_orb (h ▸ hy2_orb)
  have hmx1_my1 : mx1 ≠ my1 := fun h => hisN1.2.2.1 (mate_inj G bip htop.1 hisN1.1 hisN1.2.1 h)
  have hmx2_my2 : mx2 ≠ my2 := fun h => hisN2.2.2.1 (mate_inj G bip htop.1 hisN2.1 hisN2.2.1 h)
  have hmx1_my2 : mx1 ≠ my2 := fun h => hne_x1y2 (mate_inj G bip htop.1 hisN1.1 hisN2.2.1 h)
  have hmx2_my1 : mx2 ≠ my1 := fun h => hne_y1x2 (mate_inj G bip htop.1 hisN1.2.1 hisN2.1 h.symm)
  have hmy1_my2 : my1 ≠ my2 := fun h => hne_y1y2 (mate_inj G bip htop.1 hisN1.2.1 hisN2.2.1 h)
  have hne_mate_b' : ∀ {z : V} (hz : inL G bip c i z) {b' : V},
      owner G c i b' = v → mate G c i z ≠ b' := by
    intro z hz b' hvo hEq
    have hzv : z = v := by rw [← owner_mate G bip hreg htop.1 hz, hEq, hvo]
    exact not_type1_and_type2 G bip hreg (hzv ▸ hv_t1) hz.1
  have hmx1_b'2 : mx1 ≠ b'2 := hne_mate_b' hisN1.1 hv_eq.symm
  have hmy1_b'2 : my1 ≠ b'2 := hne_mate_b' hisN1.2.1 hv_eq.symm
  have hmx2_b'1 : mx2 ≠ b'1 := hne_mate_b' hisN2.1 rfl
  have hmy2_b'1 : my2 ≠ b'1 := hne_mate_b' hisN2.2.1 rfl
  have hb'1B : isB G bip b'1 := isB_of_adj_isA G bip hisN1.1.1.1 hb'1_adj
  have hb'2B : isB G bip b'2 := isB_of_adj_isA G bip hisN2.1.1.1 hb'2_adj
  obtain ⟨hv_adj1, hv_col1⟩ := owner_spec G bip hreg htop.1 hb'1B i
  obtain ⟨hv_adj2, hv_col2⟩ := owner_spec G bip hreg htop.1 hb'2B i
  rw [← hv_eq] at hv_adj2 hv_col2
  let c₁ := swapAt c my1 x₁ y₁
  let c₂ := swapAt c₁ b'1 x₁ v
  let c₃ := swapAt c₂ my2 x₂ y₂
  let c₄ := swapAt c₃ b'2 x₂ v
  have hc₁ : IsBSing G bip c₁ := swapAt_isBSing G bip htop.1 hisN1.2.2.2 (mate_spec G bip hisN1.2.1).1
  have hc₂ : IsBSing G bip c₂ := swapAt_isBSing G bip hc₁ hb'1_adj hv_adj1
  have hc₃ : IsBSing G bip c₃ := swapAt_isBSing G bip hc₂ hisN2.2.2.2 (mate_spec G bip hisN2.2.1).1
  have hc₄ : IsBSing G bip c₄ := swapAt_isBSing G bip hc₃ hb'2_adj hv_adj2
  have hx1_is1 : isType1 G bip c₄ x₁ := by
    refine ⟨hisN1.1.1.1, i, ?_⟩
    have hsub : ({mx1, my1, b'1} : Finset V) ⊆ (G.neighborFinset x₁).filter (fun b => c₄ x₁ b = i) := by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_filter, G.mem_neighborFinset]
      rcases hb with rfl | rfl | rfl
      · refine ⟨(mate_spec G bip hisN1.1).1, ?_⟩
        simp only [c₄, c₃, c₂, c₁, swapAt, hmx1_my1, hb'1_ne0.symm, hmx1_my2, hmx1_b'2,
          ite_false]
        exact (mate_spec G bip hisN1.1).2
      · refine ⟨hisN1.2.2.2, ?_⟩
        simp only [c₄, c₃, c₂, c₁, swapAt, hb'1_ne1.symm, hmy1_my2, hmy1_b'2,
          ite_false, ite_true]
        exact (mate_spec G bip hisN1.2.1).2
      · refine ⟨hb'1_adj, ?_⟩
        simp only [c₄, c₃, c₂, c₁, swapAt, hb_ne, hmy2_b'1.symm, hb'1_ne1,
          ite_false, ite_true]
        exact hv_col1
    have h3 : ({mx1, my1, b'1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hmx1_my1, hb'1_ne0.symm]), Finset.card_pair hb'1_ne1.symm]
    have hle : degIn G c₄ i x₁ ≤ 3 := by
      unfold degIn
      calc ((G.neighborFinset x₁).filter (fun b => c₄ x₁ b = i)).card
          ≤ (G.neighborFinset x₁).card := Finset.card_filter_le _ _
        _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg x₁]
    have hge : 3 ≤ degIn G c₄ i x₁ := h3 ▸ Finset.card_le_card hsub
    omega
  have hx2_is1 : isType1 G bip c₄ x₂ := by
    refine ⟨hisN2.1.1.1, i, ?_⟩
    have hsub : ({mx2, my2, b'2} : Finset V) ⊆ (G.neighborFinset x₂).filter (fun b => c₄ x₂ b = i) := by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_filter, G.mem_neighborFinset]
      rcases hb with rfl | rfl | rfl
      · refine ⟨(mate_spec G bip hisN2.1).1, ?_⟩
        simp only [c₄, c₃, c₂, c₁, swapAt, hmx2_my1, hmx2_b'1, hmx2_my2, hb'2_ne0.symm,
          ite_false]
        exact (mate_spec G bip hisN2.1).2
      · refine ⟨hisN2.2.2.2, ?_⟩
        simp only [c₄, c₃, c₂, c₁, swapAt, hb'2_ne1.symm, hmy1_my2.symm, hmy2_b'1,
          ite_false, ite_true]
        exact (mate_spec G bip hisN2.2.1).2
      · refine ⟨hb'2_adj, ?_⟩
        simp only [c₄, c₃, c₂, c₁, swapAt, Ne.symm hb_ne, hmy1_b'2.symm, hb'2_ne1,
          ite_false, ite_true]
        exact hv_col2
    have h3 : ({mx2, my2, b'2} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hmx2_my2, hb'2_ne0.symm]), Finset.card_pair hb'2_ne1.symm]
    have hle : degIn G c₄ i x₂ ≤ 3 := by
      unfold degIn
      calc ((G.neighborFinset x₂).filter (fun b => c₄ x₂ b = i)).card
          ≤ (G.neighborFinset x₂).card := Finset.card_filter_le _ _
        _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg x₂]
    have hge : 3 ≤ degIn G c₄ i x₂ := h3 ▸ Finset.card_le_card hsub
    omega
  let S : Finset V := {x₁, x₂, y₁, y₂, v}
  have hcnt := card_filter_eq_add_sub (isType1 G bip c) (isType1 G bip c₄) S (by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hdeg_eq : ∀ k, degIn G c₄ k x = degIn G c k x := fun k => by
      rw [degIn_swapAt_other G k hx.2.1 hx.2.2.2.2,
        degIn_swapAt_other G k hx.2.1 hx.2.2.2.1,
        degIn_swapAt_other G k hx.1 hx.2.2.2.2,
        degIn_swapAt_other G k hx.1 hx.2.2.1]
    simp only [isType1, hdeg_eq])
  have hS_old : (S.filter (isType1 G bip c)).card ≤ 1 := by
    have hsub : S.filter (isType1 G bip c) ⊆ {v} := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.1 with rfl | rfl | rfl | rfl | rfl
      · exact (not_type1_and_type2 G bip hreg hx.2 hisN1.1.1).elim
      · exact (not_type1_and_type2 G bip hreg hx.2 hisN2.1.1).elim
      · exact (not_type1_and_type2 G bip hreg hx.2 hisN1.2.1.1).elim
      · exact (not_type1_and_type2 G bip hreg hx.2 hisN2.2.1.1).elim
      · rfl
    exact (Finset.card_le_card hsub).trans (by simp)
  have hS_new : 2 ≤ (S.filter (isType1 G bip c₄)).card := by
    have hsub : ({x₁, x₂} : Finset V) ⊆ S.filter (isType1 G bip c₄) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by simp [S], hx1_is1⟩
      · exact Finset.mem_filter.mpr ⟨by simp [S], hx2_is1⟩
    have h2 : ({x₁, x₂} : Finset V).card = 2 := Finset.card_pair hne_x1x2
    exact h2 ▸ Finset.card_le_card hsub
  have hle := (htop.2 c₄ hc₄).1
  rw [type1Count_eq, type1Count_eq] at hle
  omega

private lemma fin3_third_eq {a b c d : Fin 3} (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_sum_perm {a b c : Fin 3} (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (f : Fin 3 → ℕ) : f 0 + f 1 + f 2 = f a + f b + f c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> omega

private lemma fin3_val_eq_two {a b k : Fin 3} {f : Fin 3 → ℕ}
    (hsum : f 0 + f 1 + f 2 = 3) (ha : f a = 1) (hk : f k = 2)
    (hba : b ≠ a) (hb : 1 ≤ f b) : f b = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all

-- Swap Lemma 6: le21
private lemma le21 (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hopt : IsOptimal G bip c) {i : Fin 3} {a₀ a₁ : V}
    (hper0 : isPer (nextFn G bip c i) a₀)
    (hn0 : nextFn G bip c i a₀ = some a₁)
    (hb'_eq : thirdNbr G bip c i a₀ = thirdNbr G bip c i a₁) :
    Even (minPeriod (nextFn G bip c i) a₀) := by
  classical
  by_contra hnot_even
  have hodd0 : Odd (minPeriod (nextFn G bip c i) a₀) := Nat.not_even_iff_odd.mp hnot_even
  have htop := isTop2_of_isOptimal G bip hopt
  have hper1 := (isPer_step hper0 hn0).1
  obtain ⟨a₂, hn1⟩ := stepN_isSome_of_isPer hper1 1
  rw [stepN_one] at hn1
  have hisN0 := isNext_of_nextFn_eq_some G bip hn0
  have hisN1 := isNext_of_nextFn_eq_some G bip hn1
  obtain ⟨hb'0_adj, hb'0_ne0, hb'0_ne1, hnbr0⟩ := thirdNbr_spec G bip hreg htop.1 hn0
  obtain ⟨hb'1_adj, hb'1_ne0, hb'1_ne1, hnbr1⟩ := thirdNbr_spec G bip hreg htop.1 hn1
  set b₀ := mate G c i a₀
  set b₁ := mate G c i a₁
  set b₂ := mate G c i a₂
  set b' := thirdNbr G bip c i a₀
  rw [← hb'_eq] at hb'1_adj hb'1_ne0 hb'1_ne1 hnbr1
  have hb₀₁ : b₀ ≠ b₁ := fun h => hisN0.2.2.1 (mate_inj G bip htop.1 hisN0.1 hisN0.2.1 h)
  have hb₁₂ : b₁ ≠ b₂ := fun h => hisN1.2.2.1 (mate_inj G bip htop.1 hisN1.1 hisN1.2.1 h)
  -- Colors of paired edges of a₀ (color j) and a₁ (color m)
  set j := c a₀ b₁
  set m := c a₁ b₂
  have hji : j ≠ i := by
    intro h
    have := mate_eq_of G bip hisN0.1 hisN0.2.2.2 h
    exact hb₀₁ this
  have hmi : m ≠ i := by
    intro h
    have := mate_eq_of G bip hisN1.1 hisN1.2.2.2 h
    exact hb₁₂ this
  have ha0_degj : degIn G c j a₀ = 2 := by
    obtain ⟨_, k, hk⟩ := hisN0.1.1
    exact fin3_val_eq_two (f := fun r => degIn G c r a₀)
      (degIn_sum G hreg c a₀) hisN0.1.2 hk hji (degIn_pos_of_adj G hisN0.2.2.2 rfl)
  have ha1_degm : degIn G c m a₁ = 2 := by
    obtain ⟨_, k, hk⟩ := hisN1.1.1
    exact fin3_val_eq_two (f := fun r => degIn G c r a₁)
      (degIn_sum G hreg c a₁) hisN1.1.2 hk hmi (degIn_pos_of_adj G hisN1.2.2.2 rfl)
  have hca0b' : c a₀ b' = j := by
    by_contra hne
    have hni : c a₀ b' ≠ i := fun h => hb'0_ne0 (mate_eq_of G bip hisN0.1 hb'0_adj h).symm
    have hpos : 1 ≤ degIn G c (c a₀ b') a₀ := degIn_pos_of_adj G hb'0_adj rfl
    have hs := degIn_sum G hreg c a₀
    have hp := fin3_sum_perm hji hni (Ne.symm hne) (fun r => degIn G c r a₀)
    have h1 := hisN0.1.2
    omega
  have hca1b' : c a₁ b' = m := by
    by_contra hne
    have hni : c a₁ b' ≠ i := fun h => hb'1_ne0 (mate_eq_of G bip hisN1.1 hb'1_adj h).symm
    have hpos : 1 ≤ degIn G c (c a₁ b') a₁ := degIn_pos_of_adj G hb'1_adj rfl
    have hs := degIn_sum G hreg c a₁
    have hp := fin3_sum_perm hmi hni (Ne.symm hne) (fun r => degIn G c r a₁)
    have h1 := hisN1.1.2
    omega
  have hjm : j ≠ m := by
    intro h
    have hb'B : isB G bip b' := isB_of_adj_isA G bip hisN0.1.1.1 hb'0_adj
    exact hisN0.2.2.1 (htop.1 b' hb'B a₀ a₁ hb'0_adj hb'1_adj (hca0b'.trans (h.trans hca1b'.symm)))
  have ha0_degm : degIn G c m a₀ = 0 := by
    have hs := degIn_sum G hreg c a₀
    have hp := fin3_sum_perm hji hmi hjm (fun r => degIn G c r a₀)
    have h1 := hisN0.1.2
    omega
  have ha1_degj : degIn G c j a₁ = 0 := by
    have hs := degIn_sum G hreg c a₁
    have hp := fin3_sum_perm hji hmi hjm (fun r => degIn G c r a₁)
    have h1 := hisN1.1.2
    omega
  -- Swap at b₁ between a₀ and a₁
  let c' := swapAt c b₁ a₀ a₁
  have hc' : IsBSing G bip c' := swapAt_isBSing G bip htop.1 hisN0.2.2.2 (mate_spec G bip hisN0.2.1).1
  have hca1b1 : c a₁ b₁ = i := (mate_spec G bip hisN0.2.1).2
  have hdeg0' : ∀ k, degIn G c' k a₀ =
      if k = j then 1 else if k = i then 2 else 0 := by
    intro k
    rw [degIn_swapAt_left G hisN0.2.2.2 (by rw [hca1b1]; exact hji) k, hca1b1]
    by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl, if_pos rfl, ha0_degj]
    · by_cases hki : k = i
      · subst hki; rw [if_neg hkj, if_pos rfl, if_neg hkj, if_pos rfl, hisN0.1.2]
      · rw [if_neg hkj, if_neg hki, if_neg hkj, if_neg hki]
        rw [fin3_third_eq hji hmi hjm hki hkj, ha0_degm]
  have hdeg1' : ∀ k, degIn G c' k a₁ =
      if k = i then 0 else if k = j then 1 else 2 := by
    intro k
    rw [degIn_swapAt_right G (mate_spec G bip hisN0.2.1).1 hisN0.2.2.1 (by rw [hca1b1]; exact hji) k, hca1b1]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, if_pos rfl, hisN1.1.2]
    · by_cases hkj : k = j
      · subst hkj; rw [if_neg hki, if_pos rfl, if_neg hki, if_pos rfl, ha1_degj]
      · rw [if_neg hki, if_neg hkj, if_neg hki, if_neg hkj]
        rw [fin3_third_eq hji hmi hjm hki hkj, ha1_degm]
  have ha0_t2' : isType2 G bip c' a₀ := ⟨hisN0.1.1.1, i, by rw [hdeg0' i, if_neg hji.symm, if_pos rfl]⟩
  have ha1_t2' : isType2 G bip c' a₁ := ⟨hisN1.1.1.1, m, by rw [hdeg1' m, if_neg hmi, if_neg hjm.symm]⟩
  have ht1_eq : type1Count G bip c' = type1Count G bip c := by
    have hcnt := card_filter_eq_add_sub (isType1 G bip c) (isType1 G bip c') {a₀, a₁} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hdeg_eq : ∀ k, degIn G c' k x = degIn G c k x := fun k =>
        degIn_swapAt_other G k hx.1 hx.2
      simp only [isType1, hdeg_eq])
    have h0 : (({a₀, a₁} : Finset V).filter (isType1 G bip c)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h => not_type1_and_type2 G bip hreg h hisN0.1.1
      · exact fun h => not_type1_and_type2 G bip hreg h hisN1.1.1
    have h0' : (({a₀, a₁} : Finset V).filter (isType1 G bip c')).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h => not_type1_and_type2 G bip hreg h ha0_t2'
      · exact fun h => not_type1_and_type2 G bip hreg h ha1_t2'
    rw [type1Count_eq, type1Count_eq]; omega
  have ht2_eq : type2Count G bip c' = type2Count G bip c := by
    have hcnt := card_filter_eq_add_sub (isType2 G bip c) (isType2 G bip c') {a₀, a₁} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hdeg_eq : ∀ k, degIn G c' k x = degIn G c k x := fun k =>
        degIn_swapAt_other G k hx.1 hx.2
      simp only [isType2, hdeg_eq])
    have h2 : (({a₀, a₁} : Finset V).filter (isType2 G bip c)) = {a₀, a₁} := by
      rw [Finset.filter_eq_self]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hisN0.1.1; exact hisN1.1.1]
    have h2' : (({a₀, a₁} : Finset V).filter (isType2 G bip c')) = {a₀, a₁} := by
      rw [Finset.filter_eq_self]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [type2Count_eq, type2Count_eq]; rw [h2, h2'] at hcnt; omega
  have htop' : IsTop2 G bip c' := ⟨hc', fun d hd => by
    rw [ht1_eq, ht2_eq]; exact htop.2 d hd⟩
  have huniq : ∀ k x y₁ y₂, isNext G bip c k x y₁ → isNext G bip c k x y₂ → y₁ = y₂ :=
    fun _ _ _ _ => next_unique G bip hreg htop
  have huniq' : ∀ k x y₁ y₂, isNext G bip c' k x y₁ → isNext G bip c' k x y₂ → y₁ = y₂ :=
    fun _ _ _ _ => next_unique G bip hreg htop'
  -- Helper: mate unchanged for x ∉ {a₀, a₁}
  have hmate_other : ∀ k x, x ≠ a₀ → x ≠ a₁ →
      (inL G bip c' k x ↔ inL G bip c k x) ∧
      (inL G bip c k x → mate G c' k x = mate G c k x) := by
    intro k x hx0 hx1
    have hdeg_eq : ∀ r, degIn G c' r x = degIn G c r x := fun r =>
      degIn_swapAt_other G r hx0 hx1
    have hin : inL G bip c' k x ↔ inL G bip c k x := by
      simp only [inL, isType2, hdeg_eq]
    refine ⟨hin, fun hkx => ?_⟩
    obtain ⟨hadj, hcol⟩ := mate_spec G bip hkx
    have hcol' : c' x (mate G c k x) = k := by
      simp only [c', swapAt, hx0, hx1, ite_false]
      split_ifs with hm
      · exact hm ▸ hcol
      · exact hcol
    exact mate_eq_of G bip (hin.mpr hkx) hadj hcol'
  -- 1. Color m: identical odd-periodic set
  have hcard_m : (Finset.univ.filter (fun a => isOddPer (nextFn G bip c' m) a)).card =
      (Finset.univ.filter (fun a => isOddPer (nextFn G bip c m) a)).card := by
    have hin_m : ∀ x, inL G bip c' m x ↔ inL G bip c m x := by
      intro x
      by_cases hx0 : x = a₀
      · subst hx0; simp [inL, hdeg0' m, hjm.symm, hmi, ha0_degm]
      · by_cases hx1 : x = a₁
        · subst hx1; simp [inL, hdeg1' m, hmi, hjm.symm, ha1_degm]
        · exact (hmate_other m x hx0 hx1).1
    have hnext_m : nextFn G bip c' m = nextFn G bip c m := by
      funext x
      have hisN_m : ∀ y, isNext G bip c' m x y ↔ isNext G bip c m x y := by
        intro y
        have hmx : x ≠ a₀ ∧ x ≠ a₁ → y ≠ a₀ ∧ y ≠ a₁ →
            (isNext G bip c' m x y ↔ isNext G bip c m x y) := by
          rintro ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
          simp only [isNext, hin_m]
          constructor <;> rintro ⟨h1, h2, h3, h4⟩
          · rw [(hmate_other m y hy0 hy1).2 h2] at h4; exact ⟨h1, h2, h3, h4⟩
          · rw [(hmate_other m y hy0 hy1).2 h2]; exact ⟨h1, h2, h3, h4⟩
        by_cases hxm : inL G bip c m x
        · by_cases hym : inL G bip c m y
          · have hx0 : x ≠ a₀ := fun h => by subst h; have := hxm.2; omega
            have hx1 : x ≠ a₁ := fun h => by subst h; have := hxm.2; omega
            have hy0 : y ≠ a₀ := fun h => by subst h; have := hym.2; omega
            have hy1 : y ≠ a₁ := fun h => by subst h; have := hym.2; omega
            exact hmx ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
          · simp [isNext, hin_m, hym]
        · simp [isNext, hin_m, hxm]
      cases h1 : nextFn G bip c m x with
      | none =>
        cases h2 : nextFn G bip c' m x with
        | none => rfl
        | some y =>
          have hy := (hisN_m y).mp (isNext_of_nextFn_eq_some G bip h2)
          rw [(nextFn_eq_some_iff G bip (huniq m)).mpr hy] at h1
          cases h1
      | some y =>
        have hy := (hisN_m y).mpr (isNext_of_nextFn_eq_some G bip h1)
        exact (nextFn_eq_some_iff G bip (huniq' m)).mpr hy
    rw [hnext_m]
  -- 2. Color i: strict subset (a₀ lost!)
  have hcard_i : (Finset.univ.filter (fun a => isOddPer (nextFn G bip c' i) a)).card <
      (Finset.univ.filter (fun a => isOddPer (nextFn G bip c i) a)).card := by
    have ha0_not_in' : ¬ inL G bip c' i a₀ := by
      intro h; have := h.2; rw [hdeg0' i, if_neg hji.symm, if_pos rfl] at this; omega
    have ha1_not_in' : ¬ inL G bip c' i a₁ := by
      intro h; have := h.2; rw [hdeg1' i, if_pos rfl] at this; omega
    have hsub : Finset.univ.filter (fun a => isOddPer (nextFn G bip c' i) a) ⊂
        Finset.univ.filter (fun a => isOddPer (nextFn G bip c i) a) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine isOddPer_of_agree hx ?_
        rintro y ⟨t, ht⟩
        have hy_per := (isPer_stepN hx.1 ht).1
        obtain ⟨z, hz⟩ := stepN_isSome_of_isPer hy_per 1
        rw [stepN_one] at hz
        have hisN' := isNext_of_nextFn_eq_some G bip hz
        have hy0 : y ≠ a₀ := fun h => ha0_not_in' (h ▸ hisN'.1)
        have hy1 : y ≠ a₁ := fun h => ha1_not_in' (h ▸ hisN'.1)
        have hz0 : z ≠ a₀ := fun h => ha0_not_in' (h ▸ hisN'.2.1)
        have hz1 : z ≠ a₁ := fun h => ha1_not_in' (h ▸ hisN'.2.1)
        have hisN_old : isNext G bip c i y z := by
          have hyin := (hmate_other i y hy0 hy1).1.mp hisN'.1
          have hzin := (hmate_other i z hz0 hz1).1.mp hisN'.2.1
          have hmz := (hmate_other i z hz0 hz1).2 hzin
          exact ⟨hyin, hzin, hisN'.2.2.1, hmz ▸ hisN'.2.2.2⟩
        rw [hz]
        exact (nextFn_eq_some_iff G bip (huniq i)).mpr hisN_old
      · intro heq
        have hmem : a₀ ∈ Finset.univ.filter (fun a => isOddPer (nextFn G bip c i) a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hper0, hodd0⟩
        rw [← heq] at hmem
        have hper0' := (Finset.mem_filter.mp hmem).2.1
        obtain ⟨z, hz⟩ := stepN_isSome_of_isPer hper0' 1
        rw [stepN_one] at hz
        exact ha0_not_in' (isNext_of_nextFn_eq_some G bip hz).1
    exact Finset.card_lt_card hsub
  -- 3. Color j: subset (because {a₀, a₁} is a 2-cycle of nextFn c' j!)
  have hcard_j : (Finset.univ.filter (fun a => isOddPer (nextFn G bip c' j) a)).card ≤
      (Finset.univ.filter (fun a => isOddPer (nextFn G bip c j) a)).card := by
    have ha0_in_j' : inL G bip c' j a₀ := ⟨ha0_t2', by rw [hdeg0' j, if_pos rfl]⟩
    have ha1_in_j' : inL G bip c' j a₁ := ⟨ha1_t2', by rw [hdeg1' j, if_neg hji, if_pos rfl]⟩
    have hmate0_j' : mate G c' j a₀ = b' := by
      refine mate_eq_of G bip ha0_in_j' hb'0_adj ?_
      simp [c', swapAt, hb'0_ne1, hca0b']
    have hmate1_j' : mate G c' j a₁ = b₁ := by
      refine mate_eq_of G bip ha1_in_j' (mate_spec G bip hisN0.2.1).1 ?_
      simp [c', swapAt, hisN0.2.2.1.symm]
      rfl
    have hstep01 : nextFn G bip c' j a₀ = some a₁ := by
      rw [nextFn_eq_some_iff G bip (huniq' j)]
      exact ⟨ha0_in_j', ha1_in_j', hisN0.2.2.1, hmate1_j'.symm ▸ hisN0.2.2.2⟩
    have hstep10 : nextFn G bip c' j a₁ = some a₀ := by
      rw [nextFn_eq_some_iff G bip (huniq' j)]
      exact ⟨ha1_in_j', ha0_in_j', hisN0.2.2.1.symm, hmate0_j'.symm ▸ hb'1_adj⟩
    have hper_a0_j : minPeriod (nextFn G bip c' j) a₀ = 2 := by
      have h2 : stepN (nextFn G bip c' j) 2 a₀ = some a₀ := by
        simp [stepN, hstep01, hstep10]
      have hle : minPeriod (nextFn G bip c' j) a₀ ≤ 2 := minPeriod_le (by omega) h2
      have hpos : 0 < minPeriod (nextFn G bip c' j) a₀ := minPeriod_pos ⟨2, by omega, h2⟩
      have hne1 : minPeriod (nextFn G bip c' j) a₀ ≠ 1 := by
        intro h1
        have hs1 := stepN_minPeriod (⟨2, by omega, h2⟩ : isPer (nextFn G bip c' j) a₀)
        rw [h1, stepN_one, hstep01] at hs1
        exact hisN0.2.2.1 (Option.some.inj hs1).symm
      omega
    have hper_a1_j : minPeriod (nextFn G bip c' j) a₁ = 2 := by
      have hp := (isPer_step ⟨2, by omega, by simp [stepN, hstep01, hstep10]⟩ hstep01).2
      rw [hp, hper_a0_j]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine isOddPer_of_agree hx ?_
    rintro y ⟨t, ht⟩
    have hy_per := isPer_stepN hx.1 ht
    have hy_odd : Odd (minPeriod (nextFn G bip c' j) y) := hy_per.2 ▸ hx.2
    have hy0 : y ≠ a₀ := fun h => by
      subst h; rw [hper_a0_j] at hy_odd; exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hy_odd
    have hy1 : y ≠ a₁ := fun h => by
      subst h; rw [hper_a1_j] at hy_odd; exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hy_odd
    obtain ⟨z, hz⟩ := stepN_isSome_of_isPer hy_per.1 1
    rw [stepN_one] at hz
    have hz_per := isPer_step hy_per.1 hz
    have hz_odd : Odd (minPeriod (nextFn G bip c' j) z) := hz_per.2 ▸ hy_odd
    have hz0 : z ≠ a₀ := fun h => by
      subst h; rw [hper_a0_j] at hz_odd; exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hz_odd
    have hz1 : z ≠ a₁ := fun h => by
      subst h; rw [hper_a1_j] at hz_odd; exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hz_odd
    have hisN' := isNext_of_nextFn_eq_some G bip hz
    have hisN_old : isNext G bip c j y z := by
      have hyin := (hmate_other j y hy0 hy1).1.mp hisN'.1
      have hzin := (hmate_other j z hz0 hz1).1.mp hisN'.2.1
      have hmz := (hmate_other j z hz0 hz1).2 hzin
      exact ⟨hyin, hzin, hisN'.2.2.1, hmz ▸ hisN'.2.2.2⟩
    rw [hz]
    exact (nextFn_eq_some_iff G bip (huniq j)).mpr hisN_old
  -- Combine all 3 colors: oddPerCount c' < oddPerCount c!
  have hodd_lt : oddPerCount G bip c' < oddPerCount G bip c := by
    rw [oddPerCount_eq, oddPerCount_eq]
    have hsum_eq : ∀ f : Fin 3 → ℕ, ∑ k : Fin 3, f k = f i + f j + f m := fun f => by
      rw [Fin.sum_univ_three]
      exact fin3_sum_perm hji hmi hjm f
    rw [hsum_eq, hsum_eq]
    omega
  have hsc := hopt.2 c' hc'
  dsimp only [score] at hsc
  rw [ht1_eq, ht2_eq] at hsc
  have hsub_le : 3 * Fintype.card V - oddPerCount G bip c' ≤ 3 * Fintype.card V - oddPerCount G bip c :=
    Nat.le_of_add_le_add_left hsc
  have hle_c := oddPerCount_le G bip c
  have hle_c' := oddPerCount_le G bip c'
  omega

-- Conflict graph on B-vertices for a single layer G_i
private def conflictB (c : V → V → Fin 3) (i : Fin 3) (b₁ b₂ : V) : Prop :=
  isB G bip b₁ ∧ isB G bip b₂ ∧ b₁ ≠ b₂ ∧
    (G.Adj (owner G c i b₁) b₂ ∨ G.Adj (owner G c i b₂) b₁)

private lemma conflictB_symm {c : V → V → Fin 3} {i : Fin 3} {b₁ b₂ : V}
    (h : conflictB G bip c i b₁ b₂) : conflictB G bip c i b₂ b₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

private def ValidPart (c : V → V → Fin 3) (i : Fin 3) (γ : V → Option (Fin 3)) : Prop :=
  ∀ b₁ b₂ col, conflictB G bip c i b₁ b₂ → γ b₁ = some col → γ b₂ ≠ some col

private lemma greedy_step {c : V → V → Fin 3} {i : Fin 3}
    {γ : V → Option (Fin 3)} (hγ : ValidPart G bip c i γ) {b : V}
    [DecidablePred (fun b' => conflictB G bip c i b b' ∧ (γ b').isSome)]
    (hcard : (Finset.univ.filter (fun b' => conflictB G bip c i b b' ∧ (γ b').isSome)).card ≤ 2) :
    ∃ col : Fin 3, ValidPart G bip c i (Function.update γ b (some col)) := by
  let S := Finset.univ.filter (fun b' => conflictB G bip c i b b' ∧ (γ b').isSome)
  let used : Finset (Fin 3) := S.image (fun b' => (γ b').getD 0)
  have hlt : used.card < (Finset.univ : Finset (Fin 3)).card := by
    calc used.card ≤ S.card := Finset.card_image_le
      _ ≤ 2 := hcard
      _ < 3 := by decide
      _ = (Finset.univ : Finset (Fin 3)).card := by decide
  obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨col, ?_⟩
  intro b₁ b₂ k hconf h1 h2
  by_cases hb1 : b₁ = b
  · subst hb1
    have hb2 : b₂ ≠ b₁ := hconf.2.2.1.symm
    simp only [Function.update_self, Option.some.injEq] at h1
    simp only [Function.update_of_ne hb2] at h2
    subst h1
    apply hcol
    refine Finset.mem_image.mpr ⟨b₂, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hconf, by simp [h2]⟩, by simp [h2]⟩
  · by_cases hb2 : b₂ = b
    · subst hb2
      simp only [Function.update_of_ne hb1] at h1
      simp only [Function.update_self, Option.some.injEq] at h2
      subst h2
      apply hcol
      refine Finset.mem_image.mpr ⟨b₁, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, conflictB_symm G bip hconf, by simp [h1]⟩, by simp [h1]⟩
    · simp only [Function.update_of_ne hb1] at h1
      simp only [Function.update_of_ne hb2] at h2
      exact hγ b₁ b₂ k hconf h1 h2

private lemma greedy_extend_finset {c : V → V → Fin 3} {i : Fin 3}
    (T : Finset V) (γ₀ : V → Option (Fin 3)) (hγ₀ : ValidPart G bip c i γ₀)
    [∀ b, DecidablePred (fun b' => conflictB G bip c i b b' ∧ ((γ₀ b').isSome ∨ b' ∈ T))]
    (hbound : ∀ b ∈ T,
      (Finset.univ.filter (fun b' => conflictB G bip c i b b' ∧ ((γ₀ b').isSome ∨ b' ∈ T))).card ≤ 2) :
    ∃ γ : V → Option (Fin 3), ValidPart G bip c i γ ∧
      (∀ b, (γ₀ b).isSome → γ b = γ₀ b) ∧
      (∀ b, (γ b).isSome ↔ (γ₀ b).isSome ∨ b ∈ T) := by
  classical
  have hgen : ∀ S : Finset V, S ⊆ T →
      ∃ γ : V → Option (Fin 3), ValidPart G bip c i γ ∧
        (∀ b, (γ₀ b).isSome → γ b = γ₀ b) ∧
        (∀ b, (γ b).isSome ↔ (γ₀ b).isSome ∨ b ∈ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨γ₀, hγ₀, fun _ _ => rfl, by simp⟩
    | @insert x S hx ih =>
      intro hsub
      obtain ⟨γ, hγ, hpres, hdom⟩ := ih ((Finset.subset_insert x S).trans hsub)
      by_cases hx0 : (γ₀ x).isSome
      · refine ⟨γ, hγ, hpres, fun b => ?_⟩
        rw [hdom b, Finset.mem_insert]
        by_cases hbx : b = x
        · subst hbx; simp [hx0]
        · simp [hbx]
      · have hcard : (Finset.univ.filter (fun b' => conflictB G bip c i x b' ∧ (γ b').isSome)).card ≤ 2 := by
          refine (Finset.card_le_card ?_).trans (hbound x (hsub (Finset.mem_insert_self x S)))
          intro b' hb'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
          refine ⟨hb'.1, ?_⟩
          rcases (hdom b').mp hb'.2 with h | h
          · exact Or.inl h
          · exact Or.inr (hsub (Finset.mem_insert_of_mem h))
        obtain ⟨col, hγ'⟩ := greedy_step G bip hγ hcard
        refine ⟨Function.update γ x (some col), hγ', ?_, ?_⟩
        · intro b hb
          have hbx : b ≠ x := fun h => hx0 (h ▸ hb)
          rw [Function.update_of_ne hbx, hpres b hb]
        · intro b
          by_cases hbx : b = x
          · subst hbx; simp
          · rw [Function.update_of_ne hbx, hdom b, Finset.mem_insert]
            simp [hbx]
  exact hgen T (Finset.Subset.refl T)

-- Helper: any conflict of b has either Type-A (b' ∈ N(owner b) \ {b}) or Type-B (owner b' ∈ N(b) \ {owner b})
private lemma conflictB_cases (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hc : IsBSing G bip c) {i : Fin 3} {b b' : V} (hconf : conflictB G bip c i b b') :
    b' ∈ (G.neighborFinset (owner G c i b)).erase b ∨
    (G.Adj (owner G c i b') b ∧ owner G c i b' ≠ owner G c i b) := by
  rcases hconf.2.2.2 with h | h
  · left
    exact Finset.mem_erase.mpr ⟨hconf.2.2.1.symm, (G.mem_neighborFinset _ _).mpr h⟩
  · by_cases heq : owner G c i b' = owner G c i b
    · left
      rw [← heq]
      have hadj' := (owner_spec G bip hreg hc hconf.2.1 i).1
      exact Finset.mem_erase.mpr ⟨hconf.2.2.1.symm, (G.mem_neighborFinset _ _).mpr hadj'⟩
    · right
      exact ⟨h, heq⟩

private lemma card_erase_neighbor_le_two (hreg : G.IsRegularOfDegree 3) {a b : V}
    (hadj : G.Adj a b) : ((G.neighborFinset a).erase b).card ≤ 2 := by
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hadj),
    G.card_neighborFinset_eq_degree, hreg a]

-- Main 3-coloring of one layer G_i for optimal c
private lemma layer_colorable (hreg : G.IsRegularOfDegree 3) {c : V → V → Fin 3}
    (hopt : IsOptimal G bip c) (i : Fin 3) :
    ∃ γ : V → Fin 3, ∀ b₁ b₂, conflictB G bip c i b₁ b₂ → γ b₁ ≠ γ b₂ := by
  classical
  have htop := isTop2_of_isOptimal G bip hopt
  have huniq : ∀ x y₁ y₂, isNext G bip c i x y₁ → isNext G bip c i x y₂ → y₁ = y₂ :=
    fun _ _ _ => next_unique G bip hreg htop
  let f := nextFn G bip c i
  let orbits : Finset (Finset V) := (Finset.univ.filter (fun a => isPer f a)).image (orbit f)
  have horb_mem : ∀ O ∈ orbits, ∀ a ∈ O, isPer f a ∧ orbit f a = O := by
    intro O hO a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    have hxper : isPer f x := (Finset.mem_filter.mp hx).2
    obtain ⟨t, ht⟩ := (mem_orbit_iff f x a).mp ha
    exact ⟨(isPer_stepN hxper ht).1, orbit_eq_of_mem hxper ha⟩
  let nextVal : V → V := fun a => (f a).getD (Classical.arbitrary V)
  have hnextVal_spec : ∀ a, isPer f a → f a = some (nextVal a) := by
    intro a ha
    obtain ⟨y, hy⟩ := stepN_isSome_of_isPer ha 1
    rw [stepN_one] at hy
    simp [nextVal, hy]
  -- Case 2 orbits and canonical pair (canonA0, canonA1)
  let isCase2 : Finset V → Prop := fun O => ∃ a ∈ O, thirdNbr G bip c i a ≠ thirdNbr G bip c i (nextVal a)
  let canonA0 : Finset V → V := fun O => if h : isCase2 O then Classical.choose h else Classical.arbitrary V
  let canonA1 : Finset V → V := fun O => nextVal (canonA0 O)
  let canonB0 : Finset V → V := fun O => thirdNbr G bip c i (canonA0 O)
  let canonB1 : Finset V → V := fun O => thirdNbr G bip c i (canonA1 O)
  let canonV0 : Finset V → V := fun O => owner G c i (canonB0 O)
  let canonV1 : Finset V → V := fun O => owner G c i (canonB1 O)
  let isSub2B : Finset V → Prop := fun O => O ∈ orbits ∧ isCase2 O ∧ canonV0 O ≠ canonV1 O
  have hcanon_spec : ∀ O, O ∈ orbits → isCase2 O →
      canonA0 O ∈ O ∧ canonA1 O ∈ O ∧
      f (canonA0 O) = some (canonA1 O) ∧
      canonB0 O ≠ canonB1 O := by
    intro O hO hc2
    have h0 : canonA0 O ∈ O ∧ thirdNbr G bip c i (canonA0 O) ≠
        thirdNbr G bip c i (nextVal (canonA0 O)) := by
      dsimp [canonA0]; rw [dif_pos hc2]; exact Classical.choose_spec hc2
    have hper0 := (horb_mem O hO _ h0.1).1
    have hstep : f (canonA0 O) = some (canonA1 O) := hnextVal_spec (canonA0 O) hper0
    have h1 : canonA1 O ∈ O := by
      have hmem : canonA1 O ∈ orbit f (canonA0 O) := (mem_orbit_iff f _ _).mpr ⟨1, hstep⟩
      rwa [(horb_mem O hO _ h0.1).2] at hmem
    exact ⟨h0.1, h1, hstep, h0.2⟩
  -- Auxiliary graph Γ on Type-1 vertices
  let auxGraph : SimpleGraph V :=
    { Adj := fun u v => ∃ O, isSub2B O ∧
        ((canonV0 O = u ∧ canonV1 O = v) ∨ (canonV0 O = v ∧ canonV1 O = u))
      symm := ⟨fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, h.symm⟩⟩
      loopless := ⟨fun _ ⟨O, hO, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hO.2.2 (h1.trans h2.symm)⟩ }
  -- Uniqueness of touched B-neighbor b*(v) at any Type-1 vertex v
  have hunique_touch : ∀ O₁ O₂, isSub2B O₁ → isSub2B O₂ →
      ∀ x₁ x₂, (x₁ = canonA0 O₁ ∨ x₁ = canonA1 O₁) → (x₂ = canonA0 O₂ ∨ x₂ = canonA1 O₂) →
      owner G c i (thirdNbr G bip c i x₁) = owner G c i (thirdNbr G bip c i x₂) →
      thirdNbr G bip c i x₁ = thirdNbr G bip c i x₂ := by
    intro O₁ O₂ h1 h2 x₁ x₂ hx1 hx2 hv
    by_cases hO : O₁ = O₂
    · subst hO
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
      · rfl
      · exact (h1.2.2 hv).elim
      · exact (h1.2.2 hv.symm).elim
      · rfl
    · obtain ⟨ha01, ha11, _, _⟩ := hcanon_spec O₁ h1.1 h1.2.1
      obtain ⟨ha02, ha12, _, _⟩ := hcanon_spec O₂ h2.1 h2.2.1
      have hx1O : x₁ ∈ O₁ := by rcases hx1 with rfl | rfl <;> assumption
      have hx2O : x₂ ∈ O₂ := by rcases hx2 with rfl | rfl <;> assumption
      obtain ⟨hpx1, hox1⟩ := horb_mem O₁ h1.1 x₁ hx1O
      obtain ⟨hpx2, hox2⟩ := horb_mem O₂ h2.1 x₂ hx2O
      have hdisj : Disjoint (orbit f x₁) (orbit f x₂) :=
        orbit_disjoint_of_ne hpx1 hpx2 (by rw [hox1, hox2]; exact hO)
      exact le20 G bip hreg htop hpx1 hpx2 hdisj (hnextVal_spec x₁ hpx1) (hnextVal_spec x₂ hpx2) hv
  -- Degree of every vertex in auxGraph is ≤ 2
  have haux_deg : ∀ v, auxGraph.degree v ≤ 2 := by
    intro v
    rw [← auxGraph.card_neighborFinset_eq_degree]
    by_cases hemp : auxGraph.neighborFinset v = ∅
    · rw [hemp]; simp
    · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨O₀, hO₀, hvw₀⟩ := (auxGraph.mem_neighborFinset v w₀).mp hw₀
      have hpick : ∀ w ∈ auxGraph.neighborFinset v,
          ∃ O x, isSub2B O ∧ (x = canonA0 O ∨ x = canonA1 O) ∧
            owner G c i (thirdNbr G bip c i x) = v ∧
            ((canonV0 O = v ∧ canonV1 O = w) ∨ (canonV0 O = w ∧ canonV1 O = v)) := by
        intro w hw
        obtain ⟨O, hO, hvw⟩ := (auxGraph.mem_neighborFinset v w).mp hw
        rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨O, canonA0 O, hO, Or.inl rfl, h1, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨O, canonA1 O, hO, Or.inr rfl, h2, Or.inr ⟨h1, h2⟩⟩
      obtain ⟨Ostar, xstar, hOstar, hxstar, hvstar, _⟩ := hpick w₀ hw₀
      set bstar := thirdNbr G bip c i xstar
      have hbstar_adj_v : G.Adj v bstar := by
        have hxO : xstar ∈ Ostar := by
          obtain ⟨h0, h1, _, _⟩ := hcanon_spec Ostar hOstar.1 hOstar.2.1
          rcases hxstar with rfl | rfl <;> assumption
        have hpx := (horb_mem Ostar hOstar.1 xstar hxO).1
        have hspec := thirdNbr_spec G bip hreg htop.1 (hnextVal_spec xstar hpx)
        have hisN := isNext_of_nextFn_eq_some G bip (hnextVal_spec xstar hpx)
        have hbB : isB G bip bstar := isB_of_adj_isA G bip hisN.1.1.1 hspec.1
        rw [← hvstar]
        exact (owner_spec G bip hreg htop.1 hbB i).1
      let φ : ∀ w, w ∈ auxGraph.neighborFinset v → V :=
        fun w hw => Classical.choose (Classical.choose_spec (hpick w hw))
      have hφ_spec : ∀ w (hw : w ∈ auxGraph.neighborFinset v),
          φ w hw ∈ (G.neighborFinset bstar).erase v := by
        intro w hw
        set Ow := Classical.choose (hpick w hw)
        have hOw := Classical.choose_spec (Classical.choose_spec (hpick w hw))
        have hb_eq : thirdNbr G bip c i (φ w hw) = bstar :=
          hunique_touch Ow Ostar hOw.1 hOstar (φ w hw) xstar hOw.2.1 hxstar (hOw.2.2.1.trans hvstar.symm)
        have hxO : φ w hw ∈ Ow := by
          obtain ⟨h0, h1, _, _⟩ := hcanon_spec Ow hOw.1.1 hOw.1.2.1
          have hOw_x : φ w hw = canonA0 Ow ∨ φ w hw = canonA1 Ow := hOw.2.1
          rcases hOw_x with h | h <;> rw [h] <;> assumption
        have hpx := (horb_mem Ow hOw.1.1 (φ w hw) hxO).1
        have hn := hnextVal_spec (φ w hw) hpx
        have hisN := isNext_of_nextFn_eq_some G bip hn
        have hadj := (thirdNbr_spec G bip hreg htop.1 hn).1
        have hvt1 := (le2 G bip hreg htop hn).1
        rw [hb_eq] at hadj
        rw [hOw.2.2.1] at hvt1
        have hne : φ w hw ≠ v := fun h => not_type1_and_type2 G bip hreg (h ▸ hvt1) hisN.1.1
        exact Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset bstar _).mpr hadj.symm⟩
      have hφ_inj : ∀ w₁ (hw₁ : w₁ ∈ auxGraph.neighborFinset v)
          w₂ (hw₂ : w₂ ∈ auxGraph.neighborFinset v), φ w₁ hw₁ = φ w₂ hw₂ → w₁ = w₂ := by
        intro w₁ hw₁ w₂ hw₂ heq
        set O₁ := Classical.choose (hpick w₁ hw₁)
        set O₂ := Classical.choose (hpick w₂ hw₂)
        have h1 := Classical.choose_spec (Classical.choose_spec (hpick w₁ hw₁))
        have h2 := Classical.choose_spec (Classical.choose_spec (hpick w₂ hw₂))
        have hx1O : φ w₁ hw₁ ∈ O₁ := by
          obtain ⟨h0, h0', _, _⟩ := hcanon_spec O₁ h1.1.1 h1.1.2.1
          have h1_x : φ w₁ hw₁ = canonA0 O₁ ∨ φ w₁ hw₁ = canonA1 O₁ := h1.2.1
          rcases h1_x with h | h <;> rw [h] <;> assumption
        have hx2O : φ w₂ hw₂ ∈ O₂ := by
          obtain ⟨h0, h0', _, _⟩ := hcanon_spec O₂ h2.1.1 h2.1.2.1
          have h2_x : φ w₂ hw₂ = canonA0 O₂ ∨ φ w₂ hw₂ = canonA1 O₂ := h2.2.1
          rcases h2_x with h | h <;> rw [h] <;> assumption
        have hOeq : O₁ = O₂ := by
          have ho1 := (horb_mem O₁ h1.1.1 _ hx1O).2
          have ho2 := (horb_mem O₂ h2.1.1 _ hx2O).2
          rw [← ho1, ← ho2, heq]
        have h1' : (canonV0 O₁ = v ∧ canonV1 O₁ = w₁) ∨ (canonV0 O₁ = w₁ ∧ canonV1 O₁ = v) := h1.2.2.2
        have h2' : (canonV0 O₂ = v ∧ canonV1 O₂ = w₂) ∨ (canonV0 O₂ = w₂ ∧ canonV1 O₂ = v) := h2.2.2.2
        rw [hOeq] at h1'
        rcases h1' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2' with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · exact hb.symm.trans hd
        · exact (h2.1.2.2 (ha.trans hd.symm)).elim
        · exact (h2.1.2.2 (hc.trans hb.symm)).elim
        · exact ha.symm.trans hc
      have hcard_le : (auxGraph.neighborFinset v).card ≤ ((G.neighborFinset bstar).erase v).card :=
        Finset.card_le_card_of_injOn (fun w => if hw : w ∈ auxGraph.neighborFinset v then φ w hw else v)
          (fun w hw => by
            simp only [Finset.mem_coe] at hw ⊢
            simp only [hw, dif_pos]
            exact hφ_spec w hw)
          (fun w₁ hw₁ w₂ hw₂ heq => by
            simp only [Finset.mem_coe] at hw₁ hw₂
            simp only [hw₁, hw₂, dif_pos] at heq
            exact hφ_inj w₁ hw₁ w₂ hw₂ heq)
      exact hcard_le.trans (card_erase_neighbor_le_two G hreg hbstar_adj_v.symm)
  obtain ⟨colΓ, hcolΓ⟩ := colorable_three_of_deg_le_two auxGraph haux_deg
  -- STAGE 1: Color all triplex edges B_triplex
  -- For each Type-1 vertex v with degIn c i v = 3, assign a bijection G.neighborFinset v ≃ Fin 3
  -- sending its unique touched b*(v) (if any) to colΓ v!
  let touched : V → Prop := fun v =>
    ∃ O x, isSub2B O ∧ (x = canonA0 O ∨ x = canonA1 O) ∧ owner G c i (thirdNbr G bip c i x) = v
  let touchB : V → V := fun v =>
    if h : touched v then
      thirdNbr G bip c i (Classical.choose (Classical.choose_spec h))
    else Classical.arbitrary V
  have htouchB_eq : ∀ O x, isSub2B O → (x = canonA0 O ∨ x = canonA1 O) →
      touchB (owner G c i (thirdNbr G bip c i x)) = thirdNbr G bip c i x := by
    intro O x hO hx
    set v := owner G c i (thirdNbr G bip c i x)
    have ht : touched v := ⟨O, x, hO, hx, rfl⟩
    dsimp [touchB]
    rw [dif_pos ht]
    set O' := Classical.choose ht
    set x' := Classical.choose (Classical.choose_spec ht)
    have h' := Classical.choose_spec (Classical.choose_spec ht)
    exact hunique_touch O' O h'.1 hO x' x h'.2.1 hx h'.2.2
  -- Build a bijection on G.neighborFinset v that sends touchB v to colΓ v (when touched v)
  have hex_triplex_col : ∀ v : V, isType1 G bip c v → degIn G c i v = 3 →
      ∃ g : V → Fin 3,
        (∀ b₁ b₂, G.Adj v b₁ → G.Adj v b₂ → b₁ ≠ b₂ → g b₁ ≠ g b₂) ∧
        (touched v → g (touchB v) = colΓ v) := by
    intro v _ _
    have hcard3 : (G.neighborFinset v).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hreg v]
    let e : G.neighborFinset v ≃ Fin 3 := Finset.equivFinOfCardEq hcard3
    by_cases ht : touched v
    · have htb_adj : G.Adj v (touchB v) := by
        set O' := Classical.choose ht
        set x' := Classical.choose (Classical.choose_spec ht)
        have h' := Classical.choose_spec (Classical.choose_spec ht)
        have htb : touchB v = thirdNbr G bip c i x' := by dsimp [touchB]; rw [dif_pos ht]
        have hxO : x' ∈ O' := by
          obtain ⟨h0, h1, _, _⟩ := hcanon_spec O' h'.1.1 h'.1.2.1
          have h'_x : x' = canonA0 O' ∨ x' = canonA1 O' := h'.2.1
          rcases h'_x with h | h <;> rw [h] <;> assumption
        have hpx := (horb_mem O' h'.1.1 x' hxO).1
        have hn := hnextVal_spec x' hpx
        have hisN := isNext_of_nextFn_eq_some G bip hn
        have hadj := (thirdNbr_spec G bip hreg htop.1 hn).1
        have hbB := isB_of_adj_isA G bip hisN.1.1.1 hadj
        rw [htb, ← h'.2.2]
        exact (owner_spec G bip hreg htop.1 hbB i).1
      let target := e ⟨touchB v, (G.mem_neighborFinset v _).mpr htb_adj⟩
      let σ : Equiv.Perm (Fin 3) := Equiv.swap target (colΓ v)
      refine ⟨fun b => if h : G.Adj v b then σ (e ⟨b, (G.mem_neighborFinset v b).mpr h⟩) else 0, ?_, ?_⟩
      · intro b₁ b₂ h1 h2 hne heq
        simp only [h1, h2, dif_pos] at heq
        exact hne (congrArg Subtype.val (e.injective (σ.injective heq)))
      · intro _
        simp [htb_adj, σ, target]
    · refine ⟨fun b => if h : G.Adj v b then e ⟨b, (G.mem_neighborFinset v b).mpr h⟩ else 0, ?_, ?_⟩
      · intro b₁ b₂ h1 h2 hne heq
        simp only [h1, h2, dif_pos] at heq
        exact hne (congrArg Subtype.val (e.injective heq))
      · intro h; exact (ht h).elim
  let triplexCol : V → V → Fin 3 := fun v b =>
    if h : isType1 G bip c v ∧ degIn G c i v = 3 then
      Classical.choose (hex_triplex_col v h.1 h.2) b
    else 0
  let γ₁ : V → Option (Fin 3) := fun b =>
    if isB G bip b ∧ isType1 G bip c (owner G c i b) then
      some (triplexCol (owner G c i b) b)
    else none
  have hγ₁_valid : ValidPart G bip c i γ₁ := by
    intro b₁ b₂ col hconf h1 h2
    dsimp [γ₁] at h1 h2
    by_cases ht1 : isB G bip b₁ ∧ isType1 G bip c (owner G c i b₁)
    swap
    · rw [if_neg ht1] at h1; cases h1
    by_cases ht2 : isB G bip b₂ ∧ isType1 G bip c (owner G c i b₂)
    swap
    · rw [if_neg ht2] at h2; cases h2
    rw [if_pos ht1] at h1
    rw [if_pos ht2] at h2
    have hv1_deg := degIn_eq_three_of_type1 G bip hreg ht1.2
      (owner_spec G bip hreg htop.1 ht1.1 i).1 (owner_spec G bip hreg htop.1 ht1.1 i).2
    have hv2_deg := degIn_eq_three_of_type1 G bip hreg ht2.2
      (owner_spec G bip hreg htop.1 ht2.1 i).1 (owner_spec G bip hreg htop.1 ht2.1 i).2
    have hv_eq : owner G c i b₁ = owner G c i b₂ := by
      rcases hconf.2.2.2 with hadj | hadj
      · have hcol := color_eq_of_degIn_three G hreg hv1_deg hadj
        exact (owner_eq_of G bip hreg htop.1 ht2.1 hadj hcol).symm
      · have hcol := color_eq_of_degIn_three G hreg hv2_deg hadj
        exact owner_eq_of G bip hreg htop.1 ht1.1 hadj hcol
    have heq_col : triplexCol (owner G c i b₁) b₁ = triplexCol (owner G c i b₁) b₂ := by
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      rw [← hv_eq] at h2'
      exact h1'.trans h2'.symm
    have hspec := (Classical.choose_spec (hex_triplex_col (owner G c i b₁) ht1.2 hv1_deg)).1
    have hp1 : isType1 G bip c (owner G c i b₁) ∧ degIn G c i (owner G c i b₁) = 3 := ⟨ht1.2, hv1_deg⟩
    simp only [triplexCol, dif_pos hp1] at heq_col
    exact hspec b₁ b₂ (owner_spec G bip hreg htop.1 ht1.1 i).1
      (hv_eq ▸ (owner_spec G bip hreg htop.1 ht2.1 i).1) hconf.2.2.1 heq_col
  have hγ₁_dom : ∀ b, (γ₁ b).isSome ↔ isB G bip b ∧ isType1 G bip c (owner G c i b) := by
    intro b; dsimp [γ₁]; split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun hs => by simp at hs, fun hh => (h hh).elim⟩
  have hγ₁_case2 : ∀ O, O ∈ orbits → isCase2 O →
      γ₁ (canonB0 O) ≠ γ₁ (canonB1 O) ∧ (γ₁ (canonB0 O)).isSome ∧ (γ₁ (canonB1 O)).isSome := by
    intro O hO hc2
    obtain ⟨ha0, ha1, hn0, hbne⟩ := hcanon_spec O hO hc2
    have hper0 := (horb_mem O hO _ ha0).1
    have hper1 := (horb_mem O hO _ ha1).1
    have hn1 := hnextVal_spec (canonA1 O) hper1
    obtain ⟨hv0_t1, hv0_d3⟩ := le2 G bip hreg htop hn0
    obtain ⟨hv1_t1, hv1_d3⟩ := le2 G bip hreg htop hn1
    have hb0B : isB G bip (canonB0 O) :=
      isB_of_adj_isA G bip (isNext_of_nextFn_eq_some G bip hn0).1.1.1
        (thirdNbr_spec G bip hreg htop.1 hn0).1
    have hb1B : isB G bip (canonB1 O) :=
      isB_of_adj_isA G bip (isNext_of_nextFn_eq_some G bip hn1).1.1.1
        (thirdNbr_spec G bip hreg htop.1 hn1).1
    have hs0 : (γ₁ (canonB0 O)).isSome := (hγ₁_dom _).mpr ⟨hb0B, hv0_t1⟩
    have hs1 : (γ₁ (canonB1 O)).isSome := (hγ₁_dom _).mpr ⟨hb1B, hv1_t1⟩
    refine ⟨?_, hs0, hs1⟩
    dsimp [γ₁]
    rw [if_pos ⟨hb0B, hv0_t1⟩, if_pos ⟨hb1B, hv1_t1⟩]
    intro heq
    have hcol_eq := Option.some.inj heq
    have hp0 : isType1 G bip c (canonV0 O) ∧ degIn G c i (canonV0 O) = 3 := ⟨hv0_t1, hv0_d3⟩
    by_cases hveq : canonV0 O = canonV1 O
    · have hspec := (Classical.choose_spec (hex_triplex_col (canonV0 O) hv0_t1 hv0_d3)).1
      change triplexCol (canonV0 O) (canonB0 O) = triplexCol (canonV1 O) (canonB1 O) at hcol_eq
      rw [← hveq] at hcol_eq
      simp only [triplexCol, dif_pos hp0] at hcol_eq
      exact hspec (canonB0 O) (canonB1 O) (owner_spec G bip hreg htop.1 hb0B i).1
        (hveq ▸ (owner_spec G bip hreg htop.1 hb1B i).1) hbne hcol_eq
    · have hsub : isSub2B O := ⟨hO, hc2, hveq⟩
      have ht0 : touched (canonV0 O) := ⟨O, canonA0 O, hsub, Or.inl rfl, rfl⟩
      have ht1 : touched (canonV1 O) := ⟨O, canonA1 O, hsub, Or.inr rfl, rfl⟩
      have htb0 : touchB (canonV0 O) = canonB0 O := htouchB_eq O (canonA0 O) hsub (Or.inl rfl)
      have htb1 : touchB (canonV1 O) = canonB1 O := htouchB_eq O (canonA1 O) hsub (Or.inr rfl)
      have hp1 : isType1 G bip c (canonV1 O) ∧ degIn G c i (canonV1 O) = 3 := ⟨hv1_t1, hv1_d3⟩
      have hc0 : triplexCol (canonV0 O) (canonB0 O) = colΓ (canonV0 O) := by
        simp only [triplexCol, dif_pos hp0]; rw [← htb0]
        exact (Classical.choose_spec (hex_triplex_col (canonV0 O) hv0_t1 hv0_d3)).2 ht0
      have hc1 : triplexCol (canonV1 O) (canonB1 O) = colΓ (canonV1 O) := by
        simp only [triplexCol, dif_pos hp1]; rw [← htb1]
        exact (Classical.choose_spec (hex_triplex_col (canonV1 O) hv1_t1 hv1_d3)).2 ht1
      change triplexCol (canonV0 O) (canonB0 O) = triplexCol (canonV1 O) (canonB1 O) at hcol_eq
      rw [hc0, hc1] at hcol_eq
      exact hcolΓ (canonV0 O) (canonV1 O) ⟨O, hsub, Or.inl ⟨rfl, rfl⟩⟩ hcol_eq
  -- STAGE 2: Paired edges B_paired
  let B_paired : Finset V := Finset.univ.filter (fun b => isB G bip b ∧ degIn G c i (owner G c i b) = 2)
  obtain ⟨γ₂, hγ₂_valid, hγ₂_pres, hγ₂_dom⟩ := greedy_extend_finset G bip B_paired γ₁ hγ₁_valid (by
    intro b hb
    obtain ⟨hbB, hdeg2⟩ := (Finset.mem_filter.mp hb).2
    have hsub : Finset.univ.filter (fun b' => conflictB G bip c i b b' ∧ ((γ₁ b').isSome ∨ b' ∈ B_paired))
        ⊆ (G.neighborFinset (owner G c i b)).erase b := by
      intro b' hb'
      obtain ⟨hconf, hmem⟩ := (Finset.mem_filter.mp hb').2
      rcases conflictB_cases G bip hreg htop.1 hconf with hA | ⟨hadj', hne'⟩
      · exact hA
      · exfalso
        have hle1 := paired_no_other_paired G bip hreg htop
          (owner_isA G bip hreg htop.1 hbB i) (owner_spec G bip hreg htop.1 hbB i).1
          (owner_spec G bip hreg htop.1 hbB i).2 hdeg2 hadj' hne'
        rcases hmem with h1 | h2
        · have ht1 := ((hγ₁_dom b').mp h1).2
          have hd3 := degIn_eq_three_of_type1 G bip hreg ht1
            (owner_spec G bip hreg htop.1 hconf.2.1 i).1 (owner_spec G bip hreg htop.1 hconf.2.1 i).2
          omega
        · have hd2 := (Finset.mem_filter.mp h2).2.2
          omega
    exact (Finset.card_le_card hsub).trans
      (card_erase_neighbor_le_two G hreg (owner_spec G bip hreg htop.1 hbB i).1))
  -- STAGE 3: Dispersed edges B_dispersed
  let B_dispersed : Finset V := Finset.univ.filter (fun b => isB G bip b ∧ isType3 G bip c (owner G c i b))
  obtain ⟨γ₃, hγ₃_valid, hγ₃_pres, hγ₃_dom⟩ := greedy_extend_finset G bip B_dispersed γ₂ hγ₂_valid (by
    intro b hb
    obtain ⟨hbB, ht3⟩ := (Finset.mem_filter.mp hb).2
    have hsub : Finset.univ.filter (fun b' => conflictB G bip c i b b' ∧ ((γ₂ b').isSome ∨ b' ∈ B_dispersed))
        ⊆ (G.neighborFinset (owner G c i b)).erase b := by
      intro b' hb'
      obtain ⟨hconf, hmem⟩ := (Finset.mem_filter.mp hb').2
      rcases conflictB_cases G bip hreg htop.1 hconf with hA | ⟨hadj', hne'⟩
      · exact hA
      · exfalso
        have hpos' := degIn_pos_of_adj G (owner_spec G bip hreg htop.1 hconf.2.1 i).1
          (owner_spec G bip hreg htop.1 hconf.2.1 i).2
        have hinL' := le00 G bip hreg htop (owner_isA G bip hreg htop.1 hbB i)
          (owner_spec G bip hreg htop.1 hbB i).1 (owner_spec G bip hreg htop.1 hbB i).2
          (ht3.2 i) hadj' hne' hpos'
        rcases hmem with h2 | h3
        · rcases (hγ₂_dom b').mp h2 with h1 | hp
          · exact not_type1_and_type2 G bip hreg ((hγ₁_dom b').mp h1).2 hinL'.1
          · have hd2 := (Finset.mem_filter.mp hp).2.2; have := hinL'.2; omega
        · have ht3' := (Finset.mem_filter.mp h3).2.2
          obtain ⟨_, k, hk⟩ := hinL'.1
          have := ht3'.2 k; omega
    exact (Finset.card_le_card hsub).trans
      (card_erase_neighbor_le_two G hreg (owner_spec G bip hreg htop.1 hbB i).1))
  have hγ₃_dom_iff : ∀ b, (γ₃ b).isSome ↔ isB G bip b ∧ ¬ inL G bip c i (owner G c i b) := by
    intro b
    rw [hγ₃_dom b, hγ₂_dom b, hγ₁_dom b]
    constructor
    · rintro ((⟨hbB, ht1⟩ | hp) | hd)
      · exact ⟨hbB, fun h => not_type1_and_type2 G bip hreg ht1 h.1⟩
      · obtain ⟨hbB, hd2⟩ := (Finset.mem_filter.mp hp).2
        exact ⟨hbB, fun h => by have := h.2; omega⟩
      · obtain ⟨hbB, ht3⟩ := (Finset.mem_filter.mp hd).2
        exact ⟨hbB, fun h => by obtain ⟨_, k, hk⟩ := h.1; have := ht3.2 k; omega⟩
    · rintro ⟨hbB, hnin⟩
      rcases type_trichotomy G bip hreg c (owner_isA G bip hreg htop.1 hbB i) with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hbB, h1⟩)
      · have hpos := degIn_pos_of_adj G (owner_spec G bip hreg htop.1 hbB i).1
          (owner_spec G bip hreg htop.1 hbB i).2
        have hne1 : degIn G c i (owner G c i b) ≠ 1 := fun h => hnin ⟨h2, h⟩
        have hne3 : degIn G c i (owner G c i b) ≠ 3 :=
          fun h => not_type1_and_type2 G bip hreg ⟨h2.1, i, h⟩ h2
        have hsum := degIn_sum G hreg c (owner G c i b)
        have hd2 : degIn G c i (owner G c i b) = 2 := by fin_cases i <;> simp_all <;> omega
        exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB, hd2⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB, h3⟩)
  have hγ₃_pres₁ : ∀ b, (γ₁ b).isSome → γ₃ b = γ₁ b := fun b hb =>
    (hγ₃_pres b ((hγ₂_dom b).mpr (Or.inl hb))).trans (hγ₂_pres b hb)
  -- Helper: conflicts of a periodic lonely vertex b = mate a inside (dom γ₃ ∪ B_perLonely)
  have hper_conflicts : ∀ a, isPer f a → ∀ b',
      conflictB G bip c i (mate G c i a) b' →
      ((γ₃ b').isSome ∨ (isB G bip b' ∧ inL G bip c i (owner G c i b') ∧ isPer f (owner G c i b'))) →
      b' = thirdNbr G bip c i a ∨
      b' = mate G c i (nextVal a) ∨
      (∃ a_prev ∈ orbit f a, f a_prev = some a ∧ b' = mate G c i a_prev) := by
    intro a hpa b' hconf hmem
    have hn := hnextVal_spec a hpa
    have hisN := isNext_of_nextFn_eq_some G bip hn
    have hown_a : owner G c i (mate G c i a) = a := owner_mate G bip hreg htop.1 hisN.1
    rcases conflictB_cases G bip hreg htop.1 hconf with hA | ⟨hadj', hne'⟩
    · rw [hown_a, (thirdNbr_spec G bip hreg htop.1 hn).2.2.2] at hA
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA.2 with h | h | h
      · exact (hA.1 h).elim
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rw [hown_a] at hne'
      have hpos' := degIn_pos_of_adj G (owner_spec G bip hreg htop.1 hconf.2.1 i).1
        (owner_spec G bip hreg htop.1 hconf.2.1 i).2
      have hinL' := le00 G bip hreg htop hisN.1.1.1 (mate_spec G bip hisN.1).1
        (mate_spec G bip hisN.1).2 hisN.1.2 hadj' hne' hpos'
      rcases hmem with h3 | ⟨_, _, hper'⟩
      · exact (((hγ₃_dom_iff b').mp h3).2 hinL').elim
      · have hmb' : b' = mate G c i (owner G c i b') :=
          (mate_eq_of G bip hinL' (owner_spec G bip hreg htop.1 hconf.2.1 i).1
            (owner_spec G bip hreg htop.1 hconf.2.1 i).2).symm
        have hstep : f (owner G c i b') = some a := by
          rw [nextFn_eq_some_iff G bip huniq]
          exact ⟨hinL', hisN.1, hne', hadj'⟩
        have horb_eq : orbit f (owner G c i b') = orbit f a :=
          (orbit_eq_of_mem hper' ((mem_orbit_iff f _ _).mpr ⟨1, hstep⟩)).symm
        have hmem_orb : owner G c i b' ∈ orbit f a := horb_eq ▸ orbit_self f _
        exact Or.inr (Or.inr ⟨owner G c i b', hmem_orb, hstep, hmb'⟩)
  -- STAGE 4: Color periodic lonely vertices orbit by orbit
  have hstage4 : ∀ S : Finset (Finset V), S ⊆ orbits →
      ∃ γ : V → Option (Fin 3), ValidPart G bip c i γ ∧
        (∀ b, (γ₃ b).isSome → γ b = γ₃ b) ∧
        (∀ b, (γ b).isSome ↔ (γ₃ b).isSome ∨
          (isB G bip b ∧ inL G bip c i (owner G c i b) ∧ isPer f (owner G c i b) ∧
            orbit f (owner G c i b) ∈ S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨γ₃, hγ₃_valid, fun _ _ => rfl, by simp⟩
    | @insert O S hOS ih =>
      intro hsub
      obtain ⟨γ, hγ_valid, hγ_pres, hγ_dom⟩ := ih ((Finset.subset_insert O S).trans hsub)
      have hO : O ∈ orbits := hsub (Finset.mem_insert_self O S)
      -- Helper: any b in (dom γ) conflicting with mate a (for a ∈ O) must be thirdNbr a!
      have hconf_γ_only_third : ∀ a ∈ O, ∀ b', conflictB G bip c i (mate G c i a) b' →
          (γ b').isSome → b' = thirdNbr G bip c i a := by
        intro a ha b' hconf hdom
        have hpa := (horb_mem O hO a ha).1
        have hoa := (horb_mem O hO a ha).2
        have hmem : (γ₃ b').isSome ∨
            (isB G bip b' ∧ inL G bip c i (owner G c i b') ∧ isPer f (owner G c i b')) := by
          rcases (hγ_dom b').mp hdom with h | ⟨h1, h2, h3, _⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h3⟩
        rcases hper_conflicts a hpa b' hconf hmem with h1 | h2 | ⟨ap, hap, _, h3⟩
        · exact h1
        · exfalso
          have hn := hnextVal_spec a hpa
          have hisN := isNext_of_nextFn_eq_some G bip hn
          have hown : owner G c i b' = nextVal a := by rw [h2]; exact owner_mate G bip hreg htop.1 hisN.2.1
          rcases (hγ_dom b').mp hdom with h3 | ⟨_, _, _, hSmem⟩
          · exact ((hγ₃_dom_iff b').mp h3).2 (hown ▸ hisN.2.1)
          · rw [hown] at hSmem
            have hnv : orbit f (nextVal a) = O := by
              rw [← hoa]; exact orbit_eq_of_mem hpa ((mem_orbit_iff f _ _).mpr ⟨1, hn⟩)
            exact hOS (hnv ▸ hSmem)
        · exfalso
          have hpap := (horb_mem O hO ap (hoa ▸ hap)).1
          have hisN := isNext_of_nextFn_eq_some G bip (hnextVal_spec ap hpap)
          have hown : owner G c i b' = ap := by rw [h3]; exact owner_mate G bip hreg htop.1 hisN.1
          rcases (hγ_dom b').mp hdom with h4 | ⟨_, _, _, hSmem⟩
          · exact ((hγ₃_dom_iff b').mp h4).2 (hown ▸ hisN.1)
          · rw [hown, (horb_mem O hO ap (hoa ▸ hap)).2] at hSmem
            exact hOS hSmem
      -- Split on Case 1 vs Case 2 for orbit O
      by_cases hc2 : isCase2 O
      · -- Case 2: Start at a_0 = canonA0 O, a_1 = canonA1 O
        obtain ⟨ha0O, ha1O, hn0, _⟩ := hcanon_spec O hO hc2
        have hpa0 := (horb_mem O hO _ ha0O).1
        have hoa0 := (horb_mem O hO _ ha0O).2
        set p := minPeriod f (canonA0 O)
        have hp_ge2 : 2 ≤ p := by
          have hp_pos := minPeriod_pos hpa0
          by_contra hlt
          have hp1 : p = 1 := by omega
          have hs : stepN f p (canonA0 O) = some (canonA0 O) := stepN_minPeriod hpa0
          rw [hp1, stepN_one, hn0] at hs
          exact (isNext_of_nextFn_eq_some G bip hn0).2.2.1 (Option.some.inj hs).symm
        let seqA : ℕ → V := fun t => (stepN f t (canonA0 O)).getD (Classical.arbitrary V)
        have hseqA_spec : ∀ t, stepN f t (canonA0 O) = some (seqA t) := by
          intro t
          obtain ⟨y, hy⟩ := stepN_isSome_of_isPer hpa0 t
          simp [seqA, hy]
        have hseqA_0 : seqA 0 = canonA0 O := rfl
        have hseqA_1 : seqA 1 = canonA1 O := by
          have h := hseqA_spec 1; rw [stepN_one, hn0] at h; exact (Option.some.inj h).symm
        have hseqA_step : ∀ t, f (seqA t) = some (seqA (t + 1)) := by
          intro t
          have h := hseqA_spec (t + 1)
          rw [stepN, hseqA_spec t] at h
          exact h
        have hseqA_mod : ∀ t, seqA (t % p) = seqA t := by
          intro t
          exact Option.some.inj ((hseqA_spec _).symm.trans ((stepN_mod_minPeriod hpa0 t).trans (hseqA_spec t)))
        have hseqA_inO : ∀ t, seqA t ∈ O := by
          intro t; rw [← hoa0]; exact (mem_orbit_iff f _ _).mpr ⟨t, hseqA_spec t⟩
        have hseqA_inL : ∀ t, inL G bip c i (seqA t) := fun t =>
          (isNext_of_nextFn_eq_some G bip (hseqA_step t)).1
        have hseqA_inj : ∀ t₁ < p, ∀ t₂ < p, seqA t₁ = seqA t₂ → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ heq
          apply stepN_inj_of_isPer hpa0 ht₁ ht₂
          rw [hseqA_spec t₁, hseqA_spec t₂, heq]
        have hO_eq_seq : ∀ a ∈ O, ∃ t < p, seqA t = a := by
          intro a ha
          rw [← hoa0] at ha
          obtain ⟨t, ht⟩ := (mem_orbit_iff f _ _).mp ha
          refine ⟨t % p, Nat.mod_lt t (by omega), ?_⟩
          rw [hseqA_mod t]
          exact Option.some.inj ((hseqA_spec t).symm.trans ht)
        let seqB : ℕ → V := fun t => mate G c i (seqA t)
        have hseqB_inj : ∀ t₁ < p, ∀ t₂ < p, seqB t₁ = seqB t₂ → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ h =>
          hseqA_inj t₁ ht₁ t₂ ht₂ (mate_inj G bip htop.1 (hseqA_inL t₁) (hseqA_inL t₂) h)
        have hseqB_own : ∀ t, owner G c i (seqB t) = seqA t := fun t =>
          owner_mate G bip hreg htop.1 (hseqA_inL t)
        have hseqB_not_dom : ∀ t, ¬ (γ (seqB t)).isSome := by
          intro t hdom
          rcases (hγ_dom (seqB t)).mp hdom with h3 | ⟨_, _, _, hSmem⟩
          · exact ((hγ₃_dom_iff _).mp h3).2 (hseqB_own t ▸ hseqA_inL t)
          · rw [hseqB_own t, (horb_mem O hO _ (hseqA_inO t)).2] at hSmem
            exact hOS hSmem
        -- Colors of canonB0 O and canonB1 O in γ (preserved from γ₁!)
        obtain ⟨hcol01_ne, hb0_s1, hb1_s1⟩ := hγ₁_case2 O hO hc2
        have hγ_b0 : γ (canonB0 O) = γ₁ (canonB0 O) :=
          (hγ_pres _ ((hγ₃_dom _).mpr (Or.inl ((hγ₂_dom _).mpr (Or.inl hb0_s1))))).trans (hγ₃_pres₁ _ hb0_s1)
        have hγ_b1 : γ (canonB1 O) = γ₁ (canonB1 O) :=
          (hγ_pres _ ((hγ₃_dom _).mpr (Or.inl ((hγ₂_dom _).mpr (Or.inl hb1_s1))))).trans (hγ₃_pres₁ _ hb1_s1)
        obtain ⟨col₀, hcol₀⟩ := Option.isSome_iff_exists.mp hb0_s1
        obtain ⟨col₁, hcol₁⟩ := Option.isSome_iff_exists.mp hb1_s1
        have hcol01 : col₀ ≠ col₁ := fun h => hcol01_ne (by rw [hcol₀, hcol₁, h])
        -- Step 4a: color seqB 1 with col₀
        let γ_a := Function.update γ (seqB 1) (some col₀)
        have hγa_valid : ValidPart G bip c i γ_a := by
          intro b₁ b₂ col hconf h1 h2
          by_cases hb1 : b₁ = seqB 1
          · subst hb1
            have hb2 : b₂ ≠ seqB 1 := hconf.2.2.1.symm
            simp only [γ_a, Function.update_self, Option.some.injEq] at h1
            simp only [γ_a, Function.update_of_ne hb2] at h2
            have hb2_eq : b₂ = canonB1 O := by
              have h := hconf_γ_only_third (seqA 1) (hseqA_inO 1) b₂ hconf (by simp [h2])
              rwa [hseqA_1] at h
            rw [hb2_eq, hγ_b1, hcol₁] at h2
            exact hcol01 (h1.trans (Option.some.inj h2).symm)
          · by_cases hb2 : b₂ = seqB 1
            · subst hb2
              simp only [γ_a, Function.update_of_ne hb1] at h1
              simp only [γ_a, Function.update_self, Option.some.injEq] at h2
              have hb1_eq : b₁ = canonB1 O := by
                have h := hconf_γ_only_third (seqA 1) (hseqA_inO 1) b₁ (conflictB_symm G bip hconf) (by simp [h1])
                rwa [hseqA_1] at h
              rw [hb1_eq, hγ_b1, hcol₁] at h1
              exact hcol01 (h2.trans (Option.some.inj h1).symm)
            · simp only [γ_a, Function.update_of_ne hb1] at h1
              simp only [γ_a, Function.update_of_ne hb2] at h2
              exact hγ_valid b₁ b₂ col hconf h1 h2
        -- Step 4b: inductively color seqB 2, ..., seqB (p - 1)
        have hstep4b : ∀ m ≤ p, 2 ≤ m →
            ∃ γ' : V → Option (Fin 3), ValidPart G bip c i γ' ∧
              (∀ b, (γ b).isSome → γ' b = γ b) ∧
              γ' (seqB 1) = some col₀ ∧
              (∀ b, (γ' b).isSome ↔ (γ b).isSome ∨ ∃ t, 1 ≤ t ∧ t < m ∧ b = seqB t) := by
          intro m hm h2m
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm1 : m = 1
            · subst hm1
              refine ⟨γ_a, hγa_valid, ?_, by simp [γ_a], ?_⟩
              · intro b hb
                have hne : b ≠ seqB 1 := fun h => hseqB_not_dom 1 (h ▸ hb)
                simp only [γ_a, Function.update_of_ne hne]
              · intro b
                by_cases hbe : b = seqB 1
                · subst hbe
                  simp only [γ_a, Function.update_self, Option.isSome_some, true_iff]
                  exact Or.inr ⟨1, le_rfl, by omega, rfl⟩
                · simp only [γ_a, Function.update_of_ne hbe]
                  constructor <;> intro h
                  · exact Or.inl h
                  · rcases h with h | ⟨t, h1, h2, ht⟩
                    · exact h
                    · have ht1 : t = 1 := by omega
                      exact (hbe (ht1 ▸ ht)).elim
            · obtain ⟨γm, hγm_valid, hγm_pres, hγm_b1, hγm_dom⟩ := ihm (by omega) (by omega)
              have hcard : (Finset.univ.filter (fun b' =>
                  conflictB G bip c i (seqB m) b' ∧ (γm b').isSome)).card ≤ 2 := by
                have hsub : Finset.univ.filter (fun b' =>
                    conflictB G bip c i (seqB m) b' ∧ (γm b').isSome) ⊆
                    {thirdNbr G bip c i (seqA m), seqB (m - 1)} := by
                  intro b' hb'
                  obtain ⟨hconf, hdom'⟩ := (Finset.mem_filter.mp hb').2
                  rw [Finset.mem_insert, Finset.mem_singleton]
                  rcases (hγm_dom b').mp hdom' with hγd | ⟨t, ht1, htm, rfl⟩
                  · exact Or.inl (hconf_γ_only_third (seqA m) (hseqA_inO m) b' hconf hγd)
                  · right
                    have hpm := (horb_mem O hO _ (hseqA_inO m)).1
                    have hmem : (γ₃ (seqB t)).isSome ∨
                        (isB G bip (seqB t) ∧ inL G bip c i (owner G c i (seqB t)) ∧ isPer f (owner G c i (seqB t))) :=
                      Or.inr ⟨mate_isB G bip (hseqA_inL t), hseqB_own t ▸ hseqA_inL t,
                        hseqB_own t ▸ (horb_mem O hO _ (hseqA_inO t)).1⟩
                    rcases hper_conflicts (seqA m) hpm (seqB t) hconf hmem with h1 | h2 | ⟨ap, hap, hfp, h3⟩
                    · exfalso
                      have hvt1 := (le2 G bip hreg htop (hnextVal_spec (seqA m) hpm)).1
                      rw [← h1, hseqB_own t] at hvt1
                      exact not_type1_and_type2 G bip hreg hvt1 (hseqA_inL t).1
                    · exfalso
                      have hnv : nextVal (seqA m) = seqA ((m + 1) % p) := by
                        rw [hseqA_mod (m + 1)]
                        exact Option.some.inj ((hnextVal_spec (seqA m) hpm).symm.trans (hseqA_step m))
                      rw [hnv] at h2
                      have ht_eq := hseqB_inj t (by omega) ((m + 1) % p) (Nat.mod_lt _ (by omega)) h2
                      by_cases hmp : m + 1 = p
                      · rw [hmp, Nat.mod_self] at ht_eq; omega
                      · rw [Nat.mod_eq_of_lt (by omega)] at ht_eq; omega
                    · have hpm1 : isPer f (seqA (m - 1)) := (horb_mem O hO _ (hseqA_inO (m - 1))).1
                      have hpap : isPer f ap := (horb_mem O hO ap ((horb_mem O hO _ (hseqA_inO m)).2 ▸ hap)).1
                      have hfm1 : f (seqA (m - 1)) = some (seqA m) := by
                        have h1 : m - 1 + 1 = m := by omega
                        simpa [h1] using hseqA_step (m - 1)
                      have hapeq : ap = seqA (m - 1) := isPer_pred_unique hpap hpm1 hfp hfm1
                      rw [h3, hapeq]
                exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
              obtain ⟨col, hγm'⟩ := greedy_step G bip hγm_valid hcard
              refine ⟨Function.update γm (seqB m) (some col), hγm', ?_, ?_, ?_⟩
              · intro b hb
                have hne : b ≠ seqB m := fun h => hseqB_not_dom m (h ▸ hb)
                rw [Function.update_of_ne hne, hγm_pres b hb]
              · have hne : seqB 1 ≠ seqB m := fun h => by
                  have := hseqB_inj 1 (by omega) m (by omega) h; omega
                rw [Function.update_of_ne hne, hγm_b1]
              · intro b
                by_cases hbm : b = seqB m
                · subst hbm
                  simp only [Function.update_self, Option.isSome_some, true_iff]
                  exact Or.inr ⟨m, by omega, by omega, rfl⟩
                · rw [Function.update_of_ne hbm, hγm_dom b]
                  constructor
                  · rintro (h | ⟨t, h1, h2, ht⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨t, h1, by omega, ht⟩
                  · rintro (h | ⟨t, h1, h2, ht⟩)
                    · exact Or.inl h
                    · have htm : t < m := by
                        by_contra hge
                        have hteq : t = m := by omega
                        exact hbm (hteq ▸ ht)
                      exact Or.inr ⟨t, h1, htm, ht⟩
        obtain ⟨γb, hγb_valid, hγb_pres, hγb_b1, hγb_dom⟩ := hstep4b p le_rfl hp_ge2
        -- Step 4c: Color seqB 0! Its colored conflicts are in {canonB0 O, seqB 1, seqB (p - 1)}
        -- and canonB0 O and seqB 1 BOTH have color col₀, so at most 2 distinct colors are used!
        let used0 : Finset (Fin 3) := {col₀, (γb (seqB (p - 1))).getD col₀}
        have hlt0 : used0.card < (Finset.univ : Finset (Fin 3)).card := by
          calc used0.card ≤ 2 := Finset.card_le_two
            _ < 3 := by decide
            _ = (Finset.univ : Finset (Fin 3)).card := by decide
        obtain ⟨col_0, -, hcol_0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt0
        have hcol0_ne_c0 : col_0 ≠ col₀ := fun h => hcol_0 (by simp [used0, h])
        have hcol0_ne_last : γb (seqB (p - 1)) ≠ some col_0 := by
          intro h
          apply hcol_0
          simp [used0, h]
        have hγb_b0 : γb (canonB0 O) = some col₀ := by
          have hb0_γ : (γ (canonB0 O)).isSome := by rw [hγ_b0, hcol₀]; rfl
          rw [hγb_pres _ hb0_γ, hγ_b0, hcol₀]
        have hconf0_only : ∀ b', conflictB G bip c i (seqB 0) b' → (γb b').isSome →
            b' = canonB0 O ∨ b' = seqB 1 ∨ b' = seqB (p - 1) := by
          intro b' hconf hdom'
          rcases (hγb_dom b').mp hdom' with hγd | ⟨t, ht1, htp, rfl⟩
          · left
            have h := hconf_γ_only_third (seqA 0) (hseqA_inO 0) b' hconf hγd
            rwa [hseqA_0] at h
          · have hmem : (γ₃ (seqB t)).isSome ∨
                (isB G bip (seqB t) ∧ inL G bip c i (owner G c i (seqB t)) ∧ isPer f (owner G c i (seqB t))) :=
              Or.inr ⟨mate_isB G bip (hseqA_inL t), hseqB_own t ▸ hseqA_inL t,
                hseqB_own t ▸ (horb_mem O hO _ (hseqA_inO t)).1⟩
            rcases hper_conflicts (seqA 0) hpa0 (seqB t) hconf hmem with h1 | h2 | ⟨ap, hap, hfp, h3⟩
            · exfalso
              have hvt1 := (le2 G bip hreg htop (hnextVal_spec (seqA 0) hpa0)).1
              rw [← h1, hseqB_own t] at hvt1
              exact not_type1_and_type2 G bip hreg hvt1 (hseqA_inL t).1
            · right; left
              have hnv : nextVal (seqA 0) = seqA 1 := by
                exact Option.some.inj ((hnextVal_spec (seqA 0) hpa0).symm.trans (hseqA_step 0))
              rwa [hnv] at h2
            · right; right
              have hpp1 : isPer f (seqA (p - 1)) := (horb_mem O hO _ (hseqA_inO (p - 1))).1
              have hpap : isPer f ap := (horb_mem O hO ap (hoa0 ▸ hap)).1
              have hfpm1 : f (seqA (p - 1)) = some (seqA 0) := by
                have h1 : p - 1 + 1 = p := by omega
                have hs := hseqA_step (p - 1)
                rw [h1, ← hseqA_mod p, Nat.mod_self] at hs
                exact hs
              have hapeq : ap = seqA (p - 1) := isPer_pred_unique hpap hpp1 hfp hfpm1
              rw [h3, hapeq]
        let γ_final := Function.update γb (seqB 0) (some col_0)
        have hγf_valid : ValidPart G bip c i γ_final := by
          intro b₁ b₂ col hconf h1 h2
          by_cases hb1 : b₁ = seqB 0
          · subst hb1
            have hb2 : b₂ ≠ seqB 0 := hconf.2.2.1.symm
            simp only [γ_final, Function.update_self, Option.some.injEq] at h1
            simp only [γ_final, Function.update_of_ne hb2] at h2
            subst h1
            rcases hconf0_only b₂ hconf (by simp [h2]) with rfl | rfl | rfl
            · rw [hγb_b0] at h2; exact hcol0_ne_c0 (Option.some.inj h2).symm
            · rw [hγb_b1] at h2; exact hcol0_ne_c0 (Option.some.inj h2).symm
            · exact hcol0_ne_last h2
          · by_cases hb2 : b₂ = seqB 0
            · subst hb2
              simp only [γ_final, Function.update_of_ne hb1] at h1
              simp only [γ_final, Function.update_self, Option.some.injEq] at h2
              subst h2
              rcases hconf0_only b₁ (conflictB_symm G bip hconf) (by simp [h1]) with rfl | rfl | rfl
              · rw [hγb_b0] at h1; exact hcol0_ne_c0 (Option.some.inj h1).symm
              · rw [hγb_b1] at h1; exact hcol0_ne_c0 (Option.some.inj h1).symm
              · exact hcol0_ne_last h1
            · simp only [γ_final, Function.update_of_ne hb1] at h1
              simp only [γ_final, Function.update_of_ne hb2] at h2
              exact hγb_valid b₁ b₂ col hconf h1 h2
        refine ⟨γ_final, hγf_valid, ?_, ?_⟩
        · intro b hb3
          have hbγ : (γ b).isSome := (hγ_dom b).mpr (Or.inl hb3)
          have hne : b ≠ seqB 0 := fun h => hseqB_not_dom 0 (h ▸ hbγ)
          dsimp [γ_final]
          rw [Function.update_of_ne hne, hγb_pres b hbγ, hγ_pres b hb3]
        · intro b
          by_cases hb0 : b = seqB 0
          · subst hb0
            simp only [γ_final, Function.update_self, Option.isSome_some, true_iff]
            exact Or.inr ⟨mate_isB G bip (hseqA_inL 0), hseqB_own 0 ▸ hseqA_inL 0,
              hseqB_own 0 ▸ hpa0, by rw [hseqB_own 0, hseqA_0, hoa0]; exact Finset.mem_insert_self O S⟩
          · dsimp [γ_final]
            rw [Function.update_of_ne hb0, hγb_dom b, hγ_dom b]
            constructor
            · rintro ((h3 | ⟨h1, h2, h3, hS⟩) | ⟨t, ht1, htp, rfl⟩)
              · exact Or.inl h3
              · exact Or.inr ⟨h1, h2, h3, Finset.mem_insert_of_mem hS⟩
              · exact Or.inr ⟨mate_isB G bip (hseqA_inL t), hseqB_own t ▸ hseqA_inL t,
                  hseqB_own t ▸ (horb_mem O hO _ (hseqA_inO t)).1,
                  by rw [hseqB_own t, (horb_mem O hO _ (hseqA_inO t)).2]; exact Finset.mem_insert_self O S⟩
            · rintro (h3 | ⟨h1, h2, h3, hOSmem⟩)
              · exact Or.inl (Or.inl h3)
              · rcases Finset.mem_insert.mp hOSmem with hOeq | hSmem
                · obtain ⟨t, htp, htseq⟩ := hO_eq_seq (owner G c i b) (hOeq ▸ orbit_self f _)
                  have hmb : b = seqB t := by
                    dsimp [seqB]; rw [htseq]
                    exact (mate_eq_of G bip h2 (owner_spec G bip hreg htop.1 h1 i).1
                      (owner_spec G bip hreg htop.1 h1 i).2).symm
                  have ht1 : 1 ≤ t := by
                    by_contra h0
                    have ht0 : t = 0 := by omega
                    exact hb0 (ht0 ▸ hmb)
                  exact Or.inr ⟨t, ht1, htp, hmb⟩
                · exact Or.inl (Or.inr ⟨h1, h2, h3, hSmem⟩)
      · -- Case 1: thirdNbr is constant along O, so minPeriod is EVEN by le21!
        obtain ⟨a₀, ha₀O⟩ : O.Nonempty := by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
          exact ⟨x, orbit_self f x⟩
        have hpa0 := (horb_mem O hO a₀ ha₀O).1
        have hoa0 := (horb_mem O hO a₀ ha₀O).2
        have hconst_step : ∀ a ∈ O, thirdNbr G bip c i a = thirdNbr G bip c i (nextVal a) := by
          intro a ha
          by_contra hne
          exact hc2 ⟨a, ha, hne⟩
        have hpeven : Even (minPeriod f a₀) :=
          le21 G bip hreg hopt hpa0 (hnextVal_spec a₀ hpa0) (hconst_step a₀ ha₀O)
        set p := minPeriod f a₀
        have hp_pos : 0 < p := minPeriod_pos hpa0
        have hp_ge2 : 2 ≤ p := by
          obtain ⟨k, hk⟩ := hpeven; omega
        let seqA : ℕ → V := fun t => (stepN f t a₀).getD (Classical.arbitrary V)
        have hseqA_spec : ∀ t, stepN f t a₀ = some (seqA t) := by
          intro t; obtain ⟨y, hy⟩ := stepN_isSome_of_isPer hpa0 t; simp [seqA, hy]
        have hseqA_step : ∀ t, f (seqA t) = some (seqA (t + 1)) := by
          intro t; have h := hseqA_spec (t + 1); rw [stepN, hseqA_spec t] at h; exact h
        have hseqA_mod : ∀ t, seqA (t % p) = seqA t := fun t =>
          Option.some.inj ((hseqA_spec _).symm.trans ((stepN_mod_minPeriod hpa0 t).trans (hseqA_spec t)))
        have hseqA_inO : ∀ t, seqA t ∈ O := fun t => by
          rw [← hoa0]; exact (mem_orbit_iff f _ _).mpr ⟨t, hseqA_spec t⟩
        have hseqA_inL : ∀ t, inL G bip c i (seqA t) := fun t =>
          (isNext_of_nextFn_eq_some G bip (hseqA_step t)).1
        have hseqA_inj : ∀ t₁ < p, ∀ t₂ < p, seqA t₁ = seqA t₂ → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ heq =>
          stepN_inj_of_isPer hpa0 ht₁ ht₂ (by rw [hseqA_spec t₁, hseqA_spec t₂, heq])
        have hO_eq_seq : ∀ a ∈ O, ∃ t < p, seqA t = a := by
          intro a ha
          rw [← hoa0] at ha
          obtain ⟨t, ht⟩ := (mem_orbit_iff f _ _).mp ha
          refine ⟨t % p, Nat.mod_lt t hp_pos, ?_⟩
          rw [hseqA_mod t]
          exact Option.some.inj ((hseqA_spec t).symm.trans ht)
        have hthird_const : ∀ t, thirdNbr G bip c i (seqA t) = thirdNbr G bip c i a₀ := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            have hnv : nextVal (seqA t) = seqA (t + 1) :=
              Option.some.inj ((hnextVal_spec (seqA t) (horb_mem O hO _ (hseqA_inO t)).1).symm.trans (hseqA_step t))
            rw [← hnv, ← hconst_step (seqA t) (hseqA_inO t), iht]
        set b'0 := thirdNbr G bip c i a₀
        have hb'0_dom : (γ b'0).isSome := by
          have hn0 := hnextVal_spec a₀ hpa0
          have hv0 := (le2 G bip hreg htop hn0).1
          have hb0B := isB_of_adj_isA G bip (isNext_of_nextFn_eq_some G bip hn0).1.1.1
            (thirdNbr_spec G bip hreg htop.1 hn0).1
          have hs1 : (γ₁ b'0).isSome := (hγ₁_dom b'0).mpr ⟨hb0B, hv0⟩
          exact (hγ_dom b'0).mpr (Or.inl ((hγ₃_dom b'0).mpr (Or.inl ((hγ₂_dom b'0).mpr (Or.inl hs1)))))
        obtain ⟨col₀, hcol₀⟩ := Option.isSome_iff_exists.mp hb'0_dom
        -- Pick two distinct colors c_even, c_odd ∈ Fin 3 \ {col₀}
        let c_even : Fin 3 := ⟨(col₀.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        let c_odd : Fin 3 := ⟨(col₀.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
        have hce_ne : c_even ≠ col₀ := by
          intro h; have := congrArg Fin.val h; dsimp [c_even] at this; omega
        have hco_ne : c_odd ≠ col₀ := by
          intro h; have := congrArg Fin.val h; dsimp [c_odd] at this; omega
        have hceo_ne : c_even ≠ c_odd := by
          intro h; have := congrArg Fin.val h; dsimp [c_even, c_odd] at this; omega
        let seqB : ℕ → V := fun t => mate G c i (seqA t)
        have hseqB_own : ∀ t, owner G c i (seqB t) = seqA t := fun t =>
          owner_mate G bip hreg htop.1 (hseqA_inL t)
        have hseqB_inj : ∀ t₁ < p, ∀ t₂ < p, seqB t₁ = seqB t₂ → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ h =>
          hseqA_inj t₁ ht₁ t₂ ht₂ (mate_inj G bip htop.1 (hseqA_inL t₁) (hseqA_inL t₂) h)
        have hseqB_not_dom : ∀ t, ¬ (γ (seqB t)).isSome := by
          intro t hdom
          rcases (hγ_dom (seqB t)).mp hdom with h3 | ⟨_, _, _, hSmem⟩
          · exact ((hγ₃_dom_iff _).mp h3).2 (hseqB_own t ▸ hseqA_inL t)
          · rw [hseqB_own t, (horb_mem O hO _ (hseqA_inO t)).2] at hSmem
            exact hOS hSmem
        let idxO : V → ℕ := fun b =>
          if h : ∃ t < p, seqB t = b then Classical.choose h else 0
        let γ_new : V → Option (Fin 3) := fun b =>
          if ∃ t < p, seqB t = b then
            some (if idxO b % 2 = 0 then c_even else c_odd)
          else γ b
        have hγnew_at : ∀ t < p, γ_new (seqB t) = some (if t % 2 = 0 then c_even else c_odd) := by
          intro t ht
          have hex : ∃ s < p, seqB s = seqB t := ⟨t, ht, rfl⟩
          have hidx : idxO (seqB t) = t := by
            dsimp [idxO]; rw [dif_pos hex]
            exact hseqB_inj _ (Classical.choose_spec hex).1 t ht (Classical.choose_spec hex).2
          dsimp [γ_new]
          rw [if_pos hex, hidx]
        have hγnew_valid : ValidPart G bip c i γ_new := by
          intro b₁ b₂ col hconf h1 h2
          by_cases he1 : ∃ t < p, seqB t = b₁
          · obtain ⟨t₁, ht₁, rfl⟩ := he1
            rw [hγnew_at t₁ ht₁] at h1
            by_cases he2 : ∃ t < p, seqB t = b₂
            · obtain ⟨t₂, ht₂, rfl⟩ := he2
              rw [hγnew_at t₂ ht₂] at h2
              have hpt1 := (horb_mem O hO _ (hseqA_inO t₁)).1
              have hmem : (γ₃ (seqB t₂)).isSome ∨
                  (isB G bip (seqB t₂) ∧ inL G bip c i (owner G c i (seqB t₂)) ∧ isPer f (owner G c i (seqB t₂))) :=
                Or.inr ⟨mate_isB G bip (hseqA_inL t₂), hseqB_own t₂ ▸ hseqA_inL t₂,
                  hseqB_own t₂ ▸ (horb_mem O hO _ (hseqA_inO t₂)).1⟩
              have hpar_ne : t₁ % 2 ≠ t₂ % 2 := by
                obtain ⟨k, hk⟩ := hpeven
                rcases hper_conflicts (seqA t₁) hpt1 (seqB t₂) hconf hmem with hA | hB | ⟨ap, hap, hfp, hC⟩
                · exfalso
                  have hvt1 := (le2 G bip hreg htop (hnextVal_spec (seqA t₁) hpt1)).1
                  rw [← hA, hseqB_own t₂] at hvt1
                  exact not_type1_and_type2 G bip hreg hvt1 (hseqA_inL t₂).1
                · have hnv : nextVal (seqA t₁) = seqA ((t₁ + 1) % p) := by
                    rw [hseqA_mod (t₁ + 1)]
                    exact Option.some.inj ((hnextVal_spec (seqA t₁) hpt1).symm.trans (hseqA_step t₁))
                  rw [hnv] at hB
                  have ht2eq := hseqB_inj t₂ ht₂ ((t₁ + 1) % p) (Nat.mod_lt _ hp_pos) hB
                  rw [mod_succ_eq ht₁] at ht2eq
                  split_ifs at ht2eq <;> omega
                · have hpred_mod : (t₁ + p - 1) % p = if t₁ = 0 then p - 1 else t₁ - 1 := by
                    split_ifs with h0
                    · subst h0; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
                    · have hrew : t₁ + p - 1 = (t₁ - 1) + p := by omega
                      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have hprev : isPer f (seqA ((t₁ + p - 1) % p)) :=
                    (horb_mem O hO _ (hseqA_inO _)).1
                  have hpap : isPer f ap := (horb_mem O hO ap ((horb_mem O hO _ (hseqA_inO t₁)).2 ▸ hap)).1
                  have hfprev : f (seqA ((t₁ + p - 1) % p)) = some (seqA t₁) := by
                    have hs := hseqA_step ((t₁ + p - 1) % p)
                    have hm : ((t₁ + p - 1) % p + 1) % p = t₁ := by
                      rw [hpred_mod]
                      split_ifs with h0
                      · subst h0
                        have h1 : p - 1 + 1 = p := by omega
                        rw [h1, Nat.mod_self]
                      · have h1 : t₁ - 1 + 1 = t₁ := by omega
                        rw [h1, Nat.mod_eq_of_lt ht₁]
                    rw [← hseqA_mod ((t₁ + p - 1) % p + 1), hm] at hs
                    exact hs
                  have hapeq : ap = seqA ((t₁ + p - 1) % p) := isPer_pred_unique hpap hprev hfp hfprev
                  rw [hapeq] at hC
                  have ht2eq := hseqB_inj t₂ ht₂ ((t₁ + p - 1) % p) (Nat.mod_lt _ hp_pos) hC
                  rw [hpred_mod] at ht2eq
                  split_ifs at ht2eq <;> omega
              have hcol_eq := (Option.some.inj h1).trans (Option.some.inj h2).symm
              split_ifs at hcol_eq with hp1 hp2
              · exact hpar_ne (hp1.trans hp2.symm)
              · exact hceo_ne hcol_eq
              · exact hceo_ne hcol_eq.symm
              · omega
            · dsimp [γ_new] at h2; rw [if_neg he2] at h2
              have hb2_eq := hconf_γ_only_third (seqA t₁) (hseqA_inO t₁) b₂ hconf (by simp [h2])
              rw [hthird_const t₁] at hb2_eq
              rw [hb2_eq, hcol₀] at h2
              have hcol_eq := (Option.some.inj h1).trans (Option.some.inj h2).symm
              split_ifs at hcol_eq
              · exact hce_ne hcol_eq
              · exact hco_ne hcol_eq
          · by_cases he2 : ∃ t < p, seqB t = b₂
            · obtain ⟨t₂, ht₂, rfl⟩ := he2
              dsimp [γ_new] at h1; rw [if_neg he1] at h1
              rw [hγnew_at t₂ ht₂] at h2
              have hb1_eq := hconf_γ_only_third (seqA t₂) (hseqA_inO t₂) b₁ (conflictB_symm G bip hconf) (by simp [h1])
              rw [hthird_const t₂] at hb1_eq
              rw [hb1_eq, hcol₀] at h1
              have hcol_eq := (Option.some.inj h2).trans (Option.some.inj h1).symm
              split_ifs at hcol_eq
              · exact hce_ne hcol_eq
              · exact hco_ne hcol_eq
            · dsimp [γ_new] at h1 h2
              rw [if_neg he1] at h1
              rw [if_neg he2] at h2
              exact hγ_valid b₁ b₂ col hconf h1 h2
        refine ⟨γ_new, hγnew_valid, ?_, ?_⟩
        · intro b hb3
          have hbγ : (γ b).isSome := (hγ_dom b).mpr (Or.inl hb3)
          have hnot : ¬ ∃ t < p, seqB t = b := by
            rintro ⟨t, _, rfl⟩; exact hseqB_not_dom t hbγ
          dsimp [γ_new]; rw [if_neg hnot]; exact hγ_pres b hb3
        · intro b
          by_cases hex : ∃ t < p, seqB t = b
          · obtain ⟨t, ht, rfl⟩ := hex
            rw [hγnew_at t ht]
            simp only [Option.isSome_some, true_iff]
            exact Or.inr ⟨mate_isB G bip (hseqA_inL t), hseqB_own t ▸ hseqA_inL t,
              hseqB_own t ▸ (horb_mem O hO _ (hseqA_inO t)).1,
              by rw [hseqB_own t, (horb_mem O hO _ (hseqA_inO t)).2]; exact Finset.mem_insert_self O S⟩
          · dsimp [γ_new]; rw [if_neg hex, hγ_dom b]
            constructor
            · rintro (h3 | ⟨h1, h2, h3, hS⟩)
              · exact Or.inl h3
              · exact Or.inr ⟨h1, h2, h3, Finset.mem_insert_of_mem hS⟩
            · rintro (h3 | ⟨h1, h2, h3, hOSmem⟩)
              · exact Or.inl h3
              · rcases Finset.mem_insert.mp hOSmem with hOeq | hSmem
                · exfalso
                  obtain ⟨t, htp, htseq⟩ := hO_eq_seq (owner G c i b) (hOeq ▸ orbit_self f _)
                  have hmb : seqB t = b := by
                    dsimp [seqB]; rw [htseq]
                    exact mate_eq_of G bip h2 (owner_spec G bip hreg htop.1 h1 i).1
                      (owner_spec G bip hreg htop.1 h1 i).2
                  exact hex ⟨t, htp, hmb⟩
                · exact Or.inr ⟨h1, h2, h3, hSmem⟩
  obtain ⟨γ₄, hγ₄_valid, _, hγ₄_dom⟩ := hstage4 orbits (Finset.Subset.refl orbits)
  have hγ₄_dom_iff : ∀ b, (γ₄ b).isSome ↔
      isB G bip b ∧ (¬ inL G bip c i (owner G c i b) ∨ isPer f (owner G c i b)) := by
    intro b
    rw [hγ₄_dom b, hγ₃_dom_iff b]
    constructor
    · rintro (⟨hbB, hnin⟩ | ⟨hbB, _, hper, _⟩)
      · exact ⟨hbB, Or.inl hnin⟩
      · exact ⟨hbB, Or.inr hper⟩
    · rintro ⟨hbB, hnin | hper⟩
      · exact Or.inl ⟨hbB, hnin⟩
      · by_cases hin : inL G bip c i (owner G c i b)
        · exact Or.inr ⟨hbB, hin, hper, Finset.mem_image.mpr
            ⟨owner G c i b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hper⟩, rfl⟩⟩
        · exact Or.inl ⟨hbB, hin⟩
  -- STAGE 5: Color non-periodic lonely vertices in increasing order of depth f (owner c i b)
  have hstage5 : ∀ d : ℕ, ∃ γ : V → Option (Fin 3), ValidPart G bip c i γ ∧
      (∀ b, (γ b).isSome ↔ isB G bip b ∧
        (¬ inL G bip c i (owner G c i b) ∨ isPer f (owner G c i b) ∨ depth f (owner G c i b) ≤ d)) := by
    intro d
    induction d with
    | zero =>
      refine ⟨γ₄, hγ₄_valid, fun b => ?_⟩
      rw [hγ₄_dom_iff b]
      constructor
      · rintro ⟨hbB, h⟩; exact ⟨hbB, h.elim Or.inl (fun hp => Or.inr (Or.inl hp))⟩
      · rintro ⟨hbB, hnin | hper | hd0⟩
        · exact ⟨hbB, Or.inl hnin⟩
        · exact ⟨hbB, Or.inr hper⟩
        · by_cases hp : isPer f (owner G c i b)
          · exact ⟨hbB, Or.inr hp⟩
          · have hpos := depth_pos_of_not_isPer hp; omega
    | succ d ihd =>
      obtain ⟨γd, hγd_valid, hγd_dom⟩ := ihd
      let Td : Finset V := Finset.univ.filter (fun b =>
        isB G bip b ∧ inL G bip c i (owner G c i b) ∧
        ¬ isPer f (owner G c i b) ∧ depth f (owner G c i b) = d + 1)
      obtain ⟨γd', hγd'_valid, _, hγd'_dom⟩ := greedy_extend_finset G bip Td γd hγd_valid (by
        intro b hb
        obtain ⟨hbB, hinL, hnotper, hdep⟩ := (Finset.mem_filter.mp hb).2
        have hsub : Finset.univ.filter (fun b' => conflictB G bip c i b b' ∧ ((γd b').isSome ∨ b' ∈ Td))
            ⊆ (G.neighborFinset (owner G c i b)).erase b := by
          intro b' hb'
          obtain ⟨hconf, hmem⟩ := (Finset.mem_filter.mp hb').2
          rcases conflictB_cases G bip hreg htop.1 hconf with hA | ⟨hadj', hne'⟩
          · exact hA
          · exfalso
            have hpos' := degIn_pos_of_adj G (owner_spec G bip hreg htop.1 hconf.2.1 i).1
              (owner_spec G bip hreg htop.1 hconf.2.1 i).2
            have hinL' := le00 G bip hreg htop (owner_isA G bip hreg htop.1 hbB i)
              (owner_spec G bip hreg htop.1 hbB i).1 (owner_spec G bip hreg htop.1 hbB i).2
              hinL.2 hadj' hne' hpos'
            have hmb : mate G c i (owner G c i b) = b :=
              mate_eq_of G bip hinL (owner_spec G bip hreg htop.1 hbB i).1
                (owner_spec G bip hreg htop.1 hbB i).2
            have hstep : f (owner G c i b') = some (owner G c i b) := by
              rw [nextFn_eq_some_iff G bip huniq]
              exact ⟨hinL', hinL, hne', hmb.symm ▸ hadj'⟩
            have hnotper' : ¬ isPer f (owner G c i b') :=
              fun hp => hnotper (isPer_step hp hstep).1
            have hdep' : depth f (owner G c i b') = d + 2 := by
              rw [depth_eq_succ_of_step hnotper' hnotper hstep, hdep]
            rcases hmem with hd_dom | hTd
            · rcases ((hγd_dom b').mp hd_dom).2 with hnin | hper | hle
              · exact hnin hinL'
              · exact hnotper' hper
              · omega
            · have := (Finset.mem_filter.mp hTd).2.2.2.2
              omega
        exact (Finset.card_le_card hsub).trans
          (card_erase_neighbor_le_two G hreg (owner_spec G bip hreg htop.1 hbB i).1))
      refine ⟨γd', hγd'_valid, fun b => ?_⟩
      rw [hγd'_dom b, hγd_dom b]
      constructor
      · rintro (⟨hbB, h⟩ | hTd)
        · exact ⟨hbB, by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))⟩
        · obtain ⟨hbB, _, _, hdep⟩ := (Finset.mem_filter.mp hTd).2
          exact ⟨hbB, Or.inr (Or.inr (by omega))⟩
      · rintro ⟨hbB, hnin | hper | hle⟩
        · exact Or.inl ⟨hbB, Or.inl hnin⟩
        · exact Or.inl ⟨hbB, Or.inr (Or.inl hper)⟩
        · by_cases hin : inL G bip c i (owner G c i b)
          · by_cases hp : isPer f (owner G c i b)
            · exact Or.inl ⟨hbB, Or.inr (Or.inl hp)⟩
            · by_cases hle' : depth f (owner G c i b) ≤ d
              · exact Or.inl ⟨hbB, Or.inr (Or.inr hle')⟩
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB, hin, hp, by omega⟩)
          · exact Or.inl ⟨hbB, Or.inl hin⟩
  obtain ⟨γ₅, hγ₅_valid, hγ₅_dom⟩ := hstage5 (Fintype.card V)
  refine ⟨fun b => (γ₅ b).getD 0, ?_⟩
  intro b₁ b₂ hconf heq
  have hs1 : (γ₅ b₁).isSome := (hγ₅_dom b₁).mpr ⟨hconf.1, Or.inr (Or.inr (depth_le_card f _))⟩
  have hs2 : (γ₅ b₂).isSome := (hγ₅_dom b₂).mpr ⟨hconf.2.1, Or.inr (Or.inr (depth_le_card f _))⟩
  obtain ⟨col₁, hcol₁⟩ := Option.isSome_iff_exists.mp hs1
  obtain ⟨col₂, hcol₂⟩ := Option.isSome_iff_exists.mp hs2
  dsimp at heq
  rw [hcol₁, hcol₂] at heq
  simp only [Option.getD_some] at heq
  subst heq
  exact hγ₅_valid b₁ b₂ col₁ hconf hcol₁ hcol₂

private lemma case_three {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hreg : G.IsRegularOfDegree 3) :
    strongChromaticIndex G ≤ ((3 ^ 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨bip⟩ := hBip
  by_cases hemp : IsEmpty V
  · refine colorable_of_bipartite_fn G bip 9 (fun _ _ => 0) ?_
    intro a₁; exact (hemp.false a₁).elim
  · haveI : Nonempty V := not_isEmpty_iff.mp hemp
    obtain ⟨c, hopt⟩ := exists_optimal G bip hreg
    have hlayer : ∀ i : Fin 3, ∃ γ : V → Fin 3,
        ∀ b₁ b₂, conflictB G bip c i b₁ b₂ → γ b₁ ≠ γ b₂ :=
      fun i => layer_colorable G bip hreg hopt i
    let γ : Fin 3 → V → Fin 3 := fun i => Classical.choose (hlayer i)
    have hγ : ∀ i b₁ b₂, conflictB G bip c i b₁ b₂ → γ i b₁ ≠ γ i b₂ :=
      fun i => Classical.choose_spec (hlayer i)
    refine colorable_of_bipartite_fn G bip 9
      (fun a b => ⟨3 * (c a b).val + (γ (c a b) b).val, by
        have h1 := (c a b).isLt; have h2 := (γ (c a b) b).isLt; omega⟩) ?_
    intro a₁ b₁ a₂ b₂ ha₁ hadj₁ ha₂ hadj₂ hne hcross heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hc1 := (c a₁ b₁).isLt
    have hc2 := (c a₂ b₂).isLt
    have hg1 := (γ (c a₁ b₁) b₁).isLt
    have hg2 := (γ (c a₂ b₂) b₂).isLt
    have hceq : c a₁ b₁ = c a₂ b₂ := Fin.ext (by omega)
    set i := c a₁ b₁
    have hgeq : γ i b₁ = γ i b₂ := Fin.ext (by
      have : (γ i b₁).val = (γ (c a₂ b₂) b₂).val := by omega
      rwa [← hceq] at this)
    have hb₁ : isB G bip b₁ := isB_of_adj_isA G bip ha₁ hadj₁
    have hb₂ : isB G bip b₂ := isB_of_adj_isA G bip ha₂ hadj₂
    have hown1 : owner G c i b₁ = a₁ := owner_eq_of G bip hreg hopt.1 hb₁ hadj₁ rfl
    have hown2 : owner G c i b₂ = a₂ := owner_eq_of G bip hreg hopt.1 hb₂ hadj₂ hceq.symm
    have hbne : b₁ ≠ b₂ := by
      intro hbeq
      subst hbeq
      have haeq : a₁ = a₂ := hown1.symm.trans hown2
      exact hne (by rw [haeq])
    exact hγ i b₁ b₂ ⟨hb₁, hb₂, hbne, Or.inl (hown1.symm ▸ hcross)⟩ hgeq

end CubicBipartite

end BipartiteStrongChromaticIndexH1

theorem OMA.solution : OMA.R_bipartite_strong_chromatic_index_delta_squared_R1.H1 := by
  intro d hd V _ G _ hBip hreg
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact BipartiteStrongChromaticIndexH1.case_zero G hBip hreg
  · exact BipartiteStrongChromaticIndexH1.case_one G hBip hreg
  · exact BipartiteStrongChromaticIndexH1.case_two G hBip hreg
  · exact BipartiteStrongChromaticIndexH1.case_three G hBip hreg
