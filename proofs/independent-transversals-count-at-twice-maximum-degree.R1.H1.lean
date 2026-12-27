import OMAReductions.R_independent_transversals_count_at_twice_maximum_degree_R1

/-!
# Case `d = 1` of the independent transversal count bound

Source: Conjecture 4 of Cames van Batenburg, Haxell, Kang and Wdowinski,
https://arxiv.org/html/2611.21966v1#Thmconj4, reduced in
`independent-transversals-count-at-twice-maximum-degree.R1`.

For `d = 1`, `G` is a matching on `Fin n × Fin 2` with no intra-part edges.
Adding the `n` part edges `{(i, 0), (i, 1)}` yields a bipartite graph (every
component is an alternating path or even cycle), so it admits a proper
`2`-coloring `c : Fin n × Fin 2 → Bool`. The proof constructs `c` by induction
on the number of edges of `G`: when restoring an edge `u ~ v` whose endpoints
share a color, flipping `c` on the alternating reachability component of `u`
leaves `v` untouched by parity and fixes the conflict. The two color classes
define two distinct independent transversals.
-/

namespace OMA.P_independent_transversals_count_at_twice_maximum_degree_R1_H1

open Finset

private abbrev Vert (n : ℕ) := Fin n × Fin 2

private def flip {n : ℕ} (v : Vert n) : Vert n := (v.1, 1 - v.2)

private lemma flip_invol {n : ℕ} (v : Vert n) : flip (flip v) = v := by
  rcases v with ⟨i, x⟩
  fin_cases x <;> simp [flip]

private lemma deg_le_one_unique {n : ℕ} (G : SimpleGraph (Vert n))
    (hdeg : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ 1)
    {x y z : Vert n} (hy : G.Adj x y) (hz : G.Adj x z) : y = z := by
  classical
  have hmemy : y ∈ Finset.univ.filter (G.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  have hmemz : z ∈ Finset.univ.filter (G.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hle : (Finset.univ.filter (G.Adj x)).card ≤ 1 := by
    simpa [OMA.S_independent_transversals_count_at_twice_maximum_degree.degree] using hdeg x
  exact Finset.card_le_one_iff.mp hle hmemy hmemz

private lemma deg_erase_le {n : ℕ} (G : SimpleGraph (Vert n)) (u v : Vert n)
    (hdeg : ∀ w, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G w ≤ 1) :
    let G' : SimpleGraph (Vert n) :=
      { Adj := fun a b => G.Adj a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)
        symm := ⟨by
          intro a b ⟨h, h1, h2⟩
          exact ⟨h.symm, fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩⟩⟩
        loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩ }
    ∀ w, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G' w ≤ 1 := by
  classical
  intro G' w
  have hsub : Finset.univ.filter (G'.Adj w) ⊆ Finset.univ.filter (G.Adj w) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1⟩
  calc OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G' w
      = (Finset.univ.filter (G'.Adj w)).card := by
        unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.degree
        convert rfl
    _ ≤ (Finset.univ.filter (G.Adj w)).card := Finset.card_le_card hsub
    _ = OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G w := by
        unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.degree
        convert rfl
    _ ≤ 1 := hdeg w

private inductive AltReach {n : ℕ} (G' : SimpleGraph (Vert n)) (u : Vert n) :
    Vert n → Bool → Prop where
  | start : AltReach G' u u false
  | stepM {x y : Vert n} : AltReach G' u x false → y = flip x → AltReach G' u y true
  | stepG {x y : Vert n} : AltReach G' u x true → G'.Adj x y → AltReach G' u y false

private lemma altReach_color {n : ℕ} (G' : SimpleGraph (Vert n)) (c : Vert n → Bool)
    (hcM : ∀ x, c (flip x) = !c x)
    (hcG : ∀ x y, G'.Adj x y → c x ≠ c y)
    (u x : Vert n) (b : Bool) (h : AltReach G' u x b) :
    c x = if b then !c u else c u := by
  induction h with
  | start => simp
  | @stepM x y _ hy ih =>
    subst hy
    rw [hcM, ih]
    simp
  | @stepG x y _ hxy ih =>
    have hne : c x ≠ c y := hcG x y hxy
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [↓reduceIte] at ih
    rw [ih] at hne
    cases hc1 : c u <;> cases hc2 : c y <;> simp_all

private lemma altReach_flip_closed {n : ℕ} (G' : SimpleGraph (Vert n)) (u x : Vert n)
    (h : ∃ b, AltReach G' u x b) : ∃ b, AltReach G' u (flip x) b := by
  obtain ⟨b, hb⟩ := h
  cases hb with
  | start => exact ⟨true, .stepM .start rfl⟩
  | @stepM x₀ _ hx₀ hy =>
    subst hy
    rw [flip_invol]
    exact ⟨false, hx₀⟩
  | @stepG x₀ _ hx₀ hxy =>
    exact ⟨true, .stepM (.stepG hx₀ hxy) rfl⟩

private lemma altReach_adj_closed {n : ℕ} (G' : SimpleGraph (Vert n))
    (hdeg : ∀ w, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G' w ≤ 1)
    (u : Vert n) (hu : ∀ w, ¬ G'.Adj u w) (x y : Vert n)
    (h : ∃ b, AltReach G' u x b) (hxy : G'.Adj x y) :
    ∃ b, AltReach G' u y b := by
  obtain ⟨b, hb⟩ := h
  cases hb with
  | start => exact (hu y hxy).elim
  | @stepM x₀ _ hx₀ hx =>
    exact ⟨false, .stepG (.stepM hx₀ hx) hxy⟩
  | @stepG x₀ _ hx₀ hx₀x =>
    have hy : y = x₀ := deg_le_one_unique G' hdeg hxy hx₀x.symm
    subst hy
    exact ⟨true, hx₀⟩

private lemma altReach_not_v {n : ℕ} (G' : SimpleGraph (Vert n)) (c : Vert n → Bool)
    (hcM : ∀ x, c (flip x) = !c x)
    (hcG : ∀ x y, G'.Adj x y → c x ≠ c y)
    (u v : Vert n) (huv : u ≠ v) (hv : ∀ w, ¬ G'.Adj v w) (hceq : c u = c v) :
    ¬ ∃ b, AltReach G' u v b := by
  rintro ⟨b, hb⟩
  cases hb with
  | start => exact huv rfl
  | @stepM x _ hx hy =>
    have hcol := altReach_color G' c hcM hcG u v true (.stepM hx hy)
    simp only [↓reduceIte] at hcol
    rw [hceq] at hcol
    cases c v <;> simp at hcol
  | @stepG x _ _ hxv => exact hv x hxv.symm

private lemma exists_two_coloring {n : ℕ} (G : SimpleGraph (Vert n))
    (hdeg : ∀ w, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G w ≤ 1) :
    ∃ c : Vert n → Bool,
      (∀ x, c (flip x) = !c x) ∧
      (∀ x y, G.Adj x y → c x ≠ c y) := by
  classical
  let ecard (H : SimpleGraph (Vert n)) : ℕ :=
    (Finset.univ.filter (fun p : Vert n × Vert n => H.Adj p.1 p.2)).card
  have hmain : ∀ k : ℕ, ∀ H : SimpleGraph (Vert n), ecard H = k →
      (∀ w, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree H w ≤ 1) →
      ∃ c : Vert n → Bool, (∀ x, c (flip x) = !c x) ∧ (∀ x y, H.Adj x y → c x ≠ c y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro H hk hdegH
      by_cases hne : ∃ p : Vert n × Vert n, H.Adj p.1 p.2
      · obtain ⟨⟨u, v⟩, huv⟩ := hne
        let H' : SimpleGraph (Vert n) :=
          { Adj := fun a b => H.Adj a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)
            symm := ⟨by
              intro a b ⟨h, h1, h2⟩
              exact ⟨h.symm, fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩⟩⟩
            loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩ }
        have hlt : ecard H' < k := by
          rw [← hk]
          dsimp only [ecard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp.1
          · intro heq
            have hm : (u, v) ∈ Finset.univ.filter (fun p : Vert n × Vert n => H.Adj p.1 p.2) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact huv
            rw [← heq] at hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact hm.2.1 ⟨rfl, rfl⟩
        have hdegH' : ∀ w,
            OMA.S_independent_transversals_count_at_twice_maximum_degree.degree H' w ≤ 1 :=
          deg_erase_le H u v hdegH
        obtain ⟨c, hcM, hcH'⟩ := ih (ecard H') hlt H' rfl hdegH'
        by_cases hcv : c u ≠ c v
        · refine ⟨c, hcM, ?_⟩
          intro x y hxy
          by_cases h1 : x = u ∧ y = v
          · rcases h1 with ⟨rfl, rfl⟩; exact hcv
          · by_cases h2 : x = v ∧ y = u
            · rcases h2 with ⟨rfl, rfl⟩; exact hcv.symm
            · exact hcH' x y ⟨hxy, h1, h2⟩
        · have hceq : c u = c v := not_not.mp hcv
          have hu_iso : ∀ w, ¬ H'.Adj u w := by
            intro w ⟨huw, h1, _⟩
            exact h1 ⟨rfl, deg_le_one_unique H hdegH huw huv⟩
          have hv_iso : ∀ w, ¬ H'.Adj v w := by
            intro w ⟨hvw, _, h2⟩
            exact h2 ⟨rfl, deg_le_one_unique H hdegH hvw huv.symm⟩
          let C : Vert n → Prop := fun x => ∃ b, AltReach H' u x b
          let c' : Vert n → Bool := fun x => if C x then !c x else c x
          have hCu : C u := ⟨false, .start⟩
          have hCv : ¬ C v := altReach_not_v H' c hcM hcH' u v (H.ne_of_adj huv) hv_iso hceq
          refine ⟨c', ?_, ?_⟩
          · intro x
            have hiff : C (flip x) ↔ C x :=
              ⟨fun h => by
                 have h' := altReach_flip_closed H' u (flip x) h
                 rw [flip_invol] at h'
                 exact h',
               altReach_flip_closed H' u x⟩
            dsimp only [c']
            by_cases hx : C x
            · rw [if_pos (hiff.mpr hx), if_pos hx, hcM x]
            · rw [if_neg (mt hiff.mp hx), if_neg hx, hcM x]
          · intro x y hxy
            by_cases h1 : x = u ∧ y = v
            · rcases h1 with ⟨rfl, rfl⟩
              dsimp only [c']
              rw [if_pos hCu, if_neg hCv, hceq]
              simp
            · by_cases h2 : x = v ∧ y = u
              · rcases h2 with ⟨rfl, rfl⟩
                dsimp only [c']
                rw [if_neg hCv, if_pos hCu, hceq]
                simp
              · have hxy' : H'.Adj x y := ⟨hxy, h1, h2⟩
                have hiff : C x ↔ C y :=
                  ⟨fun h => altReach_adj_closed H' hdegH' u hu_iso x y h hxy',
                   fun h => altReach_adj_closed H' hdegH' u hu_iso y x h hxy'.symm⟩
                have hne := hcH' x y hxy'
                dsimp only [c']
                by_cases hx : C x
                · rw [if_pos hx, if_pos (hiff.mp hx)]
                  cases hcx : c x <;> cases hcy : c y <;> simp_all
                · rw [if_neg hx, if_neg (mt hiff.mpr hx)]
                  exact hne
      · push Not at hne
        refine ⟨fun x => x.2 == 1, ?_, fun x y hxy => (hne (x, y) hxy).elim⟩
        intro ⟨i, x⟩
        fin_cases x <;> rfl
  exact hmain (ecard G) G rfl hdeg

end OMA.P_independent_transversals_count_at_twice_maximum_degree_R1_H1

theorem OMA.solution : OMA.R_independent_transversals_count_at_twice_maximum_degree_R1.H1 := by
  classical
  intro n hn G hdeg _
  obtain ⟨c, hcM, hcG⟩ :=
    OMA.P_independent_transversals_count_at_twice_maximum_degree_R1_H1.exists_two_coloring G hdeg
  let fT : Fin n → Fin 2 := fun i => if c (i, 0) = true then 0 else 1
  let fF : Fin n → Fin 2 := fun i => if c (i, 0) = false then 0 else 1
  have hcolT : ∀ i : Fin n, c (i, fT i) = true := by
    intro i
    dsimp only [fT]
    by_cases h : c (i, 0) = true
    · rw [if_pos h, h]
    · rw [if_neg h]
      have hf : c (i, 1) = !c (i, 0) :=
        hcM (i, 0)
      rw [hf]
      cases h0 : c (i, 0) <;> simp_all
  have hcolF : ∀ i : Fin n, c (i, fF i) = false := by
    intro i
    dsimp only [fF]
    by_cases h : c (i, 0) = false
    · rw [if_pos h, h]
    · rw [if_neg h]
      have hf : c (i, 1) = !c (i, 0) :=
        hcM (i, 0)
      rw [hf]
      cases h0 : c (i, 0) <;> simp_all
  have hne : fT ≠ fF := by
    intro heq
    have hi0 : Fin n := ⟨0, by omega⟩
    have h1 := hcolT hi0
    have h2 := hcolF hi0
    rw [heq] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hmemT : fT ∈ Finset.univ.filter (fun f : Fin n → Fin 2 =>
      ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j _ hadj => ?_⟩
    exact hcG (i, fT i) (j, fT j) hadj (by rw [hcolT i, hcolT j])
  have hmemF : fF ∈ Finset.univ.filter (fun f : Fin n → Fin 2 =>
      ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j _ hadj => ?_⟩
    exact hcG (i, fF i) (j, fF j) hadj (by rw [hcolF i, hcolF j])
  have hsub : ({fT, fF} : Finset (Fin n → Fin 2)) ⊆
      Finset.univ.filter (fun f : Fin n → Fin 2 =>
        ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j)) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hmemT
    · exact hmemF
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  simpa [OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount] using hcard
