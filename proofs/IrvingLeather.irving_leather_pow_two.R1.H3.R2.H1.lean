import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2
import Mathlib

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2.BregmanThree

open Finset Real

private lemma entropy_step {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (T : Finset γ) (hT : T.Nonempty) (B : Finset δ) (f : γ → δ)
    (hf : ∀ x ∈ T, f x ∈ B) :
    (T.card : ℝ) * log (T.card : ℝ) ≤
      (T.card : ℝ) * log (B.card : ℝ) +
        ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) *
          log ((T.filter fun x => f x = b).card : ℝ) := by
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hT
    exact ⟨f x, hf x hx⟩
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hsum_card : ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hf).symm
  have hterm : ∀ b ∈ B,
      ((T.filter fun x => f x = b).card : ℝ) *
        (log (T.card : ℝ) - log (B.card : ℝ) - log ((T.filter fun x => f x = b).card : ℝ)) ≤
      (T.card : ℝ) / (B.card : ℝ) - ((T.filter fun x => f x = b).card : ℝ) := by
    intro b _
    set m : ℕ := (T.filter fun x => f x = b).card
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, zero_mul, sub_zero]
      exact div_nonneg hTpos.le hBpos.le
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hlog := Real.log_le_sub_one_of_pos (div_pos hTpos (mul_pos hBpos hmpos))
      rw [Real.log_div hTpos.ne' (mul_pos hBpos hmpos).ne',
        Real.log_mul hBpos.ne' hmpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hmpos.le
      have hrhs : (m : ℝ) * ((T.card : ℝ) / ((B.card : ℝ) * (m : ℝ)) - 1) =
          (T.card : ℝ) / (B.card : ℝ) - (m : ℝ) := by
        field_simp
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hrhs_eq : ∑ b ∈ B, ((T.card : ℝ) / (B.card : ℝ) - ((T.filter fun x => f x = b).card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_card]
    field_simp
    ring
  rw [hrhs_eq] at hsum
  have hlhs_eq :
      ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) *
        (log (T.card : ℝ) - log (B.card : ℝ) - log ((T.filter fun x => f x = b).card : ℝ)) =
      (T.card : ℝ) * log (T.card : ℝ) - (T.card : ℝ) * log (B.card : ℝ) -
        ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) *
          log ((T.filter fun x => f x = b).card : ℝ) := by
    calc
      ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) *
          (log (T.card : ℝ) - log (B.card : ℝ) - log ((T.filter fun x => f x = b).card : ℝ))
          = ∑ b ∈ B, (((T.filter fun x => f x = b).card : ℝ) * (log (T.card : ℝ) - log (B.card : ℝ)) -
              ((T.filter fun x => f x = b).card : ℝ) * log ((T.filter fun x => f x = b).card : ℝ)) := by
              refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ = (∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ)) * (log (T.card : ℝ) - log (B.card : ℝ)) -
            ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) * log ((T.filter fun x => f x = b).card : ℝ) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (T.card : ℝ) * log (T.card : ℝ) - (T.card : ℝ) * log (B.card : ℝ) -
            ∑ b ∈ B, ((T.filter fun x => f x = b).card : ℝ) * log ((T.filter fun x => f x = b).card : ℝ) := by
              rw [hsum_card]; ring
  linarith

private lemma entropy_chain_fin {n : ℕ}
    (A : Fin n → Finset (Fin n)) (ord : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n) (T : Finset (Equiv.Perm (Fin n))),
      (∀ σ ∈ T, ∀ a, σ a ∈ A a) →
      (∀ σ ∈ T, ∀ τ ∈ T, ∀ a, (ord a).val < n - k → σ a = τ a) →
      (T.card : ℝ) * log (T.card : ℝ) ≤
        ∑ σ ∈ T, ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val),
          log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ T _ hfix
    have hle : T.card ≤ 1 := Finset.card_le_one.mpr fun σ hσ τ hτ => by
      apply Equiv.ext
      intro a
      exact hfix σ hσ τ hτ a (by omega)
    have hfilt : (Finset.univ.filter (fun a : Fin n => n - 0 ≤ (ord a).val)) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hfilt]
    interval_cases h : T.card <;> simp
  | succ k ih =>
    intro hk T hA hfix
    set i : Fin n := ⟨n - (k + 1), by omega⟩
    set a₀ : Fin n := ord.symm i
    have horda₀ : ord a₀ = i := ord.apply_symm_apply i
    have hsplit_set :
        Finset.univ.filter (fun a : Fin n => n - (k + 1) ≤ (ord a).val) =
        insert a₀ (Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases heq : (ord a).val = n - (k + 1)
        · left
          apply ord.injective
          rw [horda₀]
          exact Fin.ext heq
        · right; omega
      · rintro (rfl | h)
        · simp [horda₀, i]
        · omega
    have ha₀_not_mem : a₀ ∉ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, horda₀, i]
      omega
    by_cases hT : T.Nonempty
    · obtain ⟨σ₀, hσ₀⟩ := hT
      let B : Finset (Fin n) := (A a₀).filter fun b => ∀ x, (ord x).val < n - (k + 1) → σ₀ x ≠ b
      have hcard_eq : ∀ σ ∈ T,
          (((A a₀).image σ.symm).filter fun x => ord a₀ ≤ ord x).card = B.card := by
        intro σ hσ
        symm
        refine Finset.card_bij (fun b _ => σ.symm b) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_filter] at hb
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hb.1, rfl⟩, ?_⟩
          rw [horda₀]
          change n - (k + 1) ≤ (ord (σ.symm b)).val
          by_contra hlt
          push Not at hlt
          have hfx := hfix σ hσ σ₀ hσ₀ (σ.symm b) hlt
          have : σ₀ (σ.symm b) = b := by rw [← hfx]; simp
          exact hb.2 (σ.symm b) hlt this
        · intro b₁ _ b₂ _ h; exact σ.symm.injective h
        · intro x hx
          rw [Finset.mem_filter] at hx
          obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hx.1
          refine ⟨b, Finset.mem_filter.mpr ⟨hbA, fun y hy heq => ?_⟩, rfl⟩
          have hyx : y = σ.symm b := by
            apply σ.injective
            rw [hfix σ hσ σ₀ hσ₀ y hy, heq, σ.apply_symm_apply]
          rw [hyx] at hy
          have hidx : n - (k + 1) ≤ (ord (σ.symm b)).val := by
            have := hx.2
            rw [horda₀] at this
            exact this
          omega
      have hfB : ∀ σ ∈ T, σ a₀ ∈ B := by
        intro σ hσ
        refine Finset.mem_filter.mpr ⟨hA σ hσ a₀, fun x hx heq => ?_⟩
        have hfx := hfix σ hσ σ₀ hσ₀ x hx
        have hxa₀ : x = a₀ := σ.injective (hfx.trans heq)
        subst hxa₀
        rw [horda₀] at hx
        exact (lt_irrefl _) hx
      have hstep := entropy_step T ⟨σ₀, hσ₀⟩ B (fun σ => σ a₀) hfB
      have hsum_B : (T.card : ℝ) * log (B.card : ℝ) =
          ∑ σ ∈ T, log ((((A a₀).image σ.symm).filter fun x => ord a₀ ≤ ord x).card : ℝ) := by
        calc
          (T.card : ℝ) * log (B.card : ℝ) = ∑ _σ ∈ T, log (B.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ σ ∈ T, log ((((A a₀).image σ.symm).filter fun x => ord a₀ ≤ ord x).card : ℝ) := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            rw [hcard_eq σ hσ]
      have hpart : T = B.biUnion (fun b => T.filter fun σ => σ a₀ = b) := by
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hσ; exact ⟨σ a₀, hfB σ hσ, hσ, rfl⟩
        · rintro ⟨_, _, hσ, _⟩; exact hσ
      have hpw : (B : Set (Fin n)).PairwiseDisjoint (fun b => T.filter fun σ => σ a₀ = b) := by
        intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.mpr ?_
        intro σ h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      have hih_sum :
          ∑ b ∈ B, ((T.filter fun σ => σ a₀ = b).card : ℝ) *
            log ((T.filter fun σ => σ a₀ = b).card : ℝ) ≤
          ∑ σ ∈ T, ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val),
            log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
        calc
          ∑ b ∈ B, ((T.filter fun σ => σ a₀ = b).card : ℝ) *
              log ((T.filter fun σ => σ a₀ = b).card : ℝ)
              ≤ ∑ b ∈ B, ∑ σ ∈ T.filter (fun σ => σ a₀ = b),
                  ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val),
                    log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
                refine Finset.sum_le_sum fun b _ => ?_
                refine ih (by omega) (T.filter fun σ => σ a₀ = b) ?_ ?_
                · intro σ hσ; exact hA σ (Finset.mem_filter.mp hσ).1
                · intro σ hσ τ hτ a ha
                  by_cases heq : (ord a).val = n - (k + 1)
                  · have haa₀ : a = a₀ := by apply ord.injective; rw [horda₀]; exact Fin.ext heq
                    subst haa₀
                    exact (Finset.mem_filter.mp hσ).2.trans (Finset.mem_filter.mp hτ).2.symm
                  · exact hfix σ (Finset.mem_filter.mp hσ).1 τ (Finset.mem_filter.mp hτ).1 a (by omega)
          _ = ∑ σ ∈ B.biUnion (fun b => T.filter fun σ => σ a₀ = b),
                  ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val),
                    log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
                rw [Finset.sum_biUnion hpw]
          _ = ∑ σ ∈ T, ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val),
                    log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
                rw [← hpart]
      have hcombine :
          ∑ σ ∈ T, ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - (k + 1) ≤ (ord a).val),
            log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) =
          (∑ σ ∈ T, log ((((A a₀).image σ.symm).filter fun x => ord a₀ ≤ ord x).card : ℝ)) +
          ∑ σ ∈ T, ∑ a ∈ Finset.univ.filter (fun a : Fin n => n - k ≤ (ord a).val),
            log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
        rw [hsplit_set, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_insert ha₀_not_mem]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp

private lemma sum_log_after_fixed_perm {n : ℕ} (T : Finset (Fin n)) (ord : Equiv.Perm (Fin n)) :
    ∑ y ∈ T, log ((T.filter fun x => ord y ≤ ord x).card : ℝ) = log (T.card.factorial : ℝ) := by
  have hbij : ∑ y ∈ T, log ((T.filter fun x => ord y ≤ ord x).card : ℝ) =
      ∑ m ∈ Finset.Icc 1 T.card, log (m : ℝ) := by
    refine Finset.sum_bij (fun y _ => (T.filter fun x => ord y ≤ ord x).card) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_Icc]
      refine ⟨Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, le_rfl⟩⟩, ?_⟩
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have hcmp : ord y₁ < ord y₂ ∨ ord y₂ < ord y₁ :=
        lt_or_gt_of_ne (fun h => hne (ord.injective h))
      rcases hcmp with hlt | hlt
      · have hss : T.filter (fun x => ord y₂ ≤ ord x) ⊂ T.filter (fun x => ord y₁ ≤ ord x) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hlt.le.trans hx.2⟩
          · intro heq'
            have : y₁ ∈ T.filter (fun x => ord y₂ ≤ ord x) :=
              heq' ▸ Finset.mem_filter.mpr ⟨hy₁, le_rfl⟩
            exact (not_le_of_gt hlt) (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hss
        omega
      · have hss : T.filter (fun x => ord y₁ ≤ ord x) ⊂ T.filter (fun x => ord y₂ ≤ ord x) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hlt.le.trans hx.2⟩
          · intro heq'
            have : y₂ ∈ T.filter (fun x => ord y₁ ≤ ord x) :=
              heq' ▸ Finset.mem_filter.mpr ⟨hy₂, le_rfl⟩
            exact (not_le_of_gt hlt) (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hss
        omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      -- Since the map is injective from T (size T.card) into Icc 1 T.card (size T.card), it is surjective
      have hmaps : ∀ y ∈ T, (T.filter fun x => ord y ≤ ord x).card ∈ Finset.Icc 1 T.card := by
        intro y hy
        rw [Finset.mem_Icc]
        exact ⟨Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, le_rfl⟩⟩,
          Finset.card_le_card (Finset.filter_subset _ _)⟩
      have hinj : Set.InjOn (fun y => (T.filter fun x => ord y ≤ ord x).card) (T : Set (Fin n)) := by
        intro y₁ hy₁ y₂ hy₂ heq
        by_contra hne
        have hcmp : ord y₁ < ord y₂ ∨ ord y₂ < ord y₁ :=
          lt_or_gt_of_ne (fun h => hne (ord.injective h))
        rcases hcmp with hlt | hlt
        · have hss : T.filter (fun x => ord y₂ ≤ ord x) ⊂ T.filter (fun x => ord y₁ ≤ ord x) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hlt.le.trans hx.2⟩
            · intro heq'
              have : y₁ ∈ T.filter (fun x => ord y₂ ≤ ord x) :=
                heq' ▸ Finset.mem_filter.mpr ⟨hy₁, le_rfl⟩
              exact (not_le_of_gt hlt) (Finset.mem_filter.mp this).2
          have := Finset.card_lt_card hss; dsimp only at heq; omega
        · have hss : T.filter (fun x => ord y₁ ≤ ord x) ⊂ T.filter (fun x => ord y₂ ≤ ord x) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hlt.le.trans hx.2⟩
            · intro heq'
              have : y₂ ∈ T.filter (fun x => ord y₁ ≤ ord x) :=
                heq' ▸ Finset.mem_filter.mpr ⟨hy₂, le_rfl⟩
              exact (not_le_of_gt hlt) (Finset.mem_filter.mp this).2
          have := Finset.card_lt_card hss; dsimp only at heq; omega
      have hcard_eq : (T.image (fun y => (T.filter fun x => ord y ≤ ord x).card)).card =
          (Finset.Icc 1 T.card).card := by
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
        omega
      have himg_eq : T.image (fun y => (T.filter fun x => ord y ≤ ord x).card) = Finset.Icc 1 T.card :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps) hcard_eq.ge
      have hmem : m ∈ T.image (fun y => (T.filter fun x => ord y ≤ ord x).card) := by
        rw [himg_eq]; exact Finset.mem_Icc.mpr hm
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem; exact ⟨y, hy, hy_eq⟩
    · intro _ _; rfl
  rw [hbij]
  have hlog_fac : ∀ r : ℕ, ∑ m ∈ Finset.Icc 1 r, log (m : ℝ) = log (r.factorial : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero r)]
      ring
  exact hlog_fac T.card

private lemma avg_log_after {n : ℕ} (T : Finset (Fin n)) {a : Fin n} (ha : a ∈ T) :
    (T.card : ℝ) * ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord a ≤ ord x).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * log (T.card.factorial : ℝ) := by
  have hsymm : ∀ y ∈ T,
      ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord y ≤ ord x).card : ℝ) =
      ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord a ≤ ord x).card : ℝ) := by
    intro y hy
    let sw : Equiv.Perm (Fin n) := Equiv.swap a y
    refine Finset.sum_bij (fun ord _ => sw.trans ord) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ord₁ _ ord₂ _ h
      apply Equiv.ext
      intro x
      have := congrArg (fun ρ : Equiv.Perm (Fin n) => ρ (sw x)) h
      simpa [sw, Equiv.swap_apply_self] using this
    · intro ord _
      refine ⟨sw.trans ord, Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro x
      simp [sw, Equiv.swap_apply_self]
    · intro ord _
      congr 1
      have hcard_eq :
          (T.filter fun x => ord y ≤ ord x).card =
          (T.filter fun x => (sw.trans ord) a ≤ (sw.trans ord) x).card := by
        refine Finset.card_bij (fun x _ => sw x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨?_, ?_⟩
          · by_cases h1 : x = a
            · subst h1; simpa [sw, Equiv.swap_apply_left] using hy
            · by_cases h2 : x = y
              · subst h2; simpa [sw, Equiv.swap_apply_right] using ha
              · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hx.1
          · simpa [sw, Equiv.swap_apply_left, Equiv.swap_apply_self] using hx.2
        · intro x₁ _ x₂ _ h; exact sw.injective h
        · intro z hz
          rw [Finset.mem_filter] at hz
          refine ⟨sw z, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [sw, Equiv.swap_apply_self]⟩
          · by_cases h1 : z = a
            · subst h1; simpa [sw, Equiv.swap_apply_left] using hy
            · by_cases h2 : z = y
              · subst h2; simpa [sw, Equiv.swap_apply_right] using ha
              · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hz.1
          · simpa [sw, Equiv.swap_apply_left] using hz.2
      exact_mod_cast hcard_eq
  calc
    (T.card : ℝ) * ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord a ≤ ord x).card : ℝ)
        = ∑ _y ∈ T, ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord a ≤ ord x).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ T, ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord y ≤ ord x).card : ℝ) := by
          refine Finset.sum_congr rfl fun y hy => (hsymm y hy).symm
    _ = ∑ ord : Equiv.Perm (Fin n), ∑ y ∈ T, log ((T.filter fun x => ord y ≤ ord x).card : ℝ) :=
          Finset.sum_comm
    _ = ∑ _ord : Equiv.Perm (Fin n), log (T.card.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun ord _ => sum_log_after_fixed_perm T ord
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * log (T.card.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma log_fac_div_le_log_six_div_three {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    log (r.factorial : ℝ) / (r : ℝ) ≤ log 6 / 3 := by
  interval_cases r
  · simp only [Nat.factorial_one, Nat.cast_one, Real.log_one, zero_div]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  · simp only [Nat.factorial_two, Nat.cast_ofNat]
    have h : 3 * log 2 ≤ 2 * log 6 := by
      have : log ((2 : ℝ) ^ 3) ≤ log ((6 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at this
      norm_num at this
      linarith
    linarith
  · have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac]
    norm_num

theorem bregman_three {n : ℕ} (A : Fin n → Finset (Fin n))
    (hcard : ∀ a, (A a).card ≤ 3) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a, σ a ∈ A a).card ^ 3 ≤ 6 ^ n := by
  set S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a, σ a ∈ A a
  by_cases hS : S.Nonempty
  · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hPpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
      exact_mod_cast Fintype.card_pos
    have hstep : ∀ ord : Equiv.Perm (Fin n),
        (S.card : ℝ) * log (S.card : ℝ) ≤
          ∑ σ ∈ S, ∑ a : Fin n,
            log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
      intro ord
      have h := entropy_chain_fin A ord n le_rfl S
        (fun σ hσ => (Finset.mem_filter.mp hσ).2)
        (fun _ _ _ _ _ hx => by omega)
      have hfilt : (Finset.univ.filter fun a : Fin n => n - n ≤ (ord a).val) = Finset.univ := by
        ext a; simp
      rwa [hfilt] at h
    have hsum_pi := Finset.sum_le_sum fun ord (_ : ord ∈ Finset.univ) => hstep ord
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_pi
    have hrhs :
        ∑ ord : Equiv.Perm (Fin n), ∑ σ ∈ S, ∑ a : Fin n,
          log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) =
        ∑ σ ∈ S, ∑ a : Fin n,
          ∑ ord : Equiv.Perm (Fin n),
            log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [hrhs] at hsum_pi
    have hbound :
        ∑ σ ∈ S, ∑ a : Fin n,
          ∑ ord : Equiv.Perm (Fin n),
            log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ) ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((S.card : ℝ) * ((n : ℝ) * (log 6 / 3))) := by
      calc
        ∑ σ ∈ S, ∑ a : Fin n,
            ∑ ord : Equiv.Perm (Fin n),
              log ((((A a).image σ.symm).filter fun x => ord a ≤ ord x).card : ℝ)
            ≤ ∑ _σ ∈ S, ∑ _a : Fin n,
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (log 6 / 3) := by
              refine Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun a _ => ?_
              set T : Finset (Fin n) := (A a).image σ.symm
              have hT_card : T.card = (A a).card :=
                Finset.card_image_of_injective _ σ.symm.injective
              have ha_mem : a ∈ T :=
                Finset.mem_image.mpr ⟨σ a, (Finset.mem_filter.mp hσ).2 a, σ.symm_apply_apply a⟩
              have hT_pos : (0 : ℝ) < T.card := by
                exact_mod_cast Finset.card_pos.mpr ⟨a, ha_mem⟩
              have havg := avg_log_after T ha_mem
              have hval :
                  ∑ ord : Equiv.Perm (Fin n), log ((T.filter fun x => ord a ≤ ord x).card : ℝ) =
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
                    (log (T.card.factorial : ℝ) / (T.card : ℝ)) := by
                field_simp [hT_pos.ne']
                linarith
              rw [hval]
              have hr1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
              have hr3 : T.card ≤ 3 := hT_card ▸ hcard a
              exact mul_le_mul_of_nonneg_left
                (log_fac_div_le_log_six_div_three hr1 hr3) hPpos.le
        _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((S.card : ℝ) * ((n : ℝ) * (log 6 / 3))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    have hlog_le : log (S.card : ℝ) ≤ (n : ℝ) * (log 6 / 3) := by
      have h1 := hsum_pi.trans hbound
      have hPS : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (S.card : ℝ) := mul_pos hPpos hSpos
      exact le_of_mul_le_mul_left (by linarith) hPS
    have hlog_pow : log ((S.card : ℝ) ^ 3) ≤ log ((6 : ℝ) ^ n) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    have hreal : (S.card : ℝ) ^ 3 ≤ (6 : ℝ) ^ n := by
      by_contra hlt
      push Not at hlt
      have hlog_lt := Real.log_lt_log (by positivity) hlt
      linarith
    exact_mod_cast hreal
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

theorem pow_two_le_irvingLeatherCount {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (2 ^ k) ≤ IrvingLeather.irvingLeatherCount k := by
  have hs : ∀ j : ℕ, IrvingLeather.irvingLeatherCount j ^ 2 ≤
      IrvingLeather.irvingLeatherCount (j + 1) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have hp : IrvingLeather.irvingLeatherCount j ^ 4 ≤
          IrvingLeather.irvingLeatherCount (j + 1) ^ 2 := by
        calc
          IrvingLeather.irvingLeatherCount j ^ 4
              = (IrvingLeather.irvingLeatherCount j ^ 2) ^ 2 := by ring
          _ ≤ IrvingLeather.irvingLeatherCount (j + 1) ^ 2 := Nat.pow_le_pow_left ih 2
      change IrvingLeather.irvingLeatherCount (j + 1) ^ 2 ≤
        3 * IrvingLeather.irvingLeatherCount (j + 1) ^ 2 -
          2 * IrvingLeather.irvingLeatherCount j ^ 4
      omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      2 ^ (2 ^ (m + 1 + 3)) = (2 ^ (2 ^ (m + 3))) ^ 2 := by
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ (2 : ℕ) (m + 3), pow_mul]
      _ ≤ IrvingLeather.irvingLeatherCount (m + 3) ^ 2 := Nat.pow_le_pow_left (ih (by omega)) 2
      _ ≤ IrvingLeather.irvingLeatherCount (m + 1 + 3) := by
        rw [show m + 1 + 3 = (m + 3) + 1 by omega]
        exact hs (m + 3)

end OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2.BregmanThree

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2.H1 := by
  intro k hk p hA _hex
  classical
  let A (m : Fin (2 ^ k)) : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter fun w => ∃ μ : StableMarriage.Matching (2 ^ k), StableMarriage.IsStable p μ ∧ μ m = w
  let S : Finset (Equiv.Perm (Fin (2 ^ k))) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (2 ^ k)) => ∀ m, σ m ∈ A m
  have hnum_le_S : StableMarriage.numStableMatchings p ≤ S.card := by
    let map (μ : {μ : StableMarriage.Matching (2 ^ k) // StableMarriage.IsStable p μ}) :
        {σ : Equiv.Perm (Fin (2 ^ k)) // σ ∈ S} :=
      ⟨μ.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun m => Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.val, μ.property, rfl⟩⟩⟩
    have hinj : Function.Injective map := by
      intro a b h
      exact Subtype.ext (congrArg (fun ν : {σ : Equiv.Perm (Fin (2 ^ k)) // σ ∈ S} => ν.val) h)
    calc
      StableMarriage.numStableMatchings p
          ≤ Fintype.card {σ : Equiv.Perm (Fin (2 ^ k)) // σ ∈ S} :=
            Fintype.card_le_of_injective map hinj
      _ = S.card := Fintype.card_coe S
  have hbreg : S.card ^ 3 ≤ 6 ^ (2 ^ k) :=
    OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2.BregmanThree.bregman_three A hA
  have h68 : 6 ^ (2 ^ k) ≤ (2 ^ (2 ^ k)) ^ 3 := by
    rw [← pow_mul, mul_comm (2 ^ k) 3, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 6 ≤ 2 ^ 3) (2 ^ k)
  have hpow_le : 2 ^ (2 ^ k) ≤ IrvingLeather.irvingLeatherCount k :=
    OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2.BregmanThree.pow_two_le_irvingLeatherCount hk
  have hcube : StableMarriage.numStableMatchings p ^ 3 ≤
      IrvingLeather.irvingLeatherCount k ^ 3 :=
    (Nat.pow_le_pow_left hnum_le_S 3).trans
      (hbreg.trans (h68.trans (Nat.pow_le_pow_left hpow_le 3)))
  by_contra hgt
  push Not at hgt
  have := Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0)
  omega
