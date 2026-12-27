import OMAReductions.R_arxiv_2608_17771_R1_H3_R1

-- Proof of OMA.R_arxiv_2608_17771_R1_H3_R1.H2:
-- Beelen-Datta-Ghorpade upper bound (k + 1 = m) via hyperplane slicing and
-- down-set lex-minimality on the q-ary grid.

open Finset MvPolynomial OMA.S_arxiv_2608_17771
open scoped Classical

/-! ### Part 1: 2D Down-set lex-minimality on [0, q-1]^2 -/

private def IsDownSet2 {q : ℕ} (D : Finset (Fin q × Fin q)) : Prop :=
  ∀ p ∈ D, ∀ a b : Fin q, a ≤ p.1 → b ≤ p.2 → (a, b) ∈ D

private def lexInit2 (q N : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter fun p : Fin q × Fin q => p.1.val * q + p.2.val < N

private def upperDiag (q d : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter fun p : Fin q × Fin q => d < p.1.val + p.2.val

private lemma isDownSet2_lexInit2 (q N : ℕ) : IsDownSet2 (lexInit2 q N) := by
  intro p hp a b ha hb
  simp only [lexInit2, mem_filter, mem_univ, true_and] at hp ⊢
  have h1 : a.val * q ≤ p.1.val * q := Nat.mul_le_mul_right q ha
  have h2 : b.val ≤ p.2.val := hb
  omega

private lemma card_lexInit2 (q N : ℕ) (hN : N ≤ q * q) : (lexInit2 q N).card = N := by
  conv_rhs => rw [← Finset.card_range N]
  refine Finset.card_bij (fun p _ => p.1.val * q + p.2.val) ?_ ?_ ?_
  · intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1.val = p₂.1.val := by
      have hp1 := p₁.2.isLt
      have hp2 := p₂.2.isLt
      have hd1 : (p₁.1.val * q + p₁.2.val) / q = p₁.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp1, add_zero]
      have hd2 : (p₂.1.val * q + p₂.2.val) / q = p₂.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp2, add_zero]
      rw [← hd1, ← hd2, heq]
    have h2 : p₁.2.val = p₂.2.val := by
      rw [h1] at heq
      omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro n hn
    have hnq : n < q * q := lt_of_lt_of_le (mem_range.mp hn) hN
    have hqpos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      subst this; omega
    have hdiv : n / q < q := Nat.div_lt_of_lt_mul hnq
    have hmod : n % q < q := Nat.mod_lt n hqpos
    refine ⟨(⟨n / q, hdiv⟩, ⟨n % q, hmod⟩), ?_, ?_⟩
    · simp only [lexInit2, mem_filter, mem_univ, true_and]
      have := Nat.div_add_mod n q
      rw [Nat.mul_comm] at this
      have hn' := mem_range.mp hn
      omega
    · dsimp
      have := Nat.div_add_mod n q
      rw [Nat.mul_comm] at this
      omega

private lemma card_lexInit2_upperDiag_mono (q d N : ℕ) (hq : 2 ≤ q) (hN : N ≤ (q - 1) * (q - 1)) :
    (lexInit2 (q - 1) N ∩ upperDiag (q - 1) d).card ≤ (lexInit2 q N ∩ upperDiag q d).card := by
  let emb : Fin (q - 1) × Fin (q - 1) → Fin q × Fin q := fun p =>
    (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩)
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ h
    exact Prod.ext (Fin.ext (congrArg (fun x : Fin q × Fin q => x.1.val) h))
      (Fin.ext (congrArg (fun x : Fin q × Fin q => x.2.val) h))
  let L1 : Finset (Fin q × Fin q) := (lexInit2 (q - 1) N).image emb
  let L2 : Finset (Fin q × Fin q) := lexInit2 q N
  have hL1_card : (lexInit2 (q - 1) N ∩ upperDiag (q - 1) d).card =
      (L1 ∩ upperDiag q d).card := by
    refine Finset.card_bij (fun p _ => emb p) ?_ (fun _ _ _ _ h => hemb_inj h) ?_
    · intro p hp
      rcases mem_inter.mp hp with ⟨h1, h2⟩
      refine mem_inter.mpr ⟨mem_image.mpr ⟨p, h1, rfl⟩, ?_⟩
      simp only [upperDiag, mem_filter, mem_univ, true_and, emb] at h2 ⊢
      exact h2
    · intro p hp
      rcases mem_inter.mp hp with ⟨h1, h2⟩
      rcases mem_image.mp h1 with ⟨p', hp', rfl⟩
      refine ⟨p', mem_inter.mpr ⟨hp', ?_⟩, rfl⟩
      simp only [upperDiag, mem_filter, mem_univ, true_and, emb] at h2 ⊢
      exact h2
  rw [hL1_card]
  have hsplit1 : (L1 ∩ upperDiag q d).card =
      ((L1 ∩ L2) ∩ upperDiag q d).card + ((L1 \ L2) ∩ upperDiag q d).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_inter, mem_sdiff] at hx1 hx2
      exact hx2.1.2 hx1.1.2
  have hsplit2 : (L2 ∩ upperDiag q d).card =
      ((L1 ∩ L2) ∩ upperDiag q d).card + ((L2 \ L1) ∩ upperDiag q d).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_inter, mem_sdiff] at hx1 hx2
      exact hx2.1.2 hx1.1.1
  rw [hsplit1, hsplit2]
  apply Nat.add_le_add_left
  let k := N / q
  let R := N % q
  let a := N / (q - 1)
  let b := N % (q - 1)
  have hN_q : k * q + R = N := by
    have := Nat.div_add_mod N q; rw [Nat.mul_comm] at this; exact this
  have hN_q1 : a * (q - 1) + b = N := by
    have := Nat.div_add_mod N (q - 1); rw [Nat.mul_comm] at this; exact this
  have hR_lt : R < q := Nat.mod_lt N (by omega)
  have hb_lt : b < q - 1 := Nat.mod_lt N (by omega)
  have hk_le : k ≤ q - 2 := by
    by_contra hgt
    have hk1 : q - 1 ≤ k := by omega
    have h1 : (q - 1) * q ≤ k * q := Nat.mul_le_mul_right q hk1
    have h2 : (q - 1) * (q - 1) < (q - 1) * q :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have ha_ge : k ≤ a := by
    by_contra hlt
    have ha1 : a + 1 ≤ k := by omega
    have h1 : (a + 1) * (q - 1) ≤ k * (q - 1) := Nat.mul_le_mul_right (q - 1) ha1
    have h2 : k * (q - 1) ≤ k * q := Nat.mul_le_mul_left k (by omega)
    have h3 : N < (a + 1) * (q - 1) := by
      have : (a + 1) * (q - 1) = a * (q - 1) + (q - 1) := by ring
      omega
    omega
  have ha_le : a ≤ k + 1 := by
    by_contra hgt
    have ha2 : k + 2 ≤ a := by omega
    have h1 : (k + 2) * (q - 1) ≤ a * (q - 1) := Nat.mul_le_mul_right (q - 1) ha2
    have h2 : (k + 2) * (q - 1) = k * q + q + (q - 2 - k) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega, show k ≤ q - 2 by omega]; ring
    omega
  have hmem_L2_sdiff : ∀ t : Fin k, (⟨t.val, by omega⟩, ⟨q - 1, by omega⟩) ∈ L2 \ L1 := by
    intro t
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · simp only [L2, lexInit2, mem_filter, mem_univ, true_and]
      have h1 : (t.val + 1) * q ≤ k * q := Nat.mul_le_mul_right q t.isLt
      have h2 : (t.val + 1) * q = t.val * q + q := by ring
      omega
    · intro hmem
      rcases mem_image.mp hmem with ⟨p', _, hp'⟩
      have h2 := congrArg (fun x : Fin q × Fin q => x.2.val) hp'
      dsimp [emb] at h2
      have := p'.2.isLt
      omega
  have hmem_L1_iff : ∀ p : Fin q × Fin q, p ∈ L1 ↔
      p.1.val < q - 1 ∧ p.2.val < q - 1 ∧ p.1.val * (q - 1) + p.2.val < N := by
    intro p
    constructor
    · intro hp
      rcases mem_image.mp hp with ⟨p', hp', rfl⟩
      exact ⟨p'.1.isLt, p'.2.isLt, (mem_filter.mp hp').2⟩
    · rintro ⟨h1, h2, h3⟩
      exact mem_image.mpr ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩),
        mem_filter.mpr ⟨mem_univ _, h3⟩, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
  rcases Nat.eq_or_lt_of_le ha_ge with hak | hak_lt
  · have hbkR : b = k + R := by
      have h1 : k * q = k * (q - 1) + k := by zify [show 1 ≤ q by omega]; ring
      rw [← hak] at hN_q1
      omega
    refine Finset.card_le_card_of_injOn
      (fun p => (⟨p.2.val - R, by omega⟩, ⟨q - 1, by omega⟩)) ?_ ?_
    · intro p hp
      rcases mem_inter.mp hp with ⟨hsd, hup⟩
      rcases mem_sdiff.mp hsd with ⟨hp1, hp2⟩
      rw [hmem_L1_iff] at hp1
      simp only [L2, lexInit2, mem_filter, mem_univ, true_and, not_lt] at hp2
      simp only [upperDiag, mem_filter, mem_univ, true_and] at hup
      have hp1_eq : p.1.val = k := by
        have hlt1 : p.1.val ≤ k := by
          by_contra hgt
          have h1 : (k + 1) * (q - 1) ≤ p.1.val * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
          have h2 : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := by ring
          rw [← hak] at hN_q1
          omega
        have hge1 : k ≤ p.1.val := by
          by_contra hlt
          have h1 : (p.1.val + 1) * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
          have h2 : (p.1.val + 1) * q = p.1.val * q + q := by ring
          have := p.2.isLt
          omega
        omega
      have hp2_ge : R ≤ p.2.val := by rw [hp1_eq] at hp2; omega
      have hp2_lt : p.2.val < b := by rw [hp1_eq] at hp1; rw [← hak] at hN_q1; omega
      have hsub_lt : p.2.val - R < k := by omega
      refine mem_inter.mpr ⟨hmem_L2_sdiff ⟨p.2.val - R, hsub_lt⟩, ?_⟩
      simp only [upperDiag, mem_filter, mem_univ, true_and]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.val = k := by
        rcases mem_sdiff.mp (mem_inter.mp hp₁).1 with ⟨hL1, hL2⟩
        rw [hmem_L1_iff] at hL1
        simp only [L2, lexInit2, mem_filter, mem_univ, true_and, not_lt] at hL2
        have hle : p₁.1.val ≤ k := by
          by_contra hgt
          have := Nat.mul_le_mul_right (q - 1) (show k + 1 ≤ p₁.1.val by omega)
          have : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := by ring
          rw [← hak] at hN_q1; omega
        have hge : k ≤ p₁.1.val := by
          by_contra hlt
          have := Nat.mul_le_mul_right q (show p₁.1.val + 1 ≤ k by omega)
          have : (p₁.1.val + 1) * q = p₁.1.val * q + q := by ring
          have := p₁.2.isLt; omega
        omega
      have h2 : p₂.1.val = k := by
        rcases mem_sdiff.mp (mem_inter.mp hp₂).1 with ⟨hL1, hL2⟩
        rw [hmem_L1_iff] at hL1
        simp only [L2, lexInit2, mem_filter, mem_univ, true_and, not_lt] at hL2
        have hle : p₂.1.val ≤ k := by
          by_contra hgt
          have := Nat.mul_le_mul_right (q - 1) (show k + 1 ≤ p₂.1.val by omega)
          have : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := by ring
          rw [← hak] at hN_q1; omega
        have hge : k ≤ p₂.1.val := by
          by_contra hlt
          have := Nat.mul_le_mul_right q (show p₂.1.val + 1 ≤ k by omega)
          have : (p₂.1.val + 1) * q = p₂.1.val * q + q := by ring
          have := p₂.2.isLt; omega
        omega
      have hR1 : R ≤ p₁.2.val := by
        have hL2 := (mem_sdiff.mp (mem_inter.mp hp₁).1).2
        simp only [L2, lexInit2, mem_filter, mem_univ, true_and, not_lt] at hL2
        rw [h1] at hL2; omega
      have hR2 : R ≤ p₂.2.val := by
        have hL2 := (mem_sdiff.mp (mem_inter.mp hp₂).1).2
        simp only [L2, lexInit2, mem_filter, mem_univ, true_and, not_lt] at hL2
        rw [h2] at hL2; omega
      have hval := congrArg (fun x : Fin q × Fin q => x.1.val) heq
      dsimp at hval
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have ha_eq : a = k + 1 := by omega
    have hsum_k : (q - 1 - R) + b = k := by
      have h1 : (k + 1) * (q - 1) = k * q + (q - 1 - k) := by
        zify [show 1 ≤ q by omega, show k ≤ q - 1 by omega]; ring
      rw [ha_eq] at hN_q1
      omega
    have hp_cases : ∀ p ∈ L1 \ L2, (p.1.val = k ∧ R ≤ p.2.val ∧ p.2.val < q - 1) ∨
        (p.1.val = k + 1 ∧ p.2.val < b) := by
      intro p hp
      rcases mem_sdiff.mp hp with ⟨hp1, hp2⟩
      rw [hmem_L1_iff] at hp1
      simp only [L2, lexInit2, mem_filter, mem_univ, true_and, not_lt] at hp2
      have hge : k ≤ p.1.val := by
        by_contra hlt
        have := Nat.mul_le_mul_right q (show p.1.val + 1 ≤ k by omega)
        have : (p.1.val + 1) * q = p.1.val * q + q := by ring
        have := p.2.isLt; omega
      have hle : p.1.val ≤ k + 1 := by
        by_contra hgt
        have := Nat.mul_le_mul_right (q - 1) (show k + 2 ≤ p.1.val by omega)
        have : (k + 2) * (q - 1) = (k + 1) * (q - 1) + (q - 1) := by ring
        rw [ha_eq] at hN_q1; omega
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · left; refine ⟨heq.symm, ?_, hp1.2.1⟩; rw [← heq] at hp2; omega
      · right; have heq1 : p.1.val = k + 1 := by omega
        refine ⟨heq1, ?_⟩; rw [heq1] at hp1; rw [ha_eq] at hN_q1; omega
    let idx : Fin q × Fin q → ℕ := fun p => if p.1.val = k + 1 then p.2.val else b + (p.2.val - R)
    let f2 : Fin q × Fin q → Fin q × Fin q := fun p =>
      if h : idx p < q then (⟨idx p, h⟩, ⟨q - 1, by omega⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩)
    refine Finset.card_le_card_of_injOn f2 ?_ ?_
    · intro p hp
      rcases mem_inter.mp hp with ⟨hsd, hup⟩
      simp only [upperDiag, mem_filter, mem_univ, true_and] at hup
      rcases hp_cases p hsd with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · have hidx : idx p = b + (p.2.val - R) := by simp [idx, h1]
        have hlt : idx p < k := by omega
        have hltq : idx p < q := by omega
        have hf2 : f2 p = (⟨idx p, hltq⟩, ⟨q - 1, by omega⟩) := by simp [f2, hltq]
        rw [hf2]
        refine mem_inter.mpr ⟨hmem_L2_sdiff ⟨idx p, hlt⟩, ?_⟩
        simp only [upperDiag, mem_filter, mem_univ, true_and]
        omega
      · have hidx : idx p = p.2.val := by simp [idx, h1]
        have hlt : idx p < k := by omega
        have hltq : idx p < q := by omega
        have hf2 : f2 p = (⟨idx p, hltq⟩, ⟨q - 1, by omega⟩) := by simp [f2, hltq]
        rw [hf2]
        refine mem_inter.mpr ⟨hmem_L2_sdiff ⟨idx p, hlt⟩, ?_⟩
        simp only [upperDiag, mem_filter, mem_univ, true_and]
        omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hidx_lt : ∀ p ∈ L1 \ L2, idx p < q := by
        intro p hp
        rcases hp_cases p hp with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · simp [idx, h1]; omega
        · simp [idx, h1]
      have hlt1 : idx p₁ < q := hidx_lt p₁ (mem_inter.mp hp₁).1
      have hlt2 : idx p₂ < q := hidx_lt p₂ (mem_inter.mp hp₂).1
      have hval : idx p₁ = idx p₂ := by
        have h := congrArg (fun x : Fin q × Fin q => x.1.val) heq
        simpa [f2, hlt1, hlt2] using h
      rcases hp_cases p₁ (mem_inter.mp hp₁).1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b⟩ <;>
      rcases hp_cases p₂ (mem_inter.mp hp₂).1 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩
      · simp only [idx, h1a, h2a, Nat.left_eq_add, one_ne_zero, ↓reduceIte] at hval
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · simp only [idx, h1a, h2a, ↓reduceIte] at hval
        have : ¬ k = k + 1 := by omega
        simp only [this, ↓reduceIte] at hval
        omega
      · simp only [idx, h1a, h2a, ↓reduceIte] at hval
        have : ¬ k = k + 1 := by omega
        simp only [this, ↓reduceIte] at hval
        omega
      · simp only [idx, h1a, h2a, ↓reduceIte] at hval
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma card_downset2_upperDiag_le_aux (s : ℕ) :
    ∀ q d : ℕ, q + d = s → 1 ≤ q →
      ∀ D : Finset (Fin q × Fin q), IsDownSet2 D →
        (D ∩ upperDiag q d).card ≤ (lexInit2 q D.card ∩ upperDiag q d).card := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro q d hqd hq D hD
    have hD_le : D.card ≤ q * q := by
      calc D.card ≤ (Finset.univ : Finset (Fin q × Fin q)).card := Finset.card_le_univ D
        _ = q * q := by simp
    by_cases hq1 : q = 1
    · subst hq1
      have hDeq : D = lexInit2 1 D.card := by
        by_cases hne : D.Nonempty
        · have hmem : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ D := by
            rcases hne with ⟨p, hp⟩
            exact hD p hp ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.zero_le _) (Nat.zero_le _)
          have hcard : D.card = 1 := by
            have hge : 1 ≤ D.card := Finset.card_pos.mpr hne
            omega
          ext p
          have hp0 : p = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
            Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rw [hp0, hcard]
          simp only [lexInit2, mem_filter, mem_univ, true_and]
          exact ⟨fun _ => by omega, fun _ => hmem⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          ext p; simp [lexInit2]
      rw [← hDeq]
    have hq2 : 2 ≤ q := by omega
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hne : D.Nonempty
      · have h0D : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin q × Fin q) ∈ D := by
          rcases hne with ⟨p, hp⟩
          exact hD p hp ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.zero_le _) (Nat.zero_le _)
        have h0L : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin q × Fin q) ∈ lexInit2 q D.card := by
          simp only [lexInit2, mem_filter, mem_univ, true_and]
          have := Finset.card_pos.mpr hne
          omega
        have hU0 : ∀ S : Finset (Fin q × Fin q),
            ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin q × Fin q) ∈ S →
            (S ∩ upperDiag q 0).card = S.card - 1 := by
          intro S h0S
          have heq : S ∩ upperDiag q 0 = S.erase (⟨0, by omega⟩, ⟨0, by omega⟩) := by
            ext p
            simp only [mem_inter, upperDiag, mem_filter, mem_univ, true_and, mem_erase, ne_eq]
            constructor
            · rintro ⟨hpS, hpos⟩
              refine ⟨?_, hpS⟩
              intro h
              rw [h] at hpos; simp at hpos
            · rintro ⟨hne0, hpS⟩
              refine ⟨hpS, ?_⟩
              by_contra h0
              apply hne0
              exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          rw [heq, Finset.card_erase_of_mem h0S]
        rw [hU0 D h0D, hU0 (lexInit2 q D.card) h0L, card_lexInit2 q D.card hD_le]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne; simp
    have hd1 : 1 ≤ d := by omega
    have hcol0_step : ∀ E : Finset (Fin q × Fin q), IsDownSet2 E → E.card = D.card →
        (⟨0, by omega⟩, ⟨q - 1, by omega⟩) ∈ E →
        (E ∩ upperDiag q d).card ≤ (lexInit2 q D.card ∩ upperDiag q d).card := by
      intro E hE hEcard htop
      have hcol0 : ∀ u : Fin q, (⟨0, by omega⟩, u) ∈ E := fun u =>
        hE _ htop ⟨0, by omega⟩ u le_rfl (by have := u.isLt; change u.val ≤ q - 1; omega)
      let E0 := E.filter fun p => p.1.val = 0
      let Erest := E.filter fun p => 0 < p.1.val
      have hE0_card : E0.card = q := by
        trans (Finset.univ : Finset (Fin q)).card
        · refine Finset.card_bij (fun p _ => p.2) (fun _ _ => mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ heq
            exact Prod.ext (Fin.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)) heq
          · intro u _
            exact ⟨(⟨0, by omega⟩, u), mem_filter.mpr ⟨hcol0 u, rfl⟩, rfl⟩
        · simp
      have hEsplit : E.card = E0.card + Erest.card := by
        have := Finset.card_filter_add_card_filter_not (s := E) (p := fun p : Fin q × Fin q => p.1.val = 0)
        have heq : E.filter (fun p : Fin q × Fin q => ¬ p.1.val = 0) = Erest := by
          ext p; simp only [Erest, mem_filter, Nat.pos_iff_ne_zero]
        rw [← heq]; exact this.symm
      have hq_le_N : q ≤ D.card := by omega
      let E' : Finset (Fin q × Fin q) := Finset.univ.filter fun p =>
        ∃ h : p.1.val + 1 < q, (⟨p.1.val + 1, h⟩, p.2) ∈ E
      have hE'_down : IsDownSet2 E' := by
        intro p hp a b ha hb
        rcases (mem_filter.mp hp).2 with ⟨hlt, hmem⟩
        refine mem_filter.mpr ⟨mem_univ _, ⟨by dsimp; omega, ?_⟩⟩
        exact hE _ hmem ⟨a.val + 1, by omega⟩ b (by change a.val + 1 ≤ p.1.val + 1; omega) hb
      have hE'_card : E'.card = D.card - q := by
        have hbij : E'.card = Erest.card := by
          refine Finset.card_bij
            (fun p hp => (⟨p.1.val + 1, (mem_filter.mp hp).2.1⟩, p.2)) ?_ ?_ ?_
          · intro p hp
            exact mem_filter.mpr ⟨(mem_filter.mp hp).2.2, by dsimp; omega⟩
          · intro p₁ _ p₂ _ heq
            have h1 := congrArg (fun x : Fin q × Fin q => x.1.val) heq
            have h2 := congrArg (fun x : Fin q × Fin q => x.2) heq
            dsimp at h1 h2
            exact Prod.ext (Fin.ext (by omega)) h2
          · intro p hp
            rcases mem_filter.mp hp with ⟨hpE, hppos⟩
            refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_, ?_⟩
            · refine mem_filter.mpr ⟨mem_univ _, ⟨by dsimp; omega, ?_⟩⟩
              convert hpE using 1
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        omega
      have hU_split : ∀ S : Finset (Fin q × Fin q),
          (∀ u : Fin q, (⟨0, by omega⟩, u) ∈ S) →
          let S' : Finset (Fin q × Fin q) := Finset.univ.filter fun p =>
            ∃ h : p.1.val + 1 < q, (⟨p.1.val + 1, h⟩, p.2) ∈ S
          (S ∩ upperDiag q d).card =
            ((Finset.univ : Finset (Fin q)).filter fun u => d < u.val).card +
            (S' ∩ upperDiag q (d - 1)).card := by
        intro S hS0 S'
        have hpart : (S ∩ upperDiag q d).card =
            ((S ∩ upperDiag q d).filter fun p => p.1.val = 0).card +
            ((S ∩ upperDiag q d).filter fun p => 0 < p.1.val).card := by
          have := Finset.card_filter_add_card_filter_not (s := S ∩ upperDiag q d)
            (p := fun p : Fin q × Fin q => p.1.val = 0)
          have heq : (S ∩ upperDiag q d).filter (fun p : Fin q × Fin q => ¬ p.1.val = 0) =
              (S ∩ upperDiag q d).filter fun p => 0 < p.1.val := by
            ext p; simp only [mem_filter, Nat.pos_iff_ne_zero]
          rw [← heq]; exact this.symm
        rw [hpart]
        congr 1
        · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have h1 := (mem_filter.mp hp).2
            have h2 := (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).2).2
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            exact Prod.ext (Fin.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)) heq
          · intro u hu
            refine ⟨(⟨0, by omega⟩, u), ?_, rfl⟩
            refine mem_filter.mpr ⟨mem_inter.mpr ⟨hS0 u, ?_⟩, rfl⟩
            simp only [upperDiag, mem_filter, mem_univ, true_and]
            have := (mem_filter.mp hu).2; omega
        · refine Finset.card_bij
            (fun p hp => (⟨p.1.val - 1, by omega⟩, p.2)) ?_ ?_ ?_
          · intro p hp
            have hpS := (mem_inter.mp (mem_filter.mp hp).1).1
            have hpU := (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).2).2
            have hppos := (mem_filter.mp hp).2
            refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨by dsimp; omega, ?_⟩⟩, ?_⟩
            · convert hpS using 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            · simp only [upperDiag, mem_filter, mem_univ, true_and]; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            have hpos1 := (mem_filter.mp hp₁).2
            have hpos2 := (mem_filter.mp hp₂).2
            have h1 := congrArg (fun x : Fin q × Fin q => x.1.val) heq
            have h2 := congrArg (fun x : Fin q × Fin q => x.2) heq
            dsimp at h1 h2
            exact Prod.ext (Fin.ext (by omega)) h2
          · intro p hp
            rcases mem_inter.mp hp with ⟨hpS', hpU⟩
            rcases (mem_filter.mp hpS').2 with ⟨hlt, hpS⟩
            have hU := (mem_filter.mp hpU).2
            refine ⟨(⟨p.1.val + 1, hlt⟩, p.2), ?_, ?_⟩
            · refine mem_filter.mpr ⟨mem_inter.mpr ⟨hpS, ?_⟩, by dsimp; omega⟩
              simp only [upperDiag, mem_filter, mem_univ, true_and]; omega
            · exact Prod.ext (Fin.ext (by simp)) rfl
      have hL0 : ∀ u : Fin q, (⟨0, by omega⟩, u) ∈ lexInit2 q D.card := by
        intro u
        simp only [lexInit2, mem_filter, mem_univ, true_and, zero_mul, zero_add]
        exact lt_of_lt_of_le u.isLt hq_le_N
      have hL'_eq : (Finset.univ.filter fun p : Fin q × Fin q =>
          ∃ h : p.1.val + 1 < q, (⟨p.1.val + 1, h⟩, p.2) ∈ lexInit2 q D.card) =
          lexInit2 q (D.card - q) := by
        ext p
        simp only [lexInit2, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, hlt⟩
          have : (p.1.val + 1) * q = p.1.val * q + q := by ring
          omega
        · intro hlt
          have h1 : p.1.val + 1 < q := by
            by_contra hge
            have h2 : p.1.val = q - 1 := by have := p.1.isLt; omega
            rw [h2] at hlt
            have h3 : (q - 1) * q + q = q * q := by zify [show 1 ≤ q by omega]; ring
            omega
          refine ⟨h1, ?_⟩
          have : (p.1.val + 1) * q = p.1.val * q + q := by ring
          omega
      rw [hU_split E hcol0, hU_split (lexInit2 q D.card) hL0, hL'_eq]
      apply Nat.add_le_add_left
      rw [← hE'_card]
      exact ih (q + (d - 1)) (by omega) q (d - 1) rfl hq E' hE'_down
    by_cases h1 : (⟨0, by omega⟩, ⟨q - 1, by omega⟩) ∈ D
    · exact hcol0_step D hD rfl h1
    by_cases h2 : (⟨q - 1, by omega⟩, ⟨0, by omega⟩) ∈ D
    · let DT : Finset (Fin q × Fin q) := D.image Prod.swap
      have hDT_down : IsDownSet2 DT := by
        intro p hp a b ha hb
        rcases mem_image.mp hp with ⟨p', hp', rfl⟩
        exact mem_image.mpr ⟨(b, a), hD p' hp' b a hb ha, rfl⟩
      have hDT_card : DT.card = D.card :=
        Finset.card_image_of_injective D Prod.swap_injective
      have hDT_top : (⟨0, by omega⟩, ⟨q - 1, by omega⟩) ∈ DT :=
        mem_image.mpr ⟨(⟨q - 1, by omega⟩, ⟨0, by omega⟩), h2, rfl⟩
      have hDT_U : (DT ∩ upperDiag q d).card = (D ∩ upperDiag q d).card := by
        refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
        · intro p hp
          rcases mem_inter.mp hp with ⟨hDT, hU⟩
          rcases mem_image.mp hDT with ⟨p', hp', rfl⟩
          refine mem_inter.mpr ⟨by simpa using hp', ?_⟩
          simp only [upperDiag, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hU ⊢
          omega
        · intro p hp
          rcases mem_inter.mp hp with ⟨hpD, hU⟩
          refine ⟨p.swap, mem_inter.mpr ⟨mem_image.mpr ⟨p, hpD, rfl⟩, ?_⟩, by simp⟩
          simp only [upperDiag, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hU ⊢
          omega
      rw [← hDT_U]
      exact hcol0_step DT hDT_down hDT_card hDT_top
    · have hlt_both : ∀ p ∈ D, p.1.val < q - 1 ∧ p.2.val < q - 1 := by
        intro p hp
        constructor
        · by_contra hge
          have heq : p.1 = ⟨q - 1, by omega⟩ := Fin.ext (by have := p.1.isLt; dsimp; omega)
          exact h2 (hD p hp ⟨q - 1, by omega⟩ ⟨0, by omega⟩ (le_of_eq heq.symm) (Nat.zero_le _))
        · by_contra hge
          have heq : p.2 = ⟨q - 1, by omega⟩ := Fin.ext (by have := p.2.isLt; dsimp; omega)
          exact h1 (hD p hp ⟨0, by omega⟩ ⟨q - 1, by omega⟩ (Nat.zero_le _) (le_of_eq heq.symm))
      let D' : Finset (Fin (q - 1) × Fin (q - 1)) := Finset.univ.filter fun p =>
        (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩) ∈ D
      have hD'_down : IsDownSet2 D' := by
        intro p hp a b ha hb
        have hmem := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_univ _, hD _ hmem ⟨a.val, by have := a.isLt; omega⟩
          ⟨b.val, by have := b.isLt; omega⟩ ha hb⟩
      have hD'_card : D'.card = D.card := by
        refine Finset.card_bij
          (fun p _ => (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩))
          (fun p hp => (mem_filter.mp hp).2) ?_ ?_
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (Fin.ext (congrArg (fun x : Fin q × Fin q => x.1.val) heq))
            (Fin.ext (congrArg (fun x : Fin q × Fin q => x.2.val) heq))
        · intro p hp
          have ⟨h1', h2'⟩ := hlt_both p hp
          exact ⟨(⟨p.1.val, h1'⟩, ⟨p.2.val, h2'⟩),
            mem_filter.mpr ⟨mem_univ _, by convert hp⟩, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      have hD'_U : (D ∩ upperDiag q d).card = (D' ∩ upperDiag (q - 1) d).card := by
        refine (Finset.card_bij
          (fun p _ => (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩))
          ?_ ?_ ?_).symm
        · intro p hp
          rcases mem_inter.mp hp with ⟨hpD', hpU⟩
          refine mem_inter.mpr ⟨(mem_filter.mp hpD').2, ?_⟩
          simp only [upperDiag, mem_filter, mem_univ, true_and] at hpU ⊢
          exact hpU
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (Fin.ext (congrArg (fun x : Fin q × Fin q => x.1.val) heq))
            (Fin.ext (congrArg (fun x : Fin q × Fin q => x.2.val) heq))
        · intro p hp
          rcases mem_inter.mp hp with ⟨hpD, hpU⟩
          have ⟨h1', h2'⟩ := hlt_both p hpD
          refine ⟨(⟨p.1.val, h1'⟩, ⟨p.2.val, h2'⟩),
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by convert hpD⟩, ?_⟩,
            Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
          simp only [upperDiag, mem_filter, mem_univ, true_and] at hpU ⊢
          exact hpU
      have hN_le : D.card ≤ (q - 1) * (q - 1) := by
        rw [← hD'_card]
        calc D'.card ≤ (Finset.univ : Finset (Fin (q - 1) × Fin (q - 1))).card := Finset.card_le_univ _
          _ = (q - 1) * (q - 1) := by simp
      rw [hD'_U]
      calc (D' ∩ upperDiag (q - 1) d).card
          ≤ (lexInit2 (q - 1) D'.card ∩ upperDiag (q - 1) d).card :=
            ih (q - 1 + d) (by omega) (q - 1) d rfl (by omega) D' hD'_down
        _ = (lexInit2 (q - 1) D.card ∩ upperDiag (q - 1) d).card := by rw [hD'_card]
        _ ≤ (lexInit2 q D.card ∩ upperDiag q d).card :=
            card_lexInit2_upperDiag_mono q d D.card hq2 hN_le

/-! ### Part 2: m-dimensional down-set lex-minimality and T_q superadditivity -/

private def IsDownSet {m q : ℕ} (D : Finset (Fin m → Fin q)) : Prop :=
  ∀ u ∈ D, ∀ v : Fin m → Fin q, (∀ j, v j ≤ u j) → v ∈ D

private def lexVal {m q : ℕ} (u : Fin m → Fin q) : ℕ :=
  ∑ j : Fin m, (u j).val * q ^ (m - 1 - j.val)

private def lexInit (m q N : ℕ) : Finset (Fin m → Fin q) :=
  Finset.univ.filter fun u : Fin m → Fin q => lexVal u < N

private def degSet (m q d : ℕ) : Finset (Fin m → Fin q) :=
  Finset.univ.filter fun u : Fin m → Fin q => (∑ j : Fin m, (u j).val) ≤ d

private lemma lexVal_succ {m q : ℕ} (u : Fin (m + 1) → Fin q) :
    lexVal u = (u 0).val * q ^ m + lexVal (Fin.tail u) := by
  unfold lexVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, add_tsub_cancel_right, Fin.val_succ, Fin.tail]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have : m - (j.val + 1) = m - 1 - j.val := by omega
  rw [this]

private lemma lexVal_lt_pow {m q : ℕ} (u : Fin m → Fin q) : lexVal u < q ^ m := by
  induction m with
  | zero => simp [lexVal]
  | succ m ih =>
    rw [lexVal_succ, pow_succ']
    have h0 := (u 0).isLt
    have htail := ih (Fin.tail u)
    have h1 : ((u 0).val + 1) * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right _ h0
    have h2 : ((u 0).val + 1) * q ^ m = (u 0).val * q ^ m + q ^ m := by ring
    omega

private lemma lexVal_lt_iff {m q : ℕ} (u v : Fin m → Fin q) :
    lexVal u < lexVal v ↔ ∃ j : Fin m, (∀ i : Fin m, i < j → u i = v i) ∧ u j < v j := by
  induction m with
  | zero =>
    simp [lexVal]
  | succ m ih =>
    rw [lexVal_succ u, lexVal_succ v]
    have hu := lexVal_lt_pow (Fin.tail u)
    have hv := lexVal_lt_pow (Fin.tail v)
    constructor
    · intro hlt
      by_cases h0 : u 0 = v 0
      · rw [h0] at hlt
        have htail : lexVal (Fin.tail u) < lexVal (Fin.tail v) := by omega
        rcases (ih (Fin.tail u) (Fin.tail v)).mp htail with ⟨j, hj_eq, hj_lt⟩
        refine ⟨j.succ, fun i hi => ?_, hj_lt⟩
        refine Fin.cases (fun _ => h0) (fun i' hi' => hj_eq i' (Fin.succ_lt_succ_iff.mp hi')) i hi
      · have h0lt : u 0 < v 0 := by
          rcases lt_or_gt_of_ne h0 with h | h
          · exact h
          · have h1 : ((v 0).val + 1) * q ^ m ≤ (u 0).val * q ^ m :=
              Nat.mul_le_mul_right _ h
            have h2 : ((v 0).val + 1) * q ^ m = (v 0).val * q ^ m + q ^ m := by ring
            omega
        exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), h0lt⟩
    · rintro ⟨j, hj_eq, hj_lt⟩
      refine Fin.cases ?_ ?_ j hj_eq hj_lt
      · intro _ h0lt
        have h1 : ((u 0).val + 1) * q ^ m ≤ (v 0).val * q ^ m := Nat.mul_le_mul_right _ h0lt
        have h2 : ((u 0).val + 1) * q ^ m = (u 0).val * q ^ m + q ^ m := by ring
        omega
      · intro j' hj_eq' hj_lt'
        have h0 : u 0 = v 0 := hj_eq' 0 (Fin.succ_pos j')
        rw [h0]
        have htail : lexVal (Fin.tail u) < lexVal (Fin.tail v) :=
          (ih (Fin.tail u) (Fin.tail v)).mpr
            ⟨j', fun i hi => hj_eq' i.succ (Fin.succ_lt_succ_iff.mpr hi), hj_lt'⟩
        omega

private lemma lexVal_injective {m q : ℕ} : Function.Injective (@lexVal m q) := by
  intro u v h
  by_contra hne
  have hex : ∃ j : Fin m, u j ≠ v j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hne_s : (Finset.univ.filter fun j : Fin m => u j ≠ v j).Nonempty := by
    rcases hex with ⟨j, hj⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let j₀ := (Finset.univ.filter fun j : Fin m => u j ≠ v j).min' hne_s
  have hj₀_ne : u j₀ ≠ v j₀ := (mem_filter.mp (min'_mem _ hne_s)).2
  have hj₀_min : ∀ i : Fin m, i < j₀ → u i = v i := by
    intro i hi; by_contra hne_i
    exact not_lt_of_ge (min'_le _ i (mem_filter.mpr ⟨mem_univ i, hne_i⟩)) hi
  rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
  · have := (lexVal_lt_iff u v).mpr ⟨j₀, hj₀_min, hlt⟩; omega
  · have := (lexVal_lt_iff v u).mpr ⟨j₀, fun i hi => (hj₀_min i hi).symm, hgt⟩; omega

private lemma lexVal_mono {m q : ℕ} {u v : Fin m → Fin q} (h : ∀ j, v j ≤ u j) :
    lexVal v ≤ lexVal u :=
  Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j)

private lemma isDownSet_lexInit (m q N : ℕ) : IsDownSet (lexInit m q N) := by
  intro u hu v hv
  simp only [lexInit, mem_filter, mem_univ, true_and] at hu ⊢
  exact lt_of_le_of_lt (lexVal_mono hv) hu

private lemma lexVal_surj {m q : ℕ} (n : ℕ) (hn : n < q ^ m) :
    ∃ u : Fin m → Fin q, lexVal u = n := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    exact ⟨Fin.elim0, by simp [lexVal]⟩
  | succ m ih =>
    have hqpos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      subst this; simp at hn
    have hqm : 0 < q ^ m := pow_pos hqpos m
    have hdiv : n / q ^ m < q := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmod : n % q ^ m < q ^ m := Nat.mod_lt n hqm
    obtain ⟨tail, htail⟩ := ih (n % q ^ m) hmod
    refine ⟨Fin.cons ⟨n / q ^ m, hdiv⟩ tail, ?_⟩
    rw [lexVal_succ, Fin.cons_zero, Fin.tail_cons, htail]
    have := Nat.div_add_mod n (q ^ m)
    rw [Nat.mul_comm] at this
    exact this

private lemma card_lexInit (m q N : ℕ) (hN : N ≤ q ^ m) : (lexInit m q N).card = N := by
  conv_rhs => rw [← Finset.card_range N]
  refine Finset.card_bij (fun u _ => lexVal u) ?_ (fun _ _ _ _ h => lexVal_injective h) ?_
  · intro u hu; exact mem_range.mpr (mem_filter.mp hu).2
  · intro n hn
    obtain ⟨u, hu⟩ := lexVal_surj n (lt_of_lt_of_le (mem_range.mp hn) hN)
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu ▸ mem_range.mp hn⟩, hu⟩

private lemma sum_weight_lexInit_le {m q : ℕ} (w : (Fin m → Fin q) → ℕ)
    (hw : ∀ u v, lexVal u < lexVal v → w u < w v)
    (S : Finset (Fin m → Fin q)) :
    ∑ u ∈ lexInit m q S.card, w u ≤ ∑ u ∈ S, w u ∧
    (S ≠ lexInit m q S.card → ∑ u ∈ lexInit m q S.card, w u < ∑ u ∈ S, w u) := by
  let L := lexInit m q S.card
  have hS_le : S.card ≤ q ^ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m → Fin q)).card := Finset.card_le_univ S
      _ = q ^ m := by simp
  have hLcard : L.card = S.card := card_lexInit m q S.card hS_le
  have hdiff_card : (L \ S).card = (S \ L).card := by
    have h1 := Finset.card_sdiff_add_card_inter L S
    have h2 := Finset.card_sdiff_add_card_inter S L
    rw [Finset.inter_comm] at h2
    omega
  have hsplitL : ∑ u ∈ L, w u = (∑ u ∈ L ∩ S, w u) + ∑ u ∈ L \ S, w u := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hsplitS : ∑ u ∈ S, w u = (∑ u ∈ L ∩ S, w u) + ∑ u ∈ S \ L, w u := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1)]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hlt_pair : ∀ x ∈ L \ S, ∀ y ∈ S \ L, w x < w y := by
    intro x hx y hy
    apply hw
    have hxL : lexVal x < S.card := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hyL : ¬ lexVal y < S.card := by
      intro h; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ y, h⟩)
    omega
  by_cases hempty : (L \ S).Nonempty
  · obtain ⟨x₀, hx₀, hx₀max⟩ := Finset.exists_max_image (L \ S) w hempty
    have hSL_ne : (S \ L).Nonempty := Finset.card_pos.mp (hdiff_card ▸ Finset.card_pos.mpr hempty)
    obtain ⟨y₀, hy₀, hy₀min⟩ := Finset.exists_min_image (S \ L) w hSL_ne
    have hxy : w x₀ < w y₀ := hlt_pair x₀ hx₀ y₀ hy₀
    have hsum1 : ∑ u ∈ L \ S, w u ≤ (L \ S).card * w x₀ := by
      calc ∑ u ∈ L \ S, w u ≤ ∑ _u ∈ L \ S, w x₀ := Finset.sum_le_sum fun u hu => hx₀max u hu
        _ = (L \ S).card * w x₀ := by simp
    have hsum2 : (S \ L).card * w y₀ ≤ ∑ u ∈ S \ L, w u := by
      calc (S \ L).card * w y₀ = ∑ _u ∈ S \ L, w y₀ := by simp
        _ ≤ ∑ u ∈ S \ L, w u := Finset.sum_le_sum fun u hu => hy₀min u hu
    have hmul_lt : (L \ S).card * w x₀ < (S \ L).card * w y₀ := by
      rw [hdiff_card]
      exact Nat.mul_lt_mul_of_pos_left hxy (Finset.card_pos.mpr hSL_ne)
    have hstrict : ∑ u ∈ L, w u < ∑ u ∈ S, w u := by rw [hsplitL, hsplitS]; omega
    exact ⟨le_of_lt hstrict, fun _ => hstrict⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : L ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq : S = L := (Finset.eq_of_subset_of_card_le hsub (le_of_eq hLcard.symm)).symm
    rw [heq]
    exact ⟨le_of_eq (by rw [hLcard]), fun h => absurd (by rw [hLcard]) h⟩

private def sliceAt {m q : ℕ} (i : Fin (m + 1)) (t : Fin q) (D : Finset (Fin (m + 1) → Fin q)) :
    Finset (Fin m → Fin q) :=
  Finset.univ.filter fun u' : Fin m → Fin q => i.insertNth t u' ∈ D

private def compress {m q : ℕ} (i : Fin (m + 1)) (D : Finset (Fin (m + 1) → Fin q)) :
    Finset (Fin (m + 1) → Fin q) :=
  Finset.univ.filter fun u : Fin (m + 1) → Fin q =>
    i.removeNth u ∈ lexInit m q (sliceAt i (u i) D).card

private lemma sliceAt_isDownSet {m q : ℕ} (i : Fin (m + 1)) (t : Fin q)
    {D : Finset (Fin (m + 1) → Fin q)} (hD : IsDownSet D) :
    IsDownSet (sliceAt i t D) := by
  intro u' hu' v' hv'
  refine mem_filter.mpr ⟨mem_univ v', hD (i.insertNth t u') (mem_filter.mp hu').2 (i.insertNth t v') ?_⟩
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [hv' k]

private lemma sliceAt_antitone {m q : ℕ} (i : Fin (m + 1)) {D : Finset (Fin (m + 1) → Fin q)}
    (hD : IsDownSet D) {t₁ t₂ : Fin q} (ht : t₁ ≤ t₂) :
    sliceAt i t₂ D ⊆ sliceAt i t₁ D := by
  intro u' hu'
  refine mem_filter.mpr ⟨mem_univ u', hD (i.insertNth t₂ u') (mem_filter.mp hu').2 (i.insertNth t₁ u') ?_⟩
  intro j
  by_cases hj : j = i
  · subst hj; simpa using ht
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp

private lemma compress_isDownSet {m q : ℕ} (i : Fin (m + 1)) {D : Finset (Fin (m + 1) → Fin q)}
    (hD : IsDownSet D) : IsDownSet (compress i D) := by
  intro u hu v hv
  simp only [compress, mem_filter, mem_univ, true_and] at hu ⊢
  have h1 : (sliceAt i (u i) D).card ≤ (sliceAt i (v i) D).card :=
    Finset.card_le_card (sliceAt_antitone i hD (hv i))
  have h2 : ∀ k : Fin m, i.removeNth v k ≤ i.removeNth u k := fun k => hv (i.succAbove k)
  simp only [lexInit, mem_filter, mem_univ, true_and] at hu ⊢
  exact lt_of_le_of_lt (lexVal_mono h2) (lt_of_lt_of_le hu h1)

private lemma lexVal_insertNth_strictMono {m q : ℕ} (i : Fin (m + 1)) (t : Fin q)
    {u' v' : Fin m → Fin q} (h : lexVal u' < lexVal v') :
    lexVal (i.insertNth t u') < lexVal (i.insertNth t v') := by
  rw [lexVal_lt_iff] at h ⊢
  rcases h with ⟨k, hk_eq, hk_lt⟩
  refine ⟨i.succAbove k, fun j hj => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
      simp only [Fin.insertNth_apply_succAbove]
      exact hk_eq l (Fin.succAbove_lt_succAbove_iff.mp hj)
  · simpa using hk_lt

private lemma sum_over_slices {m q : ℕ} (i : Fin (m + 1)) (D : Finset (Fin (m + 1) → Fin q))
    (f : (Fin (m + 1) → Fin q) → ℕ) :
    ∑ u ∈ D, f u = ∑ t : Fin q, ∑ u' ∈ sliceAt i t D, f (i.insertNth t u') := by
  have hpart : D = Finset.univ.biUnion (fun t : Fin q => D.filter fun u => u i = t) := by
    ext u; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_bij (fun u _ => i.removeNth u) ?_ ?_ ?_ ?_
    · intro u hu
      rcases mem_filter.mp hu with ⟨huD, huit⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rwa [← huit, Fin.insertNth_self_removeNth]
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (mem_filter.mp hu₁).2
      have h2 := (mem_filter.mp hu₂).2
      rw [← Fin.insertNth_self_removeNth i u₁, ← Fin.insertNth_self_removeNth i u₂, h1, h2, heq]
    · intro u' hu'
      refine ⟨i.insertNth t u', mem_filter.mpr ⟨(mem_filter.mp hu').2, by simp⟩, by simp⟩
    · intro u hu
      have huit := (mem_filter.mp hu).2
      rw [← huit, Fin.insertNth_self_removeNth]
  · intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun u h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

private lemma sliceAt_compress {m q : ℕ} (i : Fin (m + 1)) (t : Fin q)
    (D : Finset (Fin (m + 1) → Fin q)) :
    sliceAt i t (compress i D) = lexInit m q (sliceAt i t D).card := by
  ext u'
  rw [sliceAt, mem_filter, and_iff_right (mem_univ _), compress, mem_filter,
    and_iff_right (mem_univ _), Fin.removeNth_insertNth, Fin.insertNth_apply_same]

private lemma compress_card {m q : ℕ} (i : Fin (m + 1)) (D : Finset (Fin (m + 1) → Fin q)) :
    (compress i D).card = D.card := by
  have h1 := sum_over_slices i (compress i D) (fun _ => 1)
  have h2 := sum_over_slices i D (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sliceAt_compress, card_lexInit]
  calc (sliceAt i t D).card ≤ (Finset.univ : Finset (Fin m → Fin q)).card := Finset.card_le_univ _
    _ = q ^ m := by simp

private lemma compress_potential_lt {m q : ℕ} (i : Fin (m + 1)) (D : Finset (Fin (m + 1) → Fin q))
    (hne : compress i D ≠ D) :
    ∑ u ∈ compress i D, lexVal u < ∑ u ∈ D, lexVal u := by
  rw [sum_over_slices i (compress i D) lexVal, sum_over_slices i D lexVal]
  have hex : ∃ t : Fin q, sliceAt i t D ≠ lexInit m q (sliceAt i t D).card := by
    by_contra hall; push Not at hall
    apply hne; ext u
    have h := Finset.ext_iff.mp (hall (u i)) (i.removeNth u)
    simp only [sliceAt, mem_filter, mem_univ, true_and, Fin.insertNth_self_removeNth] at h
    simp only [compress, mem_filter, mem_univ, true_and]
    exact h.symm
  rcases hex with ⟨t₀, ht₀⟩
  refine Finset.sum_lt_sum ?_ ⟨t₀, mem_univ t₀, ?_⟩
  · intro t _
    rw [sliceAt_compress]
    exact (sum_weight_lexInit_le (fun u' => lexVal (i.insertNth t u'))
      (fun u' v' h => lexVal_insertNth_strictMono i t h) (sliceAt i t D)).1
  · rw [sliceAt_compress]
    exact (sum_weight_lexInit_le (fun u' => lexVal (i.insertNth t₀ u'))
      (fun u' v' h => lexVal_insertNth_strictMono i t₀ h) (sliceAt i t₀ D)).2 ht₀

private lemma card_downset_inter_deg_ge :
    ∀ m q d : ℕ, d < q → ∀ D : Finset (Fin m → Fin q), IsDownSet D →
      (lexInit m q D.card ∩ degSet m q d).card ≤ (D ∩ degSet m q d).card := by
  intro m
  induction m with
  | zero =>
    intro q d _ D _
    have hDeq : D = lexInit 0 q D.card := by
      by_cases hne : D.Nonempty
      · have hcard : D.card = 1 := by
          have h1 : 1 ≤ D.card := Finset.card_pos.mpr hne
          have h2 : D.card ≤ (Finset.univ : Finset (Fin 0 → Fin q)).card := Finset.card_le_univ D
          simp at h2; omega
        ext u
        rcases hne with ⟨u₀, hu₀⟩
        have hu : u = u₀ := funext fun j => j.elim0
        rw [hu, hcard]
        exact ⟨fun _ => mem_filter.mpr ⟨mem_univ _, by simp [lexVal]⟩, fun _ => hu₀⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne; ext u; simp [lexInit]
    rw [← hDeq]
  | succ m ih =>
    intro q d hdq D hD
    have hq1 : 1 ≤ q := by omega
    by_cases hm0 : m = 0
    · subst hm0
      have hDeq : D = lexInit 1 q D.card := by
        have hDle : D.card ≤ q := by
          calc D.card ≤ (Finset.univ : Finset (Fin 1 → Fin q)).card := Finset.card_le_univ D
            _ = q := by simp
        ext u
        simp only [lexInit, mem_filter, mem_univ, true_and, lexVal, Fin.sum_univ_one,
          Fin.val_zero, Nat.sub_self, pow_zero, mul_one]
        constructor
        · intro huD
          have hsub : (Finset.univ.filter fun v : Fin 1 → Fin q => (v 0).val ≤ (u 0).val) ⊆ D := by
            intro v hv
            exact hD u huD v (fun j => by rw [Fin.eq_zero j]; exact (mem_filter.mp hv).2)
          have hcard : ((Finset.univ : Finset (Fin 1 → Fin q)).filter fun v => (v 0).val ≤ (u 0).val).card =
              (u 0).val + 1 := by
            conv_rhs => rw [← Finset.card_range ((u 0).val + 1)]
            refine Finset.card_bij (fun v _ => (v 0).val) ?_ ?_ ?_
            · intro v hv; exact mem_range.mpr (by have := (mem_filter.mp hv).2; omega)
            · intro v₁ _ v₂ _ heq; funext j; rw [Fin.eq_zero j]; exact Fin.ext heq
            · intro n hn
              have hnq : n < q := by have := mem_range.mp hn; have := (u 0).isLt; omega
              exact ⟨fun _ => ⟨n, hnq⟩, mem_filter.mpr ⟨mem_univ _, by have := mem_range.mp hn; dsimp; omega⟩, rfl⟩
          have := Finset.card_le_card hsub
          omega
        · intro hlt
          by_contra huD
          have hsub : D ⊆ Finset.univ.filter fun v : Fin 1 → Fin q => (v 0).val < (u 0).val := by
            intro v hv
            refine mem_filter.mpr ⟨mem_univ v, ?_⟩
            by_contra hge
            exact huD (hD v hv u (fun j => by rw [Fin.eq_zero j]; change (u 0).val ≤ (v 0).val; omega))
          have hcard : ((Finset.univ : Finset (Fin 1 → Fin q)).filter fun v => (v 0).val < (u 0).val).card =
              (u 0).val := by
            conv_rhs => rw [← Finset.card_range (u 0).val]
            refine Finset.card_bij (fun v _ => (v 0).val) ?_ ?_ ?_
            · intro v hv; exact mem_range.mpr (mem_filter.mp hv).2
            · intro v₁ _ v₂ _ heq; funext j; rw [Fin.eq_zero j]; exact Fin.ext heq
            · intro n hn
              have hnq : n < q := lt_trans (mem_range.mp hn) (u 0).isLt
              exact ⟨fun _ => ⟨n, hnq⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩
          have := Finset.card_le_card hsub
          omega
      rw [← hDeq]
    by_cases hm1 : m = 1
    · subst hm1
      let e2 : (Fin 2 → Fin q) ≃ (Fin q × Fin q) :=
        { toFun := fun u => (u 0, u 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun u => by funext j; fin_cases j <;> rfl
          right_inv := fun p => by ext <;> rfl }
      let D2 : Finset (Fin q × Fin q) := D.image e2
      have hD2_down : IsDownSet2 D2 := by
        intro p hp a b ha hb
        rcases mem_image.mp hp with ⟨u, hu, rfl⟩
        refine mem_image.mpr ⟨![a, b], hD u hu ![a, b] ?_, by simp [e2]⟩
        intro j; fin_cases j <;> simpa [e2]
      have hD2_card : D2.card = D.card := Finset.card_image_of_injective D e2.injective
      have hU2 := card_downset2_upperDiag_le_aux (q + d) q d rfl hq1 D2 hD2_down
      rw [hD2_card] at hU2
      have hcomp : ∀ S : Finset (Fin 2 → Fin q),
          (S ∩ degSet 2 q d).card + (S.image e2 ∩ upperDiag q d).card = S.card := by
        intro S
        have h1 : (S.image e2 ∩ upperDiag q d).card = (S.filter fun u => d < ∑ j : Fin 2, (u j).val).card := by
          refine (Finset.card_bij (fun u _ => e2 u) ?_ (fun _ _ _ _ h => e2.injective h) ?_).symm
          · intro u hu
            rcases mem_filter.mp hu with ⟨huS, hgt⟩
            refine mem_inter.mpr ⟨mem_image.mpr ⟨u, huS, rfl⟩, ?_⟩
            simp only [upperDiag, mem_filter, mem_univ, true_and, e2, Equiv.coe_fn_mk]
            simpa [Fin.sum_univ_two] using hgt
          · intro p hp
            rcases mem_inter.mp hp with ⟨hpS, hpU⟩
            rcases mem_image.mp hpS with ⟨u, huS, rfl⟩
            refine ⟨u, mem_filter.mpr ⟨huS, ?_⟩, rfl⟩
            simp only [upperDiag, mem_filter, mem_univ, true_and, e2, Equiv.coe_fn_mk] at hpU
            simpa [Fin.sum_univ_two] using hpU
        rw [h1]
        have h2 : S ∩ degSet 2 q d = S.filter fun u => (∑ j : Fin 2, (u j).val) ≤ d := by
          ext u; simp [degSet]
        rw [h2]
        have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun u : Fin 2 → Fin q => (∑ j : Fin 2, (u j).val) ≤ d)
        have h4 : S.filter (fun u : Fin 2 → Fin q => ¬ (∑ j : Fin 2, (u j).val) ≤ d) =
            S.filter fun u => d < ∑ j : Fin 2, (u j).val := by
          ext u; simp only [mem_filter, not_le]
        rw [← h4]; exact h3
      have hLimg : (lexInit 2 q D.card).image e2 = lexInit2 q D.card := by
        ext p
        simp only [mem_image, lexInit, lexInit2, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩
          simpa [e2, lexVal, Fin.sum_univ_two] using hu
        · intro hp
          refine ⟨e2.symm p, ?_, e2.apply_symm_apply p⟩
          simpa [e2, lexVal, Fin.sum_univ_two] using hp
      have hDle : D.card ≤ q ^ 2 := by
        calc D.card ≤ (Finset.univ : Finset (Fin 2 → Fin q)).card := Finset.card_le_univ D
          _ = q ^ 2 := by simp
      have hc1 := hcomp D
      have hc2 := hcomp (lexInit 2 q D.card)
      rw [hLimg, card_lexInit 2 q D.card hDle] at hc2
      dsimp only [D2] at hU2
      change (lexInit 2 q D.card ∩ degSet 2 q d).card ≤ (D ∩ degSet 2 q d).card
      omega
    have hm2 : 2 ≤ m := by omega
    -- General case m + 1 >= 3: strong induction on potential Phi(D) = sum_{u in D} lexVal u
    have hmain : ∀ Φ : ℕ, ∀ E : Finset (Fin (m + 1) → Fin q),
        IsDownSet E → (∑ u ∈ E, lexVal u) = Φ →
        (lexInit (m + 1) q E.card ∩ degSet (m + 1) q d).card ≤ (E ∩ degSet (m + 1) q d).card := by
      intro Φ
      induction Φ using Nat.strong_induction_on with
      | h Φ ihΦ =>
        intro E hE hΦ
        by_cases hlex : E = lexInit (m + 1) q E.card
        · rw [← hlex]
        by_cases hcomp : ∃ i : Fin (m + 1), compress i E ≠ E
        · rcases hcomp with ⟨i, hi⟩
          have hpot : ∑ u ∈ compress i E, lexVal u < Φ := hΦ ▸ compress_potential_lt i E hi
          have hstep := ihΦ _ hpot (compress i E) (compress_isDownSet i hE) rfl
          rw [compress_card i E] at hstep
          refine hstep.trans ?_
          have hdeg_sum : ∀ S : Finset (Fin (m + 1) → Fin q),
              (S ∩ degSet (m + 1) q d).card =
                ∑ t : Fin q, if t.val ≤ d then (sliceAt i t S ∩ degSet m q (d - t.val)).card else 0 := by
            intro S
            have h1 := sum_over_slices i S (fun u => if (∑ j : Fin (m + 1), (u j).val) ≤ d then 1 else 0)
            have hlhs : (S ∩ degSet (m + 1) q d).card =
                ∑ u ∈ S, if (∑ j : Fin (m + 1), (u j).val) ≤ d then 1 else 0 := by
              rw [Finset.sum_boole]
              congr 1; ext u; simp [degSet]
            rw [hlhs, h1]
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs with ht
            · rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext u'
              simp only [mem_filter, mem_inter, degSet, mem_univ, true_and]
              have hsum : ∑ j : Fin (m + 1), (i.insertNth (α := fun _ => Fin q) t u' j).val =
                  t.val + ∑ k : Fin m, (u' k).val := by
                rw [Fin.sum_univ_succAbove (fun j => (i.insertNth (α := fun _ => Fin q) t u' j).val) i]
                simp
              rw [hsum]
              exact and_congr_right fun _ => by omega
            · refine Finset.sum_eq_zero fun u' _ => ?_
              have hsum : ∑ j : Fin (m + 1), (i.insertNth (α := fun _ => Fin q) t u' j).val =
                  t.val + ∑ k : Fin m, (u' k).val := by
                rw [Fin.sum_univ_succAbove (fun j => (i.insertNth (α := fun _ => Fin q) t u' j).val) i]
                simp
              have hgt : ¬ (∑ j : Fin (m + 1), (i.insertNth (α := fun _ => Fin q) t u' j).val) ≤ d := by
                omega
              rw [if_neg hgt]
          rw [hdeg_sum (compress i E), hdeg_sum E]
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with ht
          · rw [sliceAt_compress]
            exact ih q (d - t.val) (by omega) (sliceAt i t E) (sliceAt_isDownSet i t hE)
          · exact le_rfl
        · push Not at hcomp
          -- E is fully compressed and E != lexInit (m+1) q E.card
          have hE_lt : E.card < q ^ (m + 1) := by
            by_contra hge
            have hle : E.card ≤ q ^ (m + 1) := by
              calc E.card ≤ (Finset.univ : Finset (Fin (m + 1) → Fin q)).card := Finset.card_le_univ E
                _ = q ^ (m + 1) := by simp
            have heq : E = Finset.univ := Finset.eq_univ_of_card E (by simp; omega)
            apply hlex; rw [heq]; ext u; simp [lexInit, lexVal_lt_pow]
          have hE_ne : E.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hlex; rw [hempty]; ext u; simp [lexInit]
          have hEc_ne : (Finset.univ \ E).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (subset_univ E)]
            simp; omega
          obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image (Finset.univ \ E) lexVal hEc_ne
          obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image E lexVal hE_ne
          have hu_notE : u ∉ E := (mem_sdiff.mp hu_mem).2
          have huv_lt : lexVal u < lexVal v := by
            by_contra hge
            have hvu : lexVal v < lexVal u :=
              lt_of_le_of_ne (not_lt.mp hge) (fun h => hu_notE (lexVal_injective h ▸ hv_mem))
            apply hlex
            have hsub : E ⊆ lexInit (m + 1) q E.card := by
              intro w hw
              refine mem_filter.mpr ⟨mem_univ w, ?_⟩
              have hw_lt : lexVal w < lexVal u := lt_of_le_of_lt (hv_max w hw) hvu
              have hcard_le : (lexInit (m + 1) q (lexVal u)).card ≤ E.card := by
                apply Finset.card_le_card
                intro x hx
                by_contra hxE
                have := hu_min x (mem_sdiff.mpr ⟨mem_univ x, hxE⟩)
                have hxlt := (mem_filter.mp hx).2
                omega
              rw [card_lexInit (m + 1) q (lexVal u) (le_of_lt (lexVal_lt_pow u))] at hcard_le
              omega
            exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (card_lexInit _ _ _ (le_of_lt hE_lt)))
          have hcomp_iff : ∀ i : Fin (m + 1), ∀ x y : Fin (m + 1) → Fin q,
              x i = y i → lexVal x < lexVal y → y ∈ E → x ∈ E := by
            intro i x y hxy hlt hyE
            have hci := hcomp i
            rw [← hci] at hyE ⊢
            simp only [compress, mem_filter, mem_univ, true_and, lexInit] at hyE ⊢
            rw [hxy]
            have hrem : lexVal (i.removeNth x) < lexVal (i.removeNth y) := by
              by_contra hge
              rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
              · have := lexVal_insertNth_strictMono i (y i) hgt
                rw [Fin.insertNth_self_removeNth, ← hxy, Fin.insertNth_self_removeNth] at this
                omega
              · have hxy_eq : x = y := by
                  rw [← Fin.insertNth_self_removeNth i x, ← Fin.insertNth_self_removeNth i y,
                    hxy, lexVal_injective heq]
                rw [hxy_eq] at hlt; exact lt_irrefl _ hlt
            exact lt_trans hrem hyE
          have hu0_lt_v0 : u 0 < v 0 := by
            rcases lt_trichotomy (u 0) (v 0) with hlt | heq | hgt
            · exact hlt
            · exact absurd (hcomp_iff 0 u v heq huv_lt hv_mem) hu_notE
            · have := (lexVal_lt_iff v u).mpr ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), hgt⟩
              omega
          let ilast : Fin (m + 1) := ⟨m, by omega⟩
          have hvlast_lt_ulast : v ilast < u ilast := by
            by_contra hge
            have hle : u ilast ≤ v ilast := not_lt.mp hge
            let w : Fin (m + 1) → Fin q := Function.update v ilast (u ilast)
            have hwE : w ∈ E := hE v hv_mem w (fun j => by
              by_cases hj : j = ilast
              · subst hj; simpa [w] using hle
              · simp [w, hj])
            have huw_lt : lexVal u < lexVal w := by
              rw [lexVal_lt_iff]
              refine ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
              have h0ne : (0 : Fin (m + 1)) ≠ ilast := by
                intro h; have := congrArg Fin.val h; dsimp [ilast] at this; omega
              simpa [w, h0ne] using hu0_lt_v0
            exact hu_notE (hcomp_iff ilast u w (by simp [w]) huw_lt hwE)
          let y : Fin (m + 1) → Fin q := fun j =>
            if j = 0 then u 0 else if j = ilast then v ilast else ⟨q - 1, by omega⟩
          have hyE : y ∈ E := by
            apply hcomp_iff ilast y v (by
              have hne : ilast ≠ (0 : Fin (m + 1)) := by
                intro h; have := congrArg Fin.val h; dsimp [ilast] at this; omega
              simp [y, hne]) _ hv_mem
            rw [lexVal_lt_iff]
            exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa [y] using hu0_lt_v0⟩
          have hyu_lt : lexVal y < lexVal u := by
            by_contra hge
            rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
            · exact hu_notE (hcomp_iff 0 u y (by simp [y]) hlt hyE)
            · exact hu_notE (lexVal_injective heq ▸ hyE)
          have hu1_eq : (u ⟨1, by omega⟩).val = q - 1 := by
            rcases (lexVal_lt_iff y u).mp hyu_lt with ⟨j₀, hj₀_eq, hj₀_lt⟩
            have hj₀_ne0 : j₀ ≠ 0 := by
              intro h; subst h; simp [y] at hj₀_lt
            have h1_le : (⟨1, by omega⟩ : Fin (m + 1)) ≤ j₀ := by
              change 1 ≤ j₀.val
              have : j₀.val ≠ 0 := fun h => hj₀_ne0 (Fin.ext h)
              omega
            have h1_ne0 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h1_nelast : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ilast := by
              intro h; have := congrArg Fin.val h; dsimp [ilast] at this; omega
            have hy1 : (y ⟨1, by omega⟩).val = q - 1 := by simp [y, h1_ne0, h1_nelast]
            rcases lt_or_eq_of_le h1_le with hlt | heq
            · have := congrArg Fin.val (hj₀_eq ⟨1, by omega⟩ hlt)
              omega
            · rw [← heq] at hj₀_lt
              have := (u ⟨1, by omega⟩).isLt
              change (y ⟨1, by omega⟩).val < (u ⟨1, by omega⟩).val at hj₀_lt
              omega
          have hu_not_deg : u ∉ degSet (m + 1) q d := by
            simp only [degSet, mem_filter, mem_univ, true_and, not_le]
            have hne1l : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ilast := by
              intro h; have := congrArg Fin.val h; dsimp [ilast] at this; omega
            have hpair : (u ⟨1, by omega⟩).val + (u ilast).val ≤ ∑ j : Fin (m + 1), (u j).val := by
              have hsub : ({⟨1, by omega⟩, ilast} : Finset (Fin (m + 1))) ⊆ Finset.univ := subset_univ _
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (m + 1) => (u j).val)
                hsub (fun _ _ _ => Nat.zero_le _)
              rwa [Finset.sum_pair hne1l] at this
            have hulast_pos : 1 ≤ (u ilast).val := by
              change (v ilast).val < (u ilast).val at hvlast_lt_ulast; omega
            omega
          let E' : Finset (Fin (m + 1) → Fin q) := insert u (E.erase v)
          have hu_not_erase : u ∉ E.erase v := fun h => hu_notE (mem_of_mem_erase h)
          have hE'_card : E'.card = E.card := by
            rw [Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem hv_mem]
            have := Finset.card_pos.mpr hE_ne; omega
          have hE'_down : IsDownSet E' := by
            intro x hx w hw
            rcases mem_insert.mp hx with hxu | hxE
            · rw [hxu] at hw
              by_cases hwu : w = u
              · rw [hwu]; exact mem_insert_self u _
              · have hlt : lexVal w < lexVal u :=
                  lt_of_le_of_ne (lexVal_mono hw) (fun h => hwu (lexVal_injective h))
                have hwE : w ∈ E := by
                  by_contra hwNot
                  have := hu_min w (mem_sdiff.mpr ⟨mem_univ w, hwNot⟩)
                  omega
                have hw_nev : w ≠ v := fun h => by rw [h] at hlt; omega
                exact mem_insert_of_mem (mem_erase.mpr ⟨hw_nev, hwE⟩)
            · have hwE : w ∈ E := hE x (mem_of_mem_erase hxE) w hw
              have hw_nev : w ≠ v := by
                intro h; rw [h] at hw
                have hx_lt : lexVal x < lexVal v :=
                  lt_of_le_of_ne (hv_max x (mem_of_mem_erase hxE))
                    (fun h => (mem_erase.mp hxE).1 (lexVal_injective h))
                have := lexVal_mono hw; omega
              exact mem_insert_of_mem (mem_erase.mpr ⟨hw_nev, hwE⟩)
          have hE'_pot : ∑ x ∈ E', lexVal x < Φ := by
            rw [Finset.sum_insert hu_not_erase]
            have hvsum := Finset.add_sum_erase E lexVal hv_mem
            omega
          have hE'_deg : (E' ∩ degSet (m + 1) q d).card ≤ (E ∩ degSet (m + 1) q d).card := by
            apply Finset.card_le_card
            intro x hx
            rcases mem_inter.mp hx with ⟨hxE', hxdeg⟩
            rcases mem_insert.mp hxE' with rfl | hxE
            · exact absurd hxdeg hu_not_deg
            · exact mem_inter.mpr ⟨mem_of_mem_erase hxE, hxdeg⟩
          have hstep := ihΦ _ hE'_pot E' hE'_down rfl
          rw [hE'_card] at hstep
          exact hstep.trans hE'_deg
    exact hmain (∑ u ∈ D, lexVal u) D hD rfl

private def Tq (m q d N : ℕ) : ℕ :=
  ((degSet m q d).filter fun u : Fin m → Fin q => N ≤ lexVal u).card

private lemma Tq_antitone {m q d N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    Tq m q d N₂ ≤ Tq m q d N₁ :=
  Finset.card_le_card fun _ hu =>
    mem_filter.mpr ⟨(mem_filter.mp hu).1, le_trans h (mem_filter.mp hu).2⟩

private lemma sum_Tq_le {m q d : ℕ} (hdq : d < q) (M : Fin q → ℕ)
    (hanti : ∀ i j : Fin q, i ≤ j → M j ≤ M i) (hle : ∀ j : Fin q, M j ≤ q ^ m) :
    ∑ i : Fin (d + 1), Tq m q (d - i.val) (M ⟨i.val, by omega⟩) ≤
      Tq (m + 1) q d (∑ j : Fin q, M j) := by
  let D : Finset (Fin (m + 1) → Fin q) :=
    Finset.univ.filter fun u => lexVal (Fin.tail u) < M (u 0)
  have hD_down : IsDownSet D := by
    intro u hu v hv
    simp only [D, mem_filter, mem_univ, true_and] at hu ⊢
    have h1 : lexVal (Fin.tail v) ≤ lexVal (Fin.tail u) :=
      lexVal_mono fun k => hv k.succ
    have h2 : M (u 0) ≤ M (v 0) := hanti (v 0) (u 0) (hv 0)
    omega
  have hcons : ∀ (t : Fin q) (u' : Fin m → Fin q),
      (0 : Fin (m + 1)).insertNth (α := fun _ => Fin q) t u' = Fin.cons t u' := by
    intro t u'; funext j
    refine Fin.cases (by simp) (fun k => by simp) j
  have hD_card : D.card = ∑ j : Fin q, M j := by
    have hsum := sum_over_slices (0 : Fin (m + 1)) D (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hslice : sliceAt (0 : Fin (m + 1)) t D = lexInit m q (M t) := by
      ext u'
      simp only [sliceAt, D, lexInit, mem_filter, mem_univ, true_and, hcons,
        Fin.cons_zero, Fin.tail_cons]
    rw [hslice, card_lexInit m q (M t) (hle t)]
  have hmain := card_downset_inter_deg_ge (m + 1) q d hdq D hD_down
  rw [hD_card] at hmain
  have hcomp : ∀ S : Finset (Fin (m + 1) → Fin q),
      (S ∩ degSet (m + 1) q d).card + (degSet (m + 1) q d \ S).card =
        (degSet (m + 1) q d).card := by
    intro S
    rw [Finset.inter_comm]
    have := Finset.card_sdiff_add_card_inter (degSet (m + 1) q d) S
    omega
  have hdiff_le : (degSet (m + 1) q d \ D).card ≤
      (degSet (m + 1) q d \ lexInit (m + 1) q (∑ j : Fin q, M j)).card := by
    have h1 := hcomp D
    have h2 := hcomp (lexInit (m + 1) q (∑ j : Fin q, M j))
    omega
  have hrhs : (degSet (m + 1) q d \ lexInit (m + 1) q (∑ j : Fin q, M j)).card =
      Tq (m + 1) q d (∑ j : Fin q, M j) := by
    unfold Tq; congr 1; ext u
    simp only [mem_sdiff, lexInit, mem_filter, mem_univ, true_and, not_lt]
  have hlhs : (degSet (m + 1) q d \ D).card =
      ∑ i : Fin (d + 1), Tq m q (d - i.val) (M ⟨i.val, by omega⟩) := by
    have hsum := sum_over_slices (0 : Fin (m + 1)) (degSet (m + 1) q d \ D) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [hsum]
    have hsplit : ∑ t : Fin q, (sliceAt (0 : Fin (m + 1)) t (degSet (m + 1) q d \ D)).card =
        ∑ t ∈ (Finset.univ : Finset (Fin q)).filter (fun t => t.val ≤ d),
          (sliceAt (0 : Fin (m + 1)) t (degSet (m + 1) q d \ D)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin q => t.val ≤ d)]
      have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin q => ¬ t.val ≤ d),
          (sliceAt (0 : Fin (m + 1)) t (degSet (m + 1) q d \ D)).card = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        unfold sliceAt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u' _ hmem
        have hdeg := (mem_filter.mp (mem_sdiff.mp hmem).1).2
        rw [hcons, Fin.sum_univ_succ] at hdeg
        simp only [Fin.cons_zero, Fin.cons_succ] at hdeg
        have := (mem_filter.mp ht).2
        omega
      rw [hzero, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin q))
      (fun i _ => mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin q → ℕ) h))
      (fun t ht => ⟨⟨t.val, by have := (mem_filter.mp ht).2; omega⟩, mem_univ _, Fin.ext rfl⟩)
      (fun i _ => ?_)
    unfold Tq; congr 1; ext u'
    simp only [sliceAt, D, degSet, mem_sdiff, mem_filter, mem_univ, true_and, not_lt,
      hcons, Fin.cons_zero, Fin.tail_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [← hlhs, ← hrhs]
  exact hdiff_le

/-! ### Part 3: Hyperplane slicing on MvPolynomial -/

private lemma totalDegree_X_sub_C_mul {K : Type} [Field K] {m : ℕ} (c : K)
    (h : MvPolynomial (Fin (m + 1)) K) (hh : h ≠ 0) :
    ((MvPolynomial.X 0 - MvPolynomial.C c) * h).totalDegree = h.totalDegree + 1 := by
  have hle : ((MvPolynomial.X 0 - MvPolynomial.C c) * h).totalDegree ≤ h.totalDegree + 1 := by
    calc ((MvPolynomial.X 0 - MvPolynomial.C c) * h).totalDegree
        ≤ (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin (m + 1)) K).totalDegree + h.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + h.totalDegree := by
          apply Nat.add_le_add_right
          calc (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin (m + 1)) K).totalDegree
              ≤ max (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) K).totalDegree
                  (MvPolynomial.C c : MvPolynomial (Fin (m + 1)) K).totalDegree :=
                MvPolynomial.totalDegree_sub _ _
            _ ≤ max 1 0 := max_le_max (le_of_eq (MvPolynomial.totalDegree_X 0))
                (by simp [MvPolynomial.totalDegree_C])
            _ = 1 := by simp
      _ = h.totalDegree + 1 := Nat.add_comm 1 _
  have hge : h.totalDegree + 1 ≤ ((MvPolynomial.X 0 - MvPolynomial.C c) * h).totalDegree := by
    have hne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh
    obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image h.support (fun s => s.sum fun _ e => e) hne
    have hdeg_u : (u.sum fun _ e => e) = h.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact le_antisymm
        (Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ e => e) hu_mem)
        (Finset.sup_le hu_max)
    let u' : Fin (m + 1) →₀ ℕ := u + Finsupp.single 0 1
    have hu'_deg : (u'.sum fun _ e => e) = h.totalDegree + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hdeg_u]
      simp
    have hu'_not_supp : u' ∉ h.support := by
      intro hmem
      have h1 := hu_max u' hmem
      omega
    have hcoeff_u' : MvPolynomial.coeff u' ((MvPolynomial.X 0 - MvPolynomial.C c) * h) ≠ 0 := by
      have hrew : (MvPolynomial.X 0 - MvPolynomial.C c) * h =
          h * MvPolynomial.X 0 - MvPolynomial.C c * h := by ring
      rw [hrew, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']
      have h0mem : (0 : Fin (m + 1)) ∈ u'.support := by
        rw [Finsupp.mem_support_iff]
        simp [u']
      have hsub : u' - Finsupp.single 0 1 = u := add_tsub_cancel_right u (Finsupp.single 0 1)
      have hzero : MvPolynomial.coeff u' h = 0 := MvPolynomial.notMem_support_iff.mp hu'_not_supp
      rw [if_pos h0mem, hsub, hzero, mul_zero, sub_zero]
      exact MvPolynomial.mem_support_iff.mp hu_mem
    have hu'_supp : u' ∈ ((MvPolynomial.X 0 - MvPolynomial.C c) * h).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff_u'
    rw [← hu'_deg]
    exact Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ e => e) hu'_supp
  exact le_antisymm hle hge

private lemma totalDegree_prod_X_sub_C_mul {K : Type} [Field K] {m : ℕ}
    (c : ℕ → K) (n : ℕ) (h : MvPolynomial (Fin (m + 1)) K) (hh : h ≠ 0) :
    ((∏ l ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C (c l))) * h).totalDegree =
      h.totalDegree + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm _ (MvPolynomial.X 0 - MvPolynomial.C (c n)), mul_assoc]
    have hne : (∏ l ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C (c l))) * h ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => ?_) hh
      intro h0
      have := congrArg (MvPolynomial.eval (fun _ => c l + 1)) h0
      simp at this
    rw [totalDegree_X_sub_C_mul (c n) _ hne, ih]
    omega

private noncomputable def evalX0 {K : Type} [Field K] {m : ℕ} (c : K) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C c) MvPolynomial.X)

private lemma eval_evalX0 {K : Type} [Field K] {m : ℕ} (c : K) (x' : Fin m → K)
    (p : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial.eval x' (evalX0 c p) = MvPolynomial.eval (Fin.cons c x') p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalX0]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [MvPolynomial.eval_X, evalX0, MvPolynomial.aeval_X]
    refine Fin.cases (by simp) (fun k => by simp) j

private lemma totalDegree_evalX0_le {K : Type} [Field K] {m : ℕ} (c : K)
    (p : MvPolynomial (Fin (m + 1)) K) :
    (evalX0 c p).totalDegree ≤ p.totalDegree := by
  have h1 : evalX0 c p = ∑ u ∈ p.support, MvPolynomial.C (MvPolynomial.coeff u p) *
      (MvPolynomial.C (c ^ u 0) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin m => u k.succ)) 1) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp only [evalX0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_pow]
    congr 1
    simp only [MvPolynomial.monomial_eq, map_one, one_mul]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.equivFunOnFinite]
  change (evalX0 c p).support.sup (fun s => s.sum fun _ e => e) ≤ p.totalDegree
  refine Finset.sup_le fun s hs => ?_
  have hcoeff : MvPolynomial.coeff s (evalX0 c p) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [h1, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial] at hterm
  split_ifs at hterm with heq
  · have hdeg_u : (u.sum fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun t : Fin (m + 1) →₀ ℕ => t.sum fun _ e => e) hu
    have hdeg_s : (∑ k : Fin m, s k) = ∑ k : Fin m, u k.succ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrArg (fun f : Fin m →₀ ℕ => f k) heq
      simpa [Finsupp.equivFunOnFinite] using this.symm
    have hsum_u : (u.sum fun _ e => e) = u 0 + ∑ k : Fin m, u k.succ := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
    have hsum_s : (s.sum fun _ e => e) = ∑ k : Fin m, s k :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    omega
  · simp at hterm

private lemma evalX0_eq_zero_iff_dvd {K : Type} [Field K] {m : ℕ} (c : K)
    (h : MvPolynomial (Fin (m + 1)) K) :
    evalX0 c h = 0 ↔ (MvPolynomial.X 0 - MvPolynomial.C c) ∣ h := by
  let e := MvPolynomial.finSuccEquiv K m
  have heX0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have heXs : ∀ k : Fin m, e (MvPolynomial.X k.succ) = Polynomial.C (MvPolynomial.X k) :=
    fun k => MvPolynomial.finSuccEquiv_X_succ (j := k)
  have heC : ∀ a : K, e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := fun a => by
    simpa [e, MvPolynomial.algebraMap_eq] using e.commutes a
  have heval : ∀ p : MvPolynomial (Fin (m + 1)) K,
      evalX0 c p = (e p).eval (MvPolynomial.C c) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [evalX0, heC]
    | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      congr 1
      refine Fin.cases ?_ ?_ j
      · simp [evalX0, heX0]
      · intro k; simp [evalX0, heXs]
  rw [heval h, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨e.symm q, ?_⟩
    apply e.injective
    rw [map_mul, map_sub, e.apply_symm_apply, heX0, heC, hq]
  · rintro ⟨q, hq⟩
    refine ⟨e q, ?_⟩
    rw [hq, map_mul, map_sub, heX0, heC]

private lemma finite_of_totalDegree_le {K : Type} [Field K] {m d : ℕ}
    (V : Submodule K (MvPolynomial (Fin m) K)) (hdeg : ∀ g ∈ V, g.totalDegree ≤ d) :
    Module.Finite K V := by
  let S : Finset (MvPolynomial (Fin m) K) :=
    (Finset.univ : Finset (Exponents m d)).image fun a =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (a j).val) (1 : K)
  have hle : V ≤ Submodule.span K (S : Set (MvPolynomial (Fin m) K)) := by
    intro g hg
    rw [g.as_sum]
    refine Submodule.sum_mem _ fun u hu => ?_
    have hdu : (u.sum fun _ e => e) ≤ d := (Finset.le_sup hu).trans (hdeg g hg)
    have huj : ∀ j : Fin m, u j < d + 1 := fun j => by
      have h1 : u j ≤ ∑ k : Fin m, u k :=
        Finset.single_le_sum (f := fun k : Fin m => u k) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdu
      omega
    let a : Exponents m d := fun j => ⟨u j, huj j⟩
    have hmon : MvPolynomial.monomial u (MvPolynomial.coeff u g) =
        MvPolynomial.coeff u g • MvPolynomial.monomial u (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine Finset.mem_coe.mpr (mem_image.mpr ⟨a, mem_univ a, ?_⟩)
    exact congrArg (fun s => MvPolynomial.monomial s (1 : K))
      (Finsupp.ext fun j => by simp [a, Finsupp.equivFunOnFinite])
  have : Module.Finite K (Submodule.span K (S : Set (MvPolynomial (Fin m) K))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet S)
  let ι : V →ₗ[K] Submodule.span K (S : Set (MvPolynomial (Fin m) K)) :=
    Submodule.inclusion hle
  exact Module.Finite.of_injective ι (Submodule.inclusion_injective hle)

private noncomputable def zeroSet {K : Type} [Field K] [Fintype K] {m : ℕ}
    (V : Submodule K (MvPolynomial (Fin m) K)) : Finset (Fin m → K) :=
  Finset.univ.filter fun x => ∀ g ∈ V, MvPolynomial.eval x g = 0

private lemma exists_antitone_equiv {K : Type} [Fintype K] (N : K → ℕ) :
    ∃ e : Fin (Fintype.card K) ≃ K, ∀ i j : Fin (Fintype.card K), i ≤ j → N (e j) ≤ N (e i) := by
  let e0 : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let f : Fin (Fintype.card K) → OrderDual ℕ := fun i => OrderDual.toDual (N (e0 i))
  let σ : Equiv.Perm (Fin (Fintype.card K)) := Tuple.sort f
  refine ⟨σ.trans e0, fun i j hij => ?_⟩
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  exact hmono hij

private lemma finrank_le_Tq_card_zeros {K : Type} [Field K] [Fintype K] :
    ∀ m d : ℕ, d < Fintype.card K →
      ∀ V : Submodule K (MvPolynomial (Fin m) K), (∀ g ∈ V, g.totalDegree ≤ d) →
        Module.finrank K V ≤ Tq m (Fintype.card K) d (zeroSet V).card := by
  intro m
  induction m with
  | zero =>
    intro d _ V hdeg
    by_cases hbot : V = ⊥
    · subst hbot; simp
    · have hex : ∃ g ∈ V, g ≠ 0 := by
        by_contra hall; push Not at hall
        apply hbot; rw [Submodule.eq_bot_iff]; exact hall
      rcases hex with ⟨g, hgV, hg0⟩
      have hZ0 : (zeroSet V).card = 0 := by
        unfold zeroSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hall
        have hx0 := hall g hgV
        have hgC : g = MvPolynomial.C (MvPolynomial.eval x g) := by
          rw [MvPolynomial.eq_C_of_isEmpty g]
          simp
        rw [hx0, map_zero] at hgC
        exact hg0 hgC
      rw [hZ0]
      have hTq0 : Tq 0 (Fintype.card K) d 0 = 1 := by
        unfold Tq degSet
        have h1 : (Finset.univ.filter fun u : Fin 0 → Fin (Fintype.card K) =>
            (∑ j : Fin 0, (u j).val) ≤ d).filter (fun u => 0 ≤ lexVal u) = Finset.univ := by
          ext u; simp
        rw [h1]; simp
      rw [hTq0]
      let eC : MvPolynomial (Fin 0) K ≃ₗ[K] K :=
        { toFun := MvPolynomial.eval Fin.elim0
          map_add' := fun _ _ => map_add _ _ _
          map_smul' := fun c p => by simp
          invFun := MvPolynomial.C
          left_inv := fun p => by rw [MvPolynomial.eq_C_of_isEmpty p]; simp
          right_inv := fun c => by simp }
      have hle : Module.finrank K V ≤ Module.finrank K (MvPolynomial (Fin 0) K) :=
        Submodule.finrank_le V
      rw [eC.finrank_eq, Module.finrank_self] at hle
      exact hle
  | succ m ih =>
    intro d hdq V hdeg
    let q := Fintype.card K
    let N : K → ℕ := fun c =>
      ((Finset.univ : Finset (Fin m → K)).filter fun x' =>
        ∀ g ∈ V, MvPolynomial.eval (Fin.cons c x') g = 0).card
    have hZ_sum : (zeroSet V).card = ∑ c : K, N c := by
      have hpart : zeroSet V = Finset.univ.biUnion fun c : K =>
          (zeroSet V).filter fun x => x 0 = c := by ext x; simp
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
        · intro x hx
          rcases mem_filter.mp hx with ⟨hxZ, hx0⟩
          refine mem_filter.mpr ⟨mem_univ _, fun g hg => ?_⟩
          have hcons : Fin.cons c (Fin.tail x) = x := by rw [← hx0, Fin.cons_self_tail]
          rw [hcons]; exact (mem_filter.mp hxZ).2 g hg
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (mem_filter.mp hx₁).2
          have h2 := (mem_filter.mp hx₂).2
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h1, h2, heq]
        · intro x' hx'
          refine ⟨Fin.cons c x', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hx').2⟩, by simp⟩, by simp⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    obtain ⟨e, he_anti⟩ := exists_antitone_equiv N
    let M : Fin q → ℕ := fun j => N (e j)
    have hM_sum : (zeroSet V).card = ∑ j : Fin q, M j := by
      rw [hZ_sum]
      exact (Equiv.sum_comp e N).symm
    have hM_le : ∀ j : Fin q, M j ≤ q ^ m := fun j => by
      calc M j ≤ (Finset.univ : Finset (Fin m → K)).card := Finset.card_le_univ _
        _ = q ^ m := by simp [q]
    let cseq : ℕ → K := fun l => if h : l < q then e ⟨l, h⟩ else 0
    let P : ℕ → MvPolynomial (Fin (m + 1)) K := fun i =>
      ∏ l ∈ Finset.range i, (MvPolynomial.X 0 - MvPolynomial.C (cseq l))
    have hP_ne : ∀ i, P i ≠ 0 := fun i => by
      refine Finset.prod_ne_zero_iff.mpr fun l _ h0 => ?_
      have := congrArg (MvPolynomial.eval (fun _ => cseq l + 1)) h0
      simp at this
    let U : ℕ → Submodule K (MvPolynomial (Fin (m + 1)) K) := fun i =>
      { carrier := {g | g ∈ V ∧ P i ∣ g}
        add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, dvd_add ha.2 hb.2⟩
        zero_mem' := ⟨V.zero_mem, dvd_zero _⟩
        smul_mem' := fun r {a} ha => by
          refine ⟨V.smul_mem r ha.1, ?_⟩
          rcases ha.2 with ⟨h, hh⟩
          exact ⟨r • h, by rw [Algebra.smul_def, Algebra.smul_def, hh]; ring⟩ }
    have hU0 : U 0 = V := by ext g; simp [U, P]
    have hUd1 : U (d + 1) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro g hg
      rcases hg.2 with ⟨h, hh⟩
      by_cases hh0 : h = 0
      · rw [hh, hh0, mul_zero]
      · have hdeg1 : g.totalDegree = h.totalDegree + (d + 1) := by
          rw [hh]; exact totalDegree_prod_X_sub_C_mul cseq (d + 1) h hh0
        have hdeg2 : g.totalDegree ≤ d := hdeg g hg.1
        omega
    have : ∀ i, Module.Finite K (U i) := fun i =>
      finite_of_totalDegree_le (U i) (fun g hg => hdeg g hg.1)
    have hstep : ∀ i : Fin (d + 1),
        Module.finrank K (U i.val) ≤
          Module.finrank K (U (i.val + 1)) + Tq m q (d - i.val) (M ⟨i.val, by omega⟩) := by
      intro i
      let ci : K := e ⟨i.val, by omega⟩
      have hci_eq : cseq i.val = ci := by simp [cseq, ci, show i.val < q by omega]
      have hdiv_uniq : ∀ g : U i.val, ∃! h : MvPolynomial (Fin (m + 1)) K, (g : MvPolynomial (Fin (m + 1)) K) = P i.val * h := by
        intro g
        rcases g.2.2 with ⟨h, hh⟩
        exact ⟨h, hh, fun h' hh' => mul_left_cancel₀ (hP_ne i.val) (hh'.symm.trans hh)⟩
      let quotH : U i.val → MvPolynomial (Fin (m + 1)) K := fun g => Classical.choose (hdiv_uniq g)
      have hquotH : ∀ g : U i.val, (g : MvPolynomial (Fin (m + 1)) K) = P i.val * quotH g :=
        fun g => (Classical.choose_spec (hdiv_uniq g)).1
      let φ : U i.val →ₗ[K] MvPolynomial (Fin m) K :=
        { toFun := fun g => evalX0 ci (quotH g)
          map_add' := fun a b => by
            have h1 : quotH (a + b) = quotH a + quotH b :=
              mul_left_cancel₀ (hP_ne i.val) (by
                rw [mul_add, ← hquotH a, ← hquotH b, ← hquotH (a + b)]; rfl)
            rw [h1, map_add]
          map_smul' := fun r a => by
            have h1 : quotH (r • a) = r • quotH a :=
              mul_left_cancel₀ (hP_ne i.val) (by
                rw [← hquotH (r • a), Submodule.coe_smul, hquotH a, mul_smul_comm])
            rw [h1, map_smul, RingHom.id_apply] }
      have hrange_deg : ∀ p ∈ LinearMap.range φ, p.totalDegree ≤ d - i.val := by
        rintro p ⟨g, rfl⟩
        by_cases h0 : quotH g = 0
        · simp [φ, h0]
        · have hdg : (g : MvPolynomial (Fin (m + 1)) K).totalDegree = (quotH g).totalDegree + i.val := by
            rw [hquotH g]; exact totalDegree_prod_X_sub_C_mul cseq i.val (quotH g) h0
          have hdg2 : (g : MvPolynomial (Fin (m + 1)) K).totalDegree ≤ d := hdeg g.1 g.2.1
          exact (totalDegree_evalX0_le ci (quotH g)).trans (by omega)
      have hker_eq : Module.finrank K (LinearMap.ker φ) = Module.finrank K (U (i.val + 1)) := by
        let ψ : LinearMap.ker φ ≃ₗ[K] U (i.val + 1) :=
          { toFun := fun x => ⟨x.1.1, x.1.2.1, by
              have h0 : evalX0 ci (quotH x.1) = 0 := x.2
              rcases (evalX0_eq_zero_iff_dvd ci (quotH x.1)).mp h0 with ⟨h', hh'⟩
              refine ⟨h', ?_⟩
              have hP1 : P (i.val + 1) = P i.val * (MvPolynomial.X 0 - MvPolynomial.C ci) := by
                simp only [P, Finset.prod_range_succ, hci_eq]
              rw [hP1, mul_assoc, ← hh', ← hquotH x.1]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun y =>
              let y0 : U i.val := ⟨y.1, y.2.1, by
                have hP1 : P (i.val + 1) = P i.val * (MvPolynomial.X 0 - MvPolynomial.C ci) := by
                  simp only [P, Finset.prod_range_succ, hci_eq]
                rcases y.2.2 with ⟨h', hh'⟩
                exact ⟨(MvPolynomial.X 0 - MvPolynomial.C ci) * h', by rw [← mul_assoc, ← hP1, hh']⟩⟩
              ⟨y0, by
                change evalX0 ci (quotH y0) = 0
                rw [evalX0_eq_zero_iff_dvd]
                rcases y.2.2 with ⟨h', hh'⟩
                have hP1 : P (i.val + 1) = P i.val * (MvPolynomial.X 0 - MvPolynomial.C ci) := by
                  simp only [P, Finset.prod_range_succ, hci_eq]
                have hq_eq : quotH y0 = (MvPolynomial.X 0 - MvPolynomial.C ci) * h' :=
                  mul_left_cancel₀ (hP_ne i.val) (by rw [← hquotH y0, ← mul_assoc, ← hP1]; exact hh')
                exact ⟨h', hq_eq⟩⟩
            left_inv := fun x => by ext; rfl
            right_inv := fun y => by ext; rfl }
        exact ψ.finrank_eq
      have hM_le_Z : M ⟨i.val, by omega⟩ ≤ (zeroSet (LinearMap.range φ)).card := by
        apply Finset.card_le_card
        intro x' hx'
        refine mem_filter.mpr ⟨mem_univ x', ?_⟩
        rintro p ⟨g, rfl⟩
        have hzero : MvPolynomial.eval (Fin.cons ci x') (g : MvPolynomial (Fin (m + 1)) K) = 0 :=
          (mem_filter.mp hx').2 g.1 g.2.1
        rw [hquotH g, map_mul] at hzero
        have hPval : MvPolynomial.eval (Fin.cons ci x') (P i.val) ≠ 0 := by
          simp only [P, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.cons_zero]
          refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
          have hlt : l < i.val := mem_range.mp hl
          have hcl : cseq l = e ⟨l, by omega⟩ := by simp [cseq, show l < q by omega]
          rw [hcl, sub_ne_zero]
          intro heq
          have := e.injective heq
          have := congrArg Fin.val this
          dsimp at this; omega
        have hqval : MvPolynomial.eval (Fin.cons ci x') (quotH g) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hPval
        change MvPolynomial.eval x' (evalX0 ci (quotH g)) = 0
        rwa [eval_evalX0]
      have hih := ih (d - i.val) (by omega) (LinearMap.range φ) hrange_deg
      have hih2 : Module.finrank K (LinearMap.range φ) ≤ Tq m q (d - i.val) (M ⟨i.val, by omega⟩) :=
        hih.trans (Tq_antitone hM_le_Z)
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [hker_eq] at hrk
      omega
    have htele : Module.finrank K (U 0) ≤
        Module.finrank K (U (d + 1)) + ∑ i : Fin (d + 1), Tq m q (d - i.val) (M ⟨i.val, by omega⟩) := by
      have haux : ∀ k : ℕ, k ≤ d + 1 →
          Module.finrank K (U 0) ≤ Module.finrank K (U k) +
            ∑ l ∈ Finset.range k, if h : l < d + 1 then Tq m q (d - l) (M ⟨l, by omega⟩) else 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, dif_pos (by omega)]
          have h1 := ihk (by omega)
          have h2 := hstep ⟨k, by omega⟩
          dsimp only at h2
          omega
      have hfin := haux (d + 1) le_rfl
      have hsum_eq : (∑ l ∈ Finset.range (d + 1),
          if h : l < d + 1 then Tq m q (d - l) (M ⟨l, by omega⟩) else 0) =
          ∑ i : Fin (d + 1), Tq m q (d - i.val) (M ⟨i.val, by omega⟩) := by
        symm
        refine Finset.sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h) (fun l hl => ⟨⟨l, mem_range.mp hl⟩, mem_univ _, rfl⟩)
          (fun i _ => by simp [i.isLt])
      omega
    rw [hU0, hUd1, finrank_bot, zero_add] at htele
    rw [hM_sum]
    exact htele.trans (sum_Tq_le hdq M he_anti hM_le)

/-! ### Part 4: Connecting Tq bound to predictedMaximum and OMA.solution -/

private lemma lexGreater_irrefl' {m d : ℕ} (a : Exponents m d) : ¬ lexGreater a a := by
  rintro ⟨j, _, hj⟩; exact lt_irrefl _ hj

private lemma lexGreater_trans' {m d : ℕ} {a b c : Exponents m d}
    (hab : lexGreater a b) (hbc : lexGreater b c) : lexGreater a c := by
  rcases hab with ⟨j₁, heq₁, hlt₁⟩
  rcases hbc with ⟨j₂, heq₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact ⟨j₁, fun i hi => (heq₁ i hi).trans (heq₂ i (lt_trans hi hlt)), heq₂ j₁ hlt ▸ hlt₁⟩
  · exact ⟨j₁, fun i hi => (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₂ hlt₁⟩
  · exact ⟨j₂, fun i hi => (heq₁ i (lt_trans hi hgt)).trans (heq₂ i hi), (heq₁ j₂ hgt).symm ▸ hlt₂⟩

private lemma lexGreater_trichotomy' {m d : ℕ} (a b : Exponents m d) :
    lexGreater a b ∨ a = b ∨ lexGreater b a := by
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : (Finset.univ.filter fun j : Fin m => a j ≠ b j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h; funext j; by_contra hj
      have : j ∈ Finset.univ.filter fun j : Fin m => a j ≠ b j := by simp [hj]
      rw [hempty] at this; simp at this
    let j₀ := (Finset.univ.filter fun j : Fin m => a j ≠ b j).min' hne
    have hj₀_ne : a j₀ ≠ b j₀ := (mem_filter.mp (min'_mem _ hne)).2
    have hj₀_min : ∀ i : Fin m, i < j₀ → a i = b i := fun i hi => by
      by_contra hne_i
      exact not_lt_of_ge (min'_le _ i (by simp [hne_i])) hi
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact Or.inr (Or.inr ⟨j₀, fun i hi => (hj₀_min i hi).symm, hlt⟩)
    · exact Or.inl ⟨j₀, hj₀_min, hgt⟩

private lemma exists_unique_lexRank' {m d : ℕ} (A : Finset (Exponents m d)) (t : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ A.card) :
    ∃! a ∈ A, (A.filter fun b => lexGreater b a).card + 1 = t := by
  let rank : Exponents m d → ℕ := fun a => (A.filter fun b => lexGreater b a).card
  have hlt_of_gt : ∀ a₁ ∈ A, ∀ a₂ ∈ A, lexGreater a₁ a₂ → rank a₁ < rank a₂ := by
    intro a₁ ha₁ a₂ ha₂ hgt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a₁, mem_filter.mpr ⟨ha₁, hgt⟩, by simp [lexGreater_irrefl']⟩
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lexGreater_trans' (mem_filter.mp hx).2 hgt⟩
  have hinj : Set.InjOn rank A := fun a₁ ha₁ a₂ ha₂ heq => by
    rcases lexGreater_trichotomy' a₁ a₂ with h1 | h2 | h3
    · exact absurd heq (ne_of_lt (hlt_of_gt a₁ ha₁ a₂ ha₂ h1))
    · exact h2
    · exact absurd heq.symm (ne_of_lt (hlt_of_gt a₂ ha₂ a₁ ha₁ h3))
  have hlt_card : ∀ a ∈ A, rank a < A.card := fun a ha => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨a, ha, by simp [lexGreater_irrefl']⟩
  have himg : A.image rank = Finset.range A.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      rcases mem_image.mp hn with ⟨a, ha, rfl⟩
      exact mem_range.mpr (hlt_card a ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have ht_mem : t - 1 ∈ A.image rank := by rw [himg, mem_range]; omega
  rcases mem_image.mp ht_mem with ⟨a, haA, harank⟩
  refine ⟨a, ⟨haA, by dsimp [rank] at harank; omega⟩, ?_⟩
  rintro a' ⟨ha'A, ha'rank⟩
  exact hinj ha'A haA (by dsimp [rank] at harank ⊢; omega)

private lemma sum_range_add_choose_eq' (m d : ℕ) :
    ∑ s ∈ Finset.range (d + 1), Nat.choose (m + s) s = Nat.choose (m + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    have h2 : m + (d + 1) = m + 1 + d := by omega
    rw [h1, h2, Nat.choose_succ_succ]

private lemma card_exponents_sum_le' (m d : ℕ) :
    ((Finset.univ : Finset (Exponents m d)).filter fun a => (∑ j : Fin m, (a j).val) ≤ d).card =
      Nat.choose (m + d) d := by
  induction m generalizing d with
  | zero =>
    have hsub : (Finset.univ : Finset (Exponents 0 d)).filter (fun a => (∑ j : Fin 0, (a j).val) ≤ d) = Finset.univ := by
      ext a; simp
    rw [hsub, Finset.card_univ, Fintype.card_fun]; simp
  | succ m ih =>
    let S := (Finset.univ : Finset (Exponents (m + 1) d)).filter fun a => (∑ j : Fin (m + 1), (a j).val) ≤ d
    have hpart : S.card = ∑ t ∈ Finset.range (d + 1), (S.filter fun a => (a 0).val = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp only [mem_biUnion, mem_range, mem_filter]
        exact ⟨fun ha => ⟨(a 0).val, (a 0).isLt, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
      · intro t₁ _ t₂ _ hne
        exact Finset.disjoint_left.mpr fun a h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    have hfiber : ∀ t ∈ Finset.range (d + 1),
        (S.filter fun a => (a 0).val = t).card = Nat.choose (m + (d - t)) (d - t) := by
      intro t ht
      have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [← ih (d - t)]
      refine Finset.card_bij
        (fun a ha => fun j : Fin m =>
          ⟨(a j.succ).val, by
            have hsum : (∑ i : Fin (m + 1), (a i).val) ≤ d := (mem_filter.mp (mem_filter.mp ha).1).2
            have ha0 : (a 0).val = t := (mem_filter.mp ha).2
            rw [Fin.sum_univ_succ, ha0] at hsum
            have hjle : (a j.succ).val ≤ ∑ i : Fin m, (a i.succ).val :=
              Finset.single_le_sum (f := fun i : Fin m => (a i.succ).val) (fun _ _ => Nat.zero_le _) (mem_univ j)
            omega⟩)
        ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_univ, true_and]
        have hsum : (∑ i : Fin (m + 1), (a i).val) ≤ d := (mem_filter.mp (mem_filter.mp ha).1).2
        have ha0 : (a 0).val = t := (mem_filter.mp ha).2
        rw [Fin.sum_univ_succ, ha0] at hsum; omega
      · intro a₁ ha₁ a₂ ha₂ heq
        funext i
        refine Fin.cases (Fin.ext ((mem_filter.mp ha₁).2.trans (mem_filter.mp ha₂).2.symm)) (fun j => ?_) i
        exact Fin.ext (congrArg (Fin.val : Fin (d - t + 1) → ℕ) (congrFun heq j))
      · intro b hb
        have hbsum : (∑ j : Fin m, (b j).val) ≤ d - t := (mem_filter.mp hb).2
        refine ⟨Fin.cons ⟨t, by omega⟩ (fun j => ⟨(b j).val, by have := (b j).isLt; omega⟩), ?_, ?_⟩
        · simp only [S, mem_filter, mem_univ, true_and, Fin.cons_zero, and_true]
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
        · funext j; ext; simp
    rw [Finset.sum_congr rfl hfiber]
    have hrev : ∑ t ∈ Finset.range (d + 1), Nat.choose (m + (d - t)) (d - t) =
        ∑ s ∈ Finset.range (d + 1), Nat.choose (m + s) s := by
      rw [← Finset.sum_range_reflect (fun s => Nat.choose (m + s) s) (d + 1)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
      have : d + 1 - 1 - t = d - t := by omega
      rw [this]
    rw [hrev, sum_range_add_choose_eq']

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1_H3_R1.H2 := by
  intro K instField instFintype d m k r hd hkm hkr hr hq f hf
  rcases hf with ⟨hlin, hdeg, _⟩
  let q := Fintype.card K
  have hmk1 : m - k = 1 := by omega
  have hm_pos : 0 < m := by omega
  have hdq : d < q := by omega
  let V : Submodule K (MvPolynomial (Fin m) K) := Submodule.span K (Set.range f)
  have hV_deg : ∀ g ∈ V, g.totalDegree ≤ d := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact hdeg i
    | zero => simp
    | add x y _ _ hx hy => exact (MvPolynomial.totalDegree_add x y).trans (max_le hx hy)
    | smul c x _ hx => exact (MvPolynomial.totalDegree_smul_le c x).trans hx
  have hV_dim : Module.finrank K V = r := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hZ_eq : (zeroSet V).card = rationalPointCount f := by
    unfold zeroSet rationalPointCount
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h i
      exact h (f i) (Submodule.subset_span ⟨i, rfl⟩)
    · intro h g hg
      induction hg using Submodule.span_induction with
      | mem p hp => rcases hp with ⟨i, rfl⟩; exact h i
      | zero => simp
      | add p₁ p₂ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | smul c p _ hp => simp [Algebra.smul_def, map_mul, hp]
  have hr_le_Tq : r ≤ Tq m q d (rationalPointCount f) := by
    have h1 := finrank_le_Tq_card_zeros m d hdq V hV_deg
    rwa [hV_dim, hZ_eq] at h1
  let top0 : Fin m → Fin q := fun j => if j.val = 0 then ⟨d, hdq⟩ else ⟨0, by omega⟩
  have hlex_top0 : lexVal top0 = d * q ^ k := by
    unfold lexVal
    rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
    · simp [top0, show m - 1 - 0 = k by omega]
    · intro j _ hne
      have hne0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [top0, hne0]
    · intro h; exact absurd (mem_univ _) h
  have hdeg_le_top0 : ∀ u ∈ degSet m q d, lexVal u ≤ d * q ^ k := by
    intro u hu
    have hsum : (∑ j : Fin m, (u j).val) ≤ d := (mem_filter.mp hu).2
    by_cases heq : u = top0
    · rw [heq, hlex_top0]
    · have hlt : lexVal u < lexVal top0 := by
        rw [lexVal_lt_iff]
        have hu0_le : (u ⟨0, hm_pos⟩).val ≤ d :=
          (Finset.single_le_sum (f := fun j : Fin m => (u j).val) (fun _ _ => Nat.zero_le _)
            (mem_univ ⟨0, hm_pos⟩)).trans hsum
        have hu0_lt : (u ⟨0, hm_pos⟩).val < d := by
          by_contra hge
          have hu0_eq : (u ⟨0, hm_pos⟩).val = d := by omega
          apply heq; funext j
          by_cases hj : j = ⟨0, hm_pos⟩
          · subst hj; exact Fin.ext (by simp [top0, hu0_eq])
          · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            have hpair : (u ⟨0, hm_pos⟩).val + (u j).val ≤ ∑ i : Fin m, (u i).val := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin m => (u i).val)
                (subset_univ ({⟨0, hm_pos⟩, j} : Finset (Fin m))) (fun _ _ _ => Nat.zero_le _)
              rwa [Finset.sum_pair (Ne.symm hj)] at this
            exact Fin.ext (by simp only [top0, hne0, ↓reduceIte]; omega)
        refine ⟨⟨0, hm_pos⟩, fun i hi => absurd hi (by intro h; change i.val < 0 at h; omega), ?_⟩
        change (u ⟨0, hm_pos⟩).val < (top0 ⟨0, hm_pos⟩).val
        simpa [top0] using hu0_lt
      rw [hlex_top0] at hlt
      exact le_of_lt hlt
  unfold predictedMaximum
  by_cases hr1 : r = m - k
  · rw [if_pos hr1, hmk1, pow_one]
    by_contra hgt
    have hN : d * q ^ k < rationalPointCount f := not_le.mp hgt
    have hTq0 : Tq m q d (rationalPointCount f) = 0 := by
      unfold Tq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hle
      have := hdeg_le_top0 u hu
      omega
    omega
  · rw [if_neg hr1]
    have hr2 : 2 ≤ r := by omega
    let A := exponentBox m d k
    let pure0 : Exponents m d := fun j => if j.val = 0 then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, by omega⟩
    have hA_card : A.card + 1 = Nat.choose (m + d) d := by
      let M := (Finset.univ : Finset (Exponents m d)).filter fun a => (∑ j : Fin m, (a j).val) ≤ d
      have hpure_notA : pure0 ∉ A := by
        intro h
        have hlt := (mem_filter.mp h).2.2 ⟨0, hm_pos⟩ (by dsimp; omega)
        simp [pure0] at hlt
      have hunion : insert pure0 A = M := by
        ext a
        simp only [mem_insert, A, exponentBox, M, mem_filter, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨h1, _⟩)
          · have : ∑ j : Fin m, (pure0 j).val = d := by
              rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
              · simp [pure0]
              · intro j _ hne; have hne0 : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [pure0, hne0]
              · intro h; exact absurd (mem_univ _) h
            omega
          · exact h1
        · intro hsum
          by_cases ha0 : (a ⟨0, hm_pos⟩).val < d
          · right; refine ⟨hsum, fun j hj => ?_⟩
            have hj0 : j = ⟨0, hm_pos⟩ := Fin.ext (by dsimp; omega)
            rw [hj0]; exact ha0
          · left
            have ha0_eq : (a ⟨0, hm_pos⟩).val = d := by have := (a ⟨0, hm_pos⟩).isLt; omega
            funext j
            by_cases hj : j = ⟨0, hm_pos⟩
            · subst hj; exact Fin.ext (by simp [pure0, ha0_eq])
            · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
              have hpair : (a ⟨0, hm_pos⟩).val + (a j).val ≤ ∑ i : Fin m, (a i).val := by
                have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin m => (a i).val)
                  (subset_univ ({⟨0, hm_pos⟩, j} : Finset (Fin m))) (fun _ _ _ => Nat.zero_le _)
                rwa [Finset.sum_pair (Ne.symm hj)] at this
              exact Fin.ext (by simp only [pure0, hne0, ↓reduceIte]; omega)
      have hcard := Finset.card_insert_of_notMem hpure_notA
      rw [hunion] at hcard
      have hM := card_exponents_sum_le' m d
      dsimp only [M] at hcard
      omega
    obtain ⟨a, ⟨haA, harank⟩, hauniq⟩ := exists_unique_lexRank' A (r - (m - k)) (by omega) (by omega)
    have hfilt_eq : A.filter (fun b => (A.filter fun c => lexGreater c b).card + 1 = r - (m - k)) = {a} := by
      ext b
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hbA, hbr⟩ => hauniq b ⟨hbA, hbr⟩, fun h => h ▸ ⟨haA, harank⟩⟩
    rw [hfilt_eq, Finset.sum_singleton]
    let emb : Exponents m d → (Fin m → Fin q) := fun b j => ⟨(b j).val, by have := (b j).isLt; omega⟩
    have hmix_eq : mixedRadixValue k q a = lexVal (emb a) := by
      unfold mixedRadixValue lexVal
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ j.val + 1 < m - k := by omega
      rw [if_neg hnot]
      have hexp : m - (j.val + 1) = m - 1 - j.val := by omega
      rw [hexp]
    rw [hmix_eq]
    by_contra hgt
    have hN : lexVal (emb a) < rationalPointCount f := not_le.mp hgt
    have hsub : ((degSet m q d).filter fun u => rationalPointCount f ≤ lexVal u) ⊆
        insert top0 ((A.filter fun b => lexGreater b a).image emb) := by
      intro u hu
      rcases mem_filter.mp hu with ⟨hu_deg, hu_ge⟩
      have hu_gt : lexVal (emb a) < lexVal u := lt_of_lt_of_le hN hu_ge
      have hu_sum : (∑ j : Fin m, (u j).val) ≤ d := (mem_filter.mp hu_deg).2
      have huj_le : ∀ j : Fin m, (u j).val < d + 1 := fun j => by
        have := Finset.single_le_sum (f := fun i : Fin m => (u i).val) (fun _ _ => Nat.zero_le _) (mem_univ j)
        omega
      let b : Exponents m d := fun j => ⟨(u j).val, huj_le j⟩
      have hb_emb : emb b = u := by funext j; exact Fin.ext rfl
      by_cases hb0 : (b ⟨0, hm_pos⟩).val < d
      · refine mem_insert_of_mem (mem_image.mpr ⟨b, mem_filter.mpr ⟨?_, ?_⟩, hb_emb⟩)
        · refine mem_filter.mpr ⟨mem_univ b, hu_sum, fun j hj => ?_⟩
          have hj0 : j = ⟨0, hm_pos⟩ := Fin.ext (by dsimp; omega)
          rw [hj0]; exact hb0
        · rw [← hb_emb, lexVal_lt_iff] at hu_gt
          rcases hu_gt with ⟨j₀, hj₀_eq, hj₀_lt⟩
          refine ⟨j₀, fun i hi => Fin.ext (congrArg Fin.val (hj₀_eq i hi)).symm, ?_⟩
          exact hj₀_lt
      · refine mem_insert.mpr (Or.inl ?_)
        have hb0_eq : (u ⟨0, hm_pos⟩).val = d := by
          have := huj_le ⟨0, hm_pos⟩; dsimp [b] at hb0; omega
        funext j
        by_cases hj : j = ⟨0, hm_pos⟩
        · subst hj; exact Fin.ext (by simp [top0, hb0_eq])
        · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have hpair : (u ⟨0, hm_pos⟩).val + (u j).val ≤ ∑ i : Fin m, (u i).val := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin m => (u i).val)
              (subset_univ ({⟨0, hm_pos⟩, j} : Finset (Fin m))) (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hj)] at this
          exact Fin.ext (by simp only [top0, hne0, ↓reduceIte]; omega)
    have hcard_le : Tq m q d (rationalPointCount f) ≤
        (insert top0 ((A.filter fun b => lexGreater b a).image emb)).card :=
      Finset.card_le_card hsub
    have hcard_rhs : (insert top0 ((A.filter fun b => lexGreater b a).image emb)).card ≤
        1 + (A.filter fun b => lexGreater b a).card := by
      calc (insert top0 ((A.filter fun b => lexGreater b a).image emb)).card
          ≤ 1 + ((A.filter fun b => lexGreater b a).image emb).card := by
            have := Finset.card_insert_le top0 ((A.filter fun b => lexGreater b a).image emb)
            omega
        _ ≤ 1 + (A.filter fun b => lexGreater b a).card :=
            Nat.add_le_add_left Finset.card_image_le 1
    omega
