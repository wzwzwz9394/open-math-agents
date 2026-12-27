import OMAStatements.S_finance_secretary_trading_weak_ratio
import Mathlib

open OMA.S_finance_secretary_trading_weak_ratio
open scoped BigOperators

private lemma card_equiv_fixing_two {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (a0 a1 : α) (ha : a0 ≠ a1) (b0 b1 : β) (hb : b0 ≠ b1)
    {m : ℕ} (hα : Fintype.card α = m + 2) (hβ : Fintype.card β = m + 2) :
    (Finset.univ.filter fun ψ : α ≃ β => ψ a0 = b0 ∧ ψ a1 = b1).card = Nat.factorial m := by
  let R := {x : α // x ≠ a0 ∧ x ≠ a1}
  let Q := {y : β // y ≠ b0 ∧ y ≠ b1}
  have hR : Fintype.card R = m := by
    have hsub : (Finset.univ.filter fun x : α => x ≠ a0 ∧ x ≠ a1) =
        (Finset.univ.erase a0).erase a1 := by ext x; simp [and_comm]
    rw [Fintype.card_subtype, hsub,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hα]
    omega
  have hQ : Fintype.card Q = m := by
    have hsub : (Finset.univ.filter fun y : β => y ≠ b0 ∧ y ≠ b1) =
        (Finset.univ.erase b0).erase b1 := by ext y; simp [and_comm]
    rw [Fintype.card_subtype, hsub,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hβ]
    omega
  let Sfix := Finset.univ.filter fun ψ : α ≃ β => ψ a0 = b0 ∧ ψ a1 = b1
  let toFun : (R ≃ Q) → (α ≃ β) := fun φ =>
    { toFun := fun x =>
        if h0 : x = a0 then b0 else if h1 : x = a1 then b1 else (φ ⟨x, h0, h1⟩).1
      invFun := fun y =>
        if h0 : y = b0 then a0 else if h1 : y = b1 then a1 else (φ.symm ⟨y, h0, h1⟩).1
      left_inv := fun x => by
        by_cases h0 : x = a0
        · subst h0; simp
        · by_cases h1 : x = a1
          · subst h1; simp [h0, hb.symm]
          · have hp := (φ ⟨x, h0, h1⟩).2
            simp [h0, h1, hp.1, hp.2]
      right_inv := fun y => by
        by_cases h0 : y = b0
        · subst h0; simp
        · by_cases h1 : y = b1
          · subst h1; simp [h0, ha.symm]
          · have hp := (φ.symm ⟨y, h0, h1⟩).2
            simp [h0, h1, hp.1, hp.2] }
  have hcard : Sfix.card = Fintype.card (R ≃ Q) := by
    symm
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun φ => ⟨toFun φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by simp [toFun], by simp [toFun, ha.symm]⟩⟩⟩
        invFun := fun ψ =>
          let h0 := (Finset.mem_filter.mp ψ.2).2.1
          let h1 := (Finset.mem_filter.mp ψ.2).2.2
          { toFun := fun x => ⟨ψ.1 x.1,
              ⟨fun e => x.2.1 (ψ.1.injective (e.trans h0.symm)),
               fun e => x.2.2 (ψ.1.injective (e.trans h1.symm))⟩⟩
            invFun := fun y => ⟨ψ.1.symm y.1,
              ⟨fun e => y.2.1 (by have := congrArg ψ.1 e; simpa using this.trans h0),
               fun e => y.2.2 (by have := congrArg ψ.1 e; simpa using this.trans h1)⟩⟩
            left_inv := fun x => Subtype.ext (ψ.1.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (ψ.1.apply_symm_apply y.1) }
        left_inv := fun φ => by
          ext x
          change (if h0 : x.1 = a0 then b0 else if h1 : x.1 = a1 then b1 else (φ x).1) = (φ x).1
          rw [dif_neg x.2.1, dif_neg x.2.2]
        right_inv := fun ψ => by
          apply Subtype.ext
          ext x
          have h0 := (Finset.mem_filter.mp ψ.2).2.1
          have h1 := (Finset.mem_filter.mp ψ.2).2.2
          by_cases hx0 : x = a0
          · subst hx0; simp [toFun, h0]
          · by_cases hx1 : x = a1
            · subst hx1; simp [toFun, hx0, h1]
            · simp [toFun, hx0, hx1] }
  change Sfix.card = Nat.factorial m
  rw [hcard]
  have eR : R ≃ Fin m := Fintype.equivFinOfCardEq hR
  have eQ : Q ≃ Fin m := Fintype.equivFinOfCardEq hQ
  rw [Fintype.card_congr (Equiv.equivCongr eR eQ), Fintype.card_perm, Fintype.card_fin]

private lemma card_best_event (n : ℕ) (i : Fin n) :
    (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
      σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none).card *
      ((i.val + 1) * (i.val + 2)) = Nat.factorial (n + 1) := by
  let S : Finset (Option (Fin n)) := insert none ((Finset.Iic i).image some)
  let P : Finset (Option (Fin n) ≃ Fin (n + 1)) :=
    Finset.univ.filter fun σ =>
      σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none
  have hS_none : (none : Option (Fin n)) ∈ S := by simp [S]
  have hS_some : ∀ j : Fin n, some j ∈ S ↔ j ≤ i := fun j => by simp [S]
  have hS_card : S.card = i.val + 2 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
      Fin.card_Iic]
  have hP_count : ∀ σ : Option (Fin n) ≃ Fin (n + 1),
      (Finset.univ.filter fun τ : Equiv.Perm {a : Option (Fin n) // a ∈ S} =>
        (Equiv.Perm.ofSubtype τ).trans σ ∈ P).card = Nat.factorial i.val := by
    intro σ
    let T : Finset (Fin (n + 1)) := S.image σ
    have hT_card : T.card = i.val + 2 := by
      rw [Finset.card_image_of_injective _ σ.injective, hS_card]
    let eT : Fin (i.val + 2) ≃o T := T.orderIsoOfFin hT_card
    let eST : {a : Option (Fin n) // a ∈ S} ≃ Fin (i.val + 2) :=
      { toFun := fun a => eT.symm ⟨σ a.1, Finset.mem_image_of_mem σ a.2⟩
        invFun := fun k =>
          let h := (eT k).2
          ⟨σ.symm (eT k).1, by
            rcases Finset.mem_image.mp h with ⟨a, ha, hσa⟩
            simpa [← hσa] using ha⟩
        left_inv := fun a => by
          apply Subtype.ext
          simp
        right_inv := fun k => by
          apply eT.injective
          apply Subtype.ext
          simp }
    let n0 : {a : Option (Fin n) // a ∈ S} := ⟨none, hS_none⟩
    let si : {a : Option (Fin n) // a ∈ S} := ⟨some i, (hS_some i).mpr le_rfl⟩
    let k0 : Fin (i.val + 2) := ⟨i.val, by omega⟩
    let k1 : Fin (i.val + 2) := ⟨i.val + 1, by omega⟩
    have hiff : ∀ τ : Equiv.Perm {a : Option (Fin n) // a ∈ S},
        (Equiv.Perm.ofSubtype τ).trans σ ∈ P ↔
        eST (τ n0) = k0 ∧ eST (τ si) = k1 := by
      intro τ
      have hval : ∀ a : {a : Option (Fin n) // a ∈ S},
          ((Equiv.Perm.ofSubtype τ).trans σ) a.1 = (eT (eST (τ a))).1 := by
        intro a
        simp [Equiv.Perm.ofSubtype_apply_of_mem _ a.2, eST]
      have hlt_iff : ∀ a b : {a : Option (Fin n) // a ∈ S},
          ((Equiv.Perm.ofSubtype τ).trans σ) a.1 < ((Equiv.Perm.ofSubtype τ).trans σ) b.1 ↔
          eST (τ a) < eST (τ b) := by
        intro a b
        rw [hval a, hval b]
        change (eT (eST (τ a)) : T) < eT (eST (τ b)) ↔ _
        exact eT.lt_iff_lt
      constructor
      · intro hmem
        have ⟨hni, hjlt⟩ := (Finset.mem_filter.mp hmem).2
        have hlt1 : eST (τ n0) < eST (τ si) := (hlt_iff n0 si).mp hni
        have hlt_all : ∀ a : {a : Option (Fin n) // a ∈ S}, a ≠ si → a ≠ n0 → eST (τ a) < eST (τ n0) := by
          intro a ha1 ha2
          cases ha : a.1 with
          | none =>
              exfalso; exact ha2 (Subtype.ext ha)
          | some j =>
              have hjle : j ≤ i := (hS_some j).mp (ha ▸ a.2)
              have hjne : j ≠ i := fun h => ha1 (Subtype.ext (by rw [ha, h]))
              have hjl : j < i := lt_of_le_of_ne hjle hjne
              exact (hlt_iff a n0).mp (by rw [ha]; exact hjlt j hjl)
        have hk1_ge : i.val + 1 ≤ (eST (τ si)).val := by
          have : ∀ k : Fin (i.val + 2), k ≠ eST (τ si) → k < eST (τ si) := by
            intro k hk
            let a := τ.symm (eST.symm k)
            have ha_eq : eST (τ a) = k := by simp [a]
            have ha_ne : a ≠ si := fun h => hk (by rw [← ha_eq, h])
            by_cases ha0 : a = n0
            · rw [← ha_eq, ha0]; exact hlt1
            · exact lt_trans (by rw [← ha_eq]; exact hlt_all a ha_ne ha0) hlt1
          by_contra hlt
          push Not at hlt
          have htop_ne : (⟨i.val + 1, by omega⟩ : Fin (i.val + 2)) ≠ eST (τ si) := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have := this ⟨i.val + 1, by omega⟩ htop_ne
          exact not_lt_of_ge (by change (eST (τ si)).val ≤ i.val + 1; omega) this
        have hk1 : eST (τ si) = k1 := by
          ext; change (eST (τ si)).val = i.val + 1; have := (eST (τ si)).isLt; omega
        have hk0 : eST (τ n0) = k0 := by
          have : ∀ k : Fin (i.val + 2), k ≠ eST (τ n0) → k ≠ k1 → k < eST (τ n0) := by
            intro k hk0' hk1'
            let a := τ.symm (eST.symm k)
            have ha_eq : eST (τ a) = k := by simp [a]
            have ha_ne0 : a ≠ n0 := fun h => hk0' (by rw [← ha_eq, h])
            have ha_ne1 : a ≠ si := fun h => hk1' (by rw [← ha_eq, h, hk1])
            rw [← ha_eq]; exact hlt_all a ha_ne1 ha_ne0
          have hge : i.val ≤ (eST (τ n0)).val := by
            by_contra hlt
            push Not at hlt
            have hne0 : k0 ≠ eST (τ n0) := by
              intro h; have := congrArg Fin.val h; simp [k0] at this; omega
            have hne1 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
            have := this k0 hne0 (by intro h; have := congrArg Fin.val h; simp [k0, k1] at this)
            exact not_lt_of_ge (by change (eST (τ n0)).val ≤ k0.val; simp [k0]; omega) this
          ext; change (eST (τ n0)).val = i.val
          have : (eST (τ n0)).val < (eST (τ si)).val := hlt1
          rw [hk1] at this; simp [k1] at this; omega
        exact ⟨hk0, hk1⟩
      · rintro ⟨hk0, hk1⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact (hlt_iff n0 si).mpr (by rw [hk0, hk1]; simp [k0, k1])
        · intro j hj
          let sj : {a : Option (Fin n) // a ∈ S} := ⟨some j, (hS_some j).mpr (le_of_lt hj)⟩
          apply (hlt_iff sj n0).mpr
          rw [hk0]
          have hne0 : eST (τ sj) ≠ k0 := by
            intro h
            have := τ.injective (eST.injective (h.trans hk0.symm))
            have := congrArg Subtype.val this
            simp [sj, n0] at this
          have hne1 : eST (τ sj) ≠ k1 := by
            intro h
            have := τ.injective (eST.injective (h.trans hk1.symm))
            have := congrArg Subtype.val this
            simp [sj, si] at this
            exact ne_of_lt hj this
          have hval_ne0 : (eST (τ sj)).val ≠ i.val := fun h => hne0 (Fin.ext h)
          have hval_ne1 : (eST (τ sj)).val ≠ i.val + 1 := fun h => hne1 (Fin.ext h)
          have hlt2 := (eST (τ sj)).isLt
          change (eST (τ sj)).val < i.val
          omega
    -- Biject filtered perms with bijections from S \ {n0, si} to Fin i.val
    let goodPerms := Finset.univ.filter fun τ : Equiv.Perm {a : Option (Fin n) // a ∈ S} =>
      eST (τ n0) = k0 ∧ eST (τ si) = k1
    have hfilt_eq : (Finset.univ.filter fun τ : Equiv.Perm {a : Option (Fin n) // a ∈ S} =>
        (Equiv.Perm.ofSubtype τ).trans σ ∈ P) = goodPerms := by
      ext τ; simp [goodPerms, hiff]
    rw [hfilt_eq]
    have hne_ns : n0 ≠ si := by intro h; have := congrArg Subtype.val h; simp [n0, si] at this
    have hne_k : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
    have hS_fc : Fintype.card {a : Option (Fin n) // a ∈ S} = i.val + 2 := by
      rw [Fintype.card_coe, hS_card]
    have hcard_eq : goodPerms.card =
        (Finset.univ.filter fun ψ : {a : Option (Fin n) // a ∈ S} ≃ Fin (i.val + 2) =>
          ψ n0 = k0 ∧ ψ si = k1).card := by
      refine Finset.card_bij (fun τ _ => τ.trans eST) ?_ ?_ ?_
      · intro τ hτ
        simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact hτ
      · intro τ1 _ τ2 _ heq
        exact Equiv.ext fun a => eST.injective (congrArg (fun f => f a) heq)
      · intro ψ hψ
        refine ⟨ψ.trans eST.symm, ?_, by ext a; simp⟩
        simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
        simpa using hψ
    rw [hcard_eq]
    exact card_equiv_fixing_two n0 si hne_ns k0 k1 hne_k hS_fc (Fintype.card_fin _)
  -- Double count pairs (σ, τ) with (ofSubtype τ).trans σ ∈ P
  have hdouble1 :
      ∑ σ : Option (Fin n) ≃ Fin (n + 1),
        (Finset.univ.filter fun τ : Equiv.Perm {a : Option (Fin n) // a ∈ S} =>
          (Equiv.Perm.ofSubtype τ).trans σ ∈ P).card =
      Nat.factorial (n + 1) * Nat.factorial i.val := by
    simp_rw [hP_count]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    have hcard_opt : Fintype.card (Option (Fin n)) = n + 1 := by simp
    have eOpt : Option (Fin n) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard_opt
    rw [Fintype.card_congr (Equiv.equivCongr eOpt (Equiv.refl _)), Fintype.card_perm, Fintype.card_fin]
  have hdouble2 :
      ∑ τ : Equiv.Perm {a : Option (Fin n) // a ∈ S},
        (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
          (Equiv.Perm.ofSubtype τ).trans σ ∈ P).card =
      Nat.factorial (i.val + 2) * P.card := by
    have hinner : ∀ τ : Equiv.Perm {a : Option (Fin n) // a ∈ S},
        (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
          (Equiv.Perm.ofSubtype τ).trans σ ∈ P).card = P.card := by
      intro τ
      refine Finset.card_bij (fun σ _ => (Equiv.Perm.ofSubtype τ).trans σ) ?_ ?_ ?_
      · intro σ hσ; exact (Finset.mem_filter.mp hσ).2
      · intro σ1 _ σ2 _ heq
        refine Equiv.ext fun a => ?_
        have := congrArg (fun f : Option (Fin n) ≃ Fin (n + 1) => f ((Equiv.Perm.ofSubtype τ).symm a)) heq
        simpa using this
      · intro σ hσ
        refine ⟨(Equiv.Perm.ofSubtype τ).symm.trans σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcomp : (Equiv.Perm.ofSubtype τ).trans ((Equiv.Perm.ofSubtype τ).symm.trans σ) = σ :=
            Equiv.ext fun a => by simp
          rw [hcomp]
          exact hσ
        · ext a; simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm, Fintype.card_coe, hS_card]
  have hswap :
      ∑ σ : Option (Fin n) ≃ Fin (n + 1),
        (Finset.univ.filter fun τ : Equiv.Perm {a : Option (Fin n) // a ∈ S} =>
          (Equiv.Perm.ofSubtype τ).trans σ ∈ P).card =
      ∑ τ : Equiv.Perm {a : Option (Fin n) // a ∈ S},
        (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
          (Equiv.Perm.ofSubtype τ).trans σ ∈ P).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have heq : Nat.factorial (i.val + 2) * P.card = Nat.factorial (n + 1) * Nat.factorial i.val := by
    rw [← hdouble2, ← hswap, hdouble1]
  have hfac : Nat.factorial (i.val + 2) = (i.val + 1) * (i.val + 2) * Nat.factorial i.val := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac] at heq
  have hpos : 0 < Nat.factorial i.val := Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

private lemma opt_formula (n : ℕ) (X : Fin n → ℝ) :
    opt X = ∑ i : Fin n, X i / (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) := by
  unfold opt offlineBest
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := card_best_event n i
  have hcardR :
      ((Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
        σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none).card : ℝ) *
      (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) = (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast hcard
  have hfn : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
  have hd : (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfn, hd]
  calc
    (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
        σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none).card * X i *
        (((i.val + 1) * (i.val + 2) : ℕ) : ℝ)
        = X i * ((Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
            σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none).card *
            (((i.val + 1) * (i.val + 2) : ℕ) : ℝ)) := by ring
    _ = X i * (Nat.factorial (n + 1) : ℝ) := by rw [hcardR]

private def listMax : List (Option ℝ) → ℝ
  | [] => 0
  | none :: rest => listMax rest
  | some p :: rest => max p (listMax rest)

private def listMaxAfterNone : List (Option ℝ) → ℝ
  | [] => 0
  | none :: rest => listMax rest
  | some _ :: rest => listMaxAfterNone rest

private lemma listMax_nonneg : ∀ seq : List (Option ℝ), 0 ≤ listMax seq
  | [] => le_rfl
  | none :: rest => listMax_nonneg rest
  | some p :: rest => le_trans (listMax_nonneg rest) (le_max_right p _)

private lemma listMax_ge_of_mem : ∀ {seq : List (Option ℝ)} {p : ℝ}, some p ∈ seq → p ≤ listMax seq
  | [], _, h => by simp at h
  | none :: rest, p, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact listMax_ge_of_mem (seq := rest) h
  | some q :: rest, p, h => by
      simp at h
      rcases h with rfl | hr
      · exact le_max_left p _
      · exact le_trans (listMax_ge_of_mem hr) (le_max_right q _)

private lemma listMax_mem_or_zero : ∀ seq : List (Option ℝ),
    listMax seq = 0 ∨ some (listMax seq) ∈ seq
  | [] => Or.inl rfl
  | none :: rest => by
      rcases listMax_mem_or_zero rest with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem none h)
  | some p :: rest => by
      rcases le_total p (listMax rest) with h | h
      · simp only [listMax, max_eq_right h]
        rcases listMax_mem_or_zero rest with hz | hm
        · exact Or.inl hz
        · exact Or.inr (List.mem_cons_of_mem (some p) hm)
      · simp only [listMax, max_eq_left h]
        exact Or.inr (List.mem_cons_self)

private lemma expectedPayoff_nonneg {n : ℕ} (r : Rule n) :
    ∀ (seq pref : List (Option ℝ)) (holding : Bool),
      (∀ x, some x ∈ seq → 0 ≤ x) → 0 ≤ expectedPayoff r pref holding seq
  | [], _, _, _ => le_rfl
  | none :: rest, pref, holding, hnn => by
      have hr : 0 ≤ expectedPayoff r (pref ++ [none]) true rest :=
        expectedPayoff_nonneg r rest (pref ++ [none]) true (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have hf : 0 ≤ expectedPayoff r (pref ++ [none]) false rest :=
        expectedPayoff_nonneg r rest (pref ++ [none]) false (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have ⟨ht0, ht1⟩ := r.takeP_bounds pref
      cases holding <;> simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte]
      · nlinarith
      · exact hr
  | some p :: rest, pref, holding, hnn => by
      have hp : 0 ≤ p := hnn p List.mem_cons_self
      have hr : 0 ≤ expectedPayoff r (pref ++ [some p]) true rest :=
        expectedPayoff_nonneg r rest (pref ++ [some p]) true (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have hf : 0 ≤ expectedPayoff r (pref ++ [some p]) false rest :=
        expectedPayoff_nonneg r rest (pref ++ [some p]) false (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have ⟨hs0, hs1⟩ := r.sellP_bounds pref p
      cases holding <;> simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte]
      · exact hf
      · nlinarith

private lemma expectedPayoff_true_le {n : ℕ} (r : Rule n) :
    ∀ (seq pref : List (Option ℝ)), expectedPayoff r pref true seq ≤ listMax seq
  | [], _ => le_rfl
  | none :: rest, pref => by
      simp only [expectedPayoff, ↓reduceIte, listMax]
      exact expectedPayoff_true_le r rest (pref ++ [none])
  | some p :: rest, pref => by
      simp only [expectedPayoff, ↓reduceIte, listMax]
      have hrest := expectedPayoff_true_le r rest (pref ++ [some p])
      have ⟨hs0, hs1⟩ := r.sellP_bounds pref p
      have h1 : p ≤ max p (listMax rest) := le_max_left _ _
      have h2 : listMax rest ≤ max p (listMax rest) := le_max_right _ _
      nlinarith

private lemma expectedPayoff_false_le {n : ℕ} (r : Rule n) :
    ∀ (seq pref : List (Option ℝ)),
      (∀ x, some x ∈ seq → 0 ≤ x) → expectedPayoff r pref false seq ≤ listMaxAfterNone seq
  | [], _, _ => le_rfl
  | none :: rest, pref, hnn => by
      simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte, listMaxAfterNone]
      have h1 := expectedPayoff_true_le r rest (pref ++ [none])
      have h2 := expectedPayoff_false_le r rest (pref ++ [none])
        (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have hlm : listMaxAfterNone rest ≤ listMax rest := by
        clear h1 h2 hnn
        induction rest with
        | nil => exact le_rfl
        | cons a tl ih =>
            cases a with
            | none => exact le_rfl
            | some p => exact le_trans ih (le_max_right p _)
      have ⟨ht0, ht1⟩ := r.takeP_bounds pref
      nlinarith
  | some p :: rest, pref, hnn => by
      simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte, listMaxAfterNone]
      exact expectedPayoff_false_le r rest (pref ++ [some p])
        (fun x hx => hnn x (List.mem_cons_of_mem _ hx))

private lemma listMaxAfterNone_arrivalSeq {n : ℕ} (X : Fin n → ℝ) (hX : ValidPrices X)
    (σ : Option (Fin n) ≃ Fin (n + 1)) :
    listMaxAfterNone (arrivalSeq X σ) = offlineBest X σ := by
  have hchar : ∀ (pre suf : List (Option ℝ)), none ∉ pre →
      listMaxAfterNone (pre ++ none :: suf) = listMax suf := by
    intro pre suf hno
    induction pre with
    | nil => simp [listMaxAfterNone]
    | cons a tl ih =>
        cases a with
        | none => exact absurd List.mem_cons_self hno
        | some p =>
            simp only [List.cons_append, listMaxAfterNone]
            exact ih (fun h => hno (List.mem_cons_of_mem _ h))
  let t0 := (σ none).val
  have ht0 : t0 < n + 1 := (σ none).isLt
  have hsplit : arrivalSeq X σ =
      ((arrivalSeq X σ).take t0) ++ none :: ((arrivalSeq X σ).drop (t0 + 1)) := by
    have hlen : (arrivalSeq X σ).length = n + 1 := by simp [arrivalSeq]
    have hget : (arrivalSeq X σ)[t0]'(by omega) = none := by
      simp only [arrivalSeq, List.getElem_ofFn]
      have : σ.symm ⟨t0, ht0⟩ = none := by
        apply σ.injective; simp [t0]
      simp [this]
    have htake := List.take_append_getElem (l := arrivalSeq X σ) (i := t0) (h := by omega)
    rw [hget] at htake
    have hfull := (List.take_append_drop (t0 + 1) (arrivalSeq X σ)).symm
    rw [← htake, List.append_assoc, List.singleton_append] at hfull
    exact hfull
  have hno_pre : none ∉ (arrivalSeq X σ).take t0 := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, hget⟩
    have hkt : k < t0 := by
      have := List.length_take_le t0 (arrivalSeq X σ)
      omega
    have hk_lt : k < n + 1 := by omega
    rw [List.getElem_take] at hget
    simp only [arrivalSeq, List.getElem_ofFn] at hget
    cases hc : σ.symm ⟨k, hk_lt⟩ with
    | some j => simp [hc] at hget
    | none =>
        have : (⟨k, hk_lt⟩ : Fin (n + 1)) = σ none := by rw [← hc]; simp
        have := congrArg Fin.val this
        simp at this; omega
  have hmem_suf : ∀ p : ℝ, some p ∈ (arrivalSeq X σ).drop (t0 + 1) ↔
      ∃ i : Fin n, σ none < σ (some i) ∧ X i = p := by
    intro p
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, hget⟩
      have hlen : (arrivalSeq X σ).length = n + 1 := by simp [arrivalSeq]
      have hlen_d : ((arrivalSeq X σ).drop (t0 + 1)).length = n + 1 - (t0 + 1) := by
        simp [hlen]
      have hk_lt : t0 + 1 + k < n + 1 := by omega
      rw [List.getElem_drop] at hget
      simp only [arrivalSeq, List.getElem_ofFn] at hget
      cases hc : σ.symm ⟨t0 + 1 + k, hk_lt⟩ with
      | none => simp [hc] at hget
      | some i =>
          simp [hc] at hget
          refine ⟨i, ?_, hget⟩
          have : σ (some i) = ⟨t0 + 1 + k, hk_lt⟩ := by rw [← hc]; simp
          rw [Fin.lt_def, this]
          simp [t0]; omega
    · rintro ⟨i, hlt, rfl⟩
      have hltv : t0 < (σ (some i)).val := hlt
      let k := (σ (some i)).val - (t0 + 1)
      have hlen : (arrivalSeq X σ).length = n + 1 := by simp [arrivalSeq]
      have hk : k < ((arrivalSeq X σ).drop (t0 + 1)).length := by
        simp [hlen]; omega
      refine ⟨k, hk, ?_⟩
      rw [List.getElem_drop]
      simp only [arrivalSeq, List.getElem_ofFn]
      have heq : (⟨t0 + 1 + k, by omega⟩ : Fin (n + 1)) = σ (some i) := by
        ext; change t0 + 1 + ((σ (some i)).val - (t0 + 1)) = (σ (some i)).val; omega
      simp [heq]
  rw [hsplit, hchar _ _ hno_pre]
  let A : Finset (Fin n) := Finset.univ.filter fun i => σ none < σ (some i)
  by_cases hA : A.Nonempty
  · let i0 : Fin n := A.min' hA
    have hi0_mem : i0 ∈ A := Finset.min'_mem A hA
    have hi0_gt : σ none < σ (some i0) := (Finset.mem_filter.mp hi0_mem).2
    have hi0_min : ∀ j : Fin n, j < i0 → σ (some j) < σ none := by
      intro j hj
      have hj_not : j ∉ A := fun h => not_lt_of_ge (Finset.min'_le A j h) hj
      have hle : σ (some j) ≤ σ none := not_lt.mp fun h => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact lt_of_le_of_ne hle fun heq => by
        have := σ.injective heq; simp at this
    have hoff : offlineBest X σ = X i0 := by
      unfold offlineBest
      rw [Finset.sum_eq_single i0]
      · exact if_pos ⟨hi0_gt, hi0_min⟩
      · intro i _ hne
        have hif : ¬ (σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none) := by
          intro ⟨hgt, hprev⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · exact not_lt_of_ge (Finset.min'_le A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) hlt
          · exact not_lt_of_gt hi0_gt (hprev i0 hgt')
        simp [hif]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hmax : listMax ((arrivalSeq X σ).drop (t0 + 1)) = X i0 := by
      apply le_antisymm
      · rcases listMax_mem_or_zero ((arrivalSeq X σ).drop (t0 + 1)) with hz | hm
        · rw [hz]; exact le_of_lt (hX.1 i0)
        · rcases (hmem_suf _).mp hm with ⟨i, hgt, heq⟩
          rw [← heq]
          exact hX.2.antitone (Finset.min'_le A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
      · exact listMax_ge_of_mem ((hmem_suf (X i0)).mpr ⟨i0, hi0_gt, rfl⟩)
    rw [hmax, hoff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hoff : offlineBest X σ = 0 := by
      unfold offlineBest
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi_not : i ∉ A := by rw [hA]; simp
      have : ¬ (σ none < σ (some i)) := fun h => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [this]
    have hmax : listMax ((arrivalSeq X σ).drop (t0 + 1)) = 0 := by
      rcases listMax_mem_or_zero ((arrivalSeq X σ).drop (t0 + 1)) with hz | hm
      · exact hz
      · rcases (hmem_suf _).mp hm with ⟨i, hgt, _⟩
        have : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [hA] at this; simp at this
    rw [hmax, hoff]

private lemma alg_nonneg_le_opt (n : ℕ) (r : Rule n) (X : Fin n → ℝ) (hX : ValidPrices X) :
    0 ≤ alg r X ∧ alg r X ≤ opt X := by
  have hnn : ∀ σ : Option (Fin n) ≃ Fin (n + 1), ∀ x : ℝ, some x ∈ arrivalSeq X σ → 0 ≤ x := by
    intro σ x hx
    rw [arrivalSeq, List.mem_ofFn] at hx
    rcases hx with ⟨t, ht⟩
    cases hc : σ.symm t with
    | none => simp [hc] at ht
    | some i =>
        simp [hc] at ht
        rw [← ht]
        exact le_of_lt (hX.1 i)
  unfold alg opt
  have hfac : 0 < (Nat.factorial (n + 1) : ℝ) := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun σ _ => expectedPayoff_nonneg r (arrivalSeq X σ) [] false (hnn σ))
      (le_of_lt hfac)
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (le_of_lt hfac)
    calc
      expectedPayoff r [] false (arrivalSeq X σ) ≤ listMaxAfterNone (arrivalSeq X σ) :=
        expectedPayoff_false_le r (arrivalSeq X σ) [] (hnn σ)
      _ = offlineBest X σ := listMaxAfterNone_arrivalSeq X hX σ

private def firstBuyer : List (Option ℝ) → ℝ
  | [] => 0
  | none :: rest => firstBuyer rest
  | some p :: _ => p

private def firstBuyerAfterNone : List (Option ℝ) → ℝ
  | [] => 0
  | none :: rest => firstBuyer rest
  | some _ :: rest => firstBuyerAfterNone rest

private lemma greedy_true (n : ℕ) :
    ∀ (seq pref : List (Option ℝ)),
      expectedPayoff (greedyRule n) pref true seq = firstBuyer seq
  | [], _ => rfl
  | none :: rest, pref => by
      simp only [expectedPayoff, ↓reduceIte, firstBuyer]
      exact greedy_true n rest (pref ++ [none])
  | some p :: rest, pref => by
      simp [expectedPayoff, greedyRule, firstBuyer]

private lemma greedy_false (n : ℕ) :
    ∀ (seq pref : List (Option ℝ)),
      expectedPayoff (greedyRule n) pref false seq = firstBuyerAfterNone seq
  | [], _ => rfl
  | none :: rest, pref => by
      simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte, greedyRule, one_mul, sub_self, zero_mul, add_zero, firstBuyerAfterNone]
      exact greedy_true n rest (pref ++ [none])
  | some p :: rest, pref => by
      simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte, firstBuyerAfterNone]
      exact greedy_false n rest (pref ++ [some p])

private lemma card_adj_event (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
      (σ (some i)).val = (σ none).val + 1).card = Nat.factorial n := by
  have hfib :
      (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
        (σ (some i)).val = (σ none).val + 1).card =
      ∑ k : Fin n,
        (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
          σ none = k.castSucc ∧ σ (some i) = k.succ).card := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
        (σ (some i)).val = (σ none).val + 1)
      (t := (Finset.univ : Finset (Fin n)))
      (f := fun σ => ⟨min (σ none).val (n - 1), by omega⟩)
      (fun _ _ => Finset.mem_univ _)
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hval, hmin⟩
      have hlt : (σ none).val < n := by have := (σ (some i)).isLt; omega
      have hkeq : (σ none).val = k.val := by
        have := congrArg Fin.val hmin; simp at this; omega
      exact ⟨Fin.ext (by simp [hkeq]), Fin.ext (by simp [hval, hkeq])⟩
    · rintro ⟨h0, h1⟩
      have h0v : (σ none).val = k.val := by rw [h0]; rfl
      have h1v : (σ (some i)).val = k.val + 1 := by rw [h1]; rfl
      refine ⟨by omega, Fin.ext ?_⟩
      change min (σ none).val (n - 1) = k.val
      omega
  have hfiber : ∀ k : Fin n,
      (Finset.univ.filter fun σ : Option (Fin n) ≃ Fin (n + 1) =>
        σ none = k.castSucc ∧ σ (some i) = k.succ).card = Nat.factorial (n - 1) := by
    intro k
    have hne_k : k.castSucc ≠ k.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    exact card_equiv_fixing_two none (some i) (by simp) k.castSucc k.succ hne_k
      (by simp; omega) (by rw [Fintype.card_fin]; omega)
  rw [hfib]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_factorial_pred (by omega)]

private lemma greedy_formula (n : ℕ) (X : Fin n → ℝ) (hn : 1 ≤ n) (hX : ValidPrices X) :
    alg (greedyRule n) X = (∑ i : Fin n, X i) / (n + 1 : ℝ) ∧
    opt X ≤ (((n : ℝ) + 1) / 2) * alg (greedyRule n) X := by
  have hseq : ∀ σ : Option (Fin n) ≃ Fin (n + 1),
      firstBuyerAfterNone (arrivalSeq X σ) =
      ∑ i : Fin n, if (σ (some i)).val = (σ none).val + 1 then X i else 0 := by
    intro σ
    have hchar : ∀ (pre suf : List (Option ℝ)), none ∉ pre →
        firstBuyerAfterNone (pre ++ none :: suf) = firstBuyer suf := by
      intro pre suf hno
      induction pre with
      | nil => simp [firstBuyerAfterNone]
      | cons a tl ih =>
          cases a with
          | none => exact absurd List.mem_cons_self hno
          | some p =>
              simp only [List.cons_append, firstBuyerAfterNone]
              exact ih (fun h => hno (List.mem_cons_of_mem _ h))
    let t0 := (σ none).val
    have ht0 : t0 < n + 1 := (σ none).isLt
    have hsplit : arrivalSeq X σ =
        ((arrivalSeq X σ).take t0) ++ none :: ((arrivalSeq X σ).drop (t0 + 1)) := by
      have hlen : (arrivalSeq X σ).length = n + 1 := by simp [arrivalSeq]
      have hget : (arrivalSeq X σ)[t0]'(by omega) = none := by
        simp only [arrivalSeq, List.getElem_ofFn]
        have : σ.symm ⟨t0, ht0⟩ = none := by apply σ.injective; simp [t0]
        simp [this]
      have htake := List.take_append_getElem (l := arrivalSeq X σ) (i := t0) (h := by omega)
      rw [hget] at htake
      have hfull := (List.take_append_drop (t0 + 1) (arrivalSeq X σ)).symm
      rw [← htake, List.append_assoc, List.singleton_append] at hfull
      exact hfull
    have hno_pre : none ∉ (arrivalSeq X σ).take t0 := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨k, hk, hget⟩
      have hkt : k < t0 := by have := List.length_take_le t0 (arrivalSeq X σ); omega
      rw [List.getElem_take] at hget
      simp only [arrivalSeq, List.getElem_ofFn] at hget
      cases hc : σ.symm ⟨k, by omega⟩ with
      | some j => simp [hc] at hget
      | none =>
          have : (⟨k, by omega⟩ : Fin (n + 1)) = σ none := by rw [← hc]; simp
          have := congrArg Fin.val this; simp at this; omega
    rw [hsplit, hchar _ _ hno_pre]
    by_cases hlt : t0 + 1 < n + 1
    · have hlen : (arrivalSeq X σ).length = n + 1 := by simp [arrivalSeq]
      have hhd : (arrivalSeq X σ).drop (t0 + 1) =
          (arrivalSeq X σ)[t0 + 1]'(by omega) :: (arrivalSeq X σ).drop (t0 + 2) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hhd]
      simp only [arrivalSeq, List.getElem_ofFn]
      cases hc : σ.symm ⟨t0 + 1, hlt⟩ with
      | none =>
          have : (⟨t0 + 1, hlt⟩ : Fin (n + 1)) = σ none := by rw [← hc]; simp
          have := congrArg Fin.val this; simp at this
          exact absurd this (Nat.succ_ne_self _)
      | some i0 =>
          simp only [Option.map_some, firstBuyer]
          have hi0 : σ (some i0) = ⟨t0 + 1, hlt⟩ := by rw [← hc]; simp
          rw [Finset.sum_eq_single i0]
          · simp [hi0, t0]
          · intro j _ hne
            have : (σ (some j)).val ≠ t0 + 1 := by
              intro hval
              have heq : σ (some j) = σ (some i0) := by
                rw [hi0]; exact Fin.ext hval
              exact hne (Option.some_injective _ (σ.injective heq))
            simp [this, t0]
          · intro h; exact absurd (Finset.mem_univ i0) h
    · have hlen : (arrivalSeq X σ).length = n + 1 := by simp [arrivalSeq]
      have hdrop : (arrivalSeq X σ).drop (t0 + 1) = [] := by
        apply List.drop_eq_nil_of_le; omega
      rw [hdrop, firstBuyer]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (σ (some i)).val ≠ t0 + 1 := by
        have := (σ (some i)).isLt; omega
      simp [this, t0]
  have halg : alg (greedyRule n) X = (∑ i : Fin n, X i) / (n + 1 : ℝ) := by
    unfold alg
    simp_rw [greedy_false, hseq]
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_adj_event n hn i]
    have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]
    field_simp [hfn, hn1]
  refine ⟨halg, ?_⟩
  rw [opt_formula, halg]
  have hterm : ∀ i : Fin n, X i / (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) ≤ X i / 2 := by
    intro i
    have hxi : 0 ≤ X i := le_of_lt (hX.1 i)
    have hd : (2 : ℝ) ≤ (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (by omega : 1 ≤ i.val + 1) (by omega : 2 ≤ i.val + 2)
    exact div_le_div_of_nonneg_left hxi (by norm_num) hd
  calc
    ∑ i : Fin n, X i / (((i.val + 1) * (i.val + 2) : ℕ) : ℝ)
        ≤ ∑ i : Fin n, X i / 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin n, X i) / 2 := by rw [Finset.sum_div]
    _ = (((n : ℝ) + 1) / 2) * ((∑ i : Fin n, X i) / ((n : ℝ) + 1)) := by
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]

private lemma bucket_close {N : ℕ} (hN : 1 ≤ N) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (heq : min N ⌊(N : ℝ) * u⌋₊ = min N ⌊(N : ℝ) * v⌋₊) :
    |u - v| ≤ 1 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := by positivity
  have hbd : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ((min N ⌊(N : ℝ) * w⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * w ∧
      (N : ℝ) * w ≤ ((min N ⌊(N : ℝ) * w⌋₊ : ℕ) : ℝ) + 1 := by
    intro w hw0 hw1
    by_cases hlt : ⌊(N : ℝ) * w⌋₊ < N
    · rw [min_eq_right (le_of_lt hlt)]
      exact ⟨Nat.floor_le (by positivity), le_of_lt (Nat.lt_floor_add_one _)⟩
    · have hge : N ≤ ⌊(N : ℝ) * w⌋₊ := not_lt.mp hlt
      rw [min_eq_left hge]
      have h1 : (N : ℝ) ≤ (N : ℝ) * w := by
        calc (N : ℝ) ≤ (⌊(N : ℝ) * w⌋₊ : ℝ) := by exact_mod_cast hge
          _ ≤ (N : ℝ) * w := Nat.floor_le (by positivity)
      exact ⟨h1, by nlinarith⟩
  have ⟨hlu, huu⟩ := hbd u hu0 hu1
  have ⟨hlv, hvu⟩ := hbd v hv0 hv1
  have heqR : ((min N ⌊(N : ℝ) * u⌋₊ : ℕ) : ℝ) = ((min N ⌊(N : ℝ) * v⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast heq
  rw [heqR] at hlu huu
  have hdiff : |(N : ℝ) * u - (N : ℝ) * v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : (N : ℝ) * |u - v| ≤ 1 := by
    rwa [← mul_sub, abs_mul, abs_of_pos hNR] at hdiff
  rw [le_div_iff₀ hNR, mul_comm]
  exact hmul

private lemma c2_lower (q : ℝ) (hq : q < 3 / 2) (r : Rule 2) :
    ∃ X : Fin 2 → ℝ, ValidPrices X ∧ q * alg r X < opt X := by
  by_cases hq0 : q ≤ 0
  · let X : Fin 2 → ℝ := ![2, 1]
    have hX : ValidPrices X := ⟨fun i => by fin_cases i <;> norm_num [X], fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [X] at h ⊢⟩
    refine ⟨X, hX, ?_⟩
    have hopt : 0 < opt X := by
      rw [opt_formula, Fin.sum_univ_two]; norm_num [X]
    have halg0 := (alg_nonneg_le_opt 2 r X hX).1
    nlinarith
  · push Not at hq0
    let ε : ℝ := (3 / q - 2) / 4
    have hε : 0 < ε := by
      have : 2 < 3 / q := by rw [lt_div_iff₀ hq0]; linarith
      dsimp [ε]; linarith
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
    let N : ℕ := max 1 N0
    have hN1 : 1 ≤ N := le_max_left 1 N0
    have hNR : (0 : ℝ) < N := by positivity
    have hinvN : 1 / (N : ℝ) ≤ ε := by
      have h1 : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 1 N0)
      rw [div_le_iff₀ hNR]
      have := (div_lt_iff₀ hε).mp h1
      linarith
    let y : Fin (N + 2) → ℝ := fun k => ((N : ℝ) + 2) ^ (N + 1 - k.val)
    let p : ℝ → ℝ := fun x => r.sellP [none] x
    let bucket : Fin (N + 2) → Fin (N + 1) := fun k =>
      ⟨min N ⌊(N : ℝ) * p (y k)⌋₊, by omega⟩
    have hcard : Fintype.card (Fin (N + 1)) < Fintype.card (Fin (N + 2)) := by simp
    obtain ⟨a, b, hab, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
    have hpair : ∃ i j : Fin (N + 2), i < j ∧ bucket i = bucket j := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, hbeq⟩
      · exact ⟨b, a, h, hbeq.symm⟩
    obtain ⟨i, j, hij, hbij⟩ := hpair
    let y1 : ℝ := y i
    let y2 : ℝ := y j
    have hy2_pos : 0 < y2 := by dsimp [y2, y]; positivity
    have hratio : ((N : ℝ) + 2) * y2 ≤ y1 := by
      dsimp [y1, y2, y]
      have hexp : N + 1 - j.val + 1 ≤ N + 1 - i.val := by omega
      calc
        ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (N + 1 - j.val)
            = ((N : ℝ) + 2) ^ (N + 1 - j.val + 1) := by ring
        _ ≤ ((N : ℝ) + 2) ^ (N + 1 - i.val) :=
              pow_le_pow_right₀ (by linarith) hexp
    have hy2_lt_y1 : y2 < y1 := by nlinarith
    have hy2_le_eps : y2 ≤ ε * y1 := by
      have h1 : 1 / ((N : ℝ) + 2) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hNR (by linarith)
      have h2 : y2 ≤ y1 / ((N : ℝ) + 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc y2 ≤ y1 * (1 / ((N : ℝ) + 2)) := by rwa [mul_one_div]
        _ ≤ y1 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ y1 * ε := mul_le_mul_of_nonneg_left hinvN (by linarith)
        _ = ε * y1 := mul_comm _ _
    have hmin_eq : min N ⌊(N : ℝ) * p y1⌋₊ = min N ⌊(N : ℝ) * p y2⌋₊ :=
      congrArg Fin.val hbij
    have hp_close : p y1 - p y2 ≤ ε := by
      have h := bucket_close hN1
        (r.sellP_bounds [none] y1).1 (r.sellP_bounds [none] y1).2
        (r.sellP_bounds [none] y2).1 (r.sellP_bounds [none] y2).2 hmin_eq
      linarith [(abs_le.mp h).2]
    let X : Fin 2 → ℝ := ![y1, y2]
    have hX : ValidPrices X := ⟨fun k => by fin_cases k <;> simp [X] <;> linarith,
      fun u v huv => by
        fin_cases u <;> fin_cases v <;> simp [X] at huv ⊢
        exact hy2_lt_y1⟩
    refine ⟨X, hX, ?_⟩
    -- Enumerate all 6 bijections Option (Fin 2) ≃ Fin 3 via Equiv.Perm (Fin 3)
    let e0 : Option (Fin 2) ≃ Fin 3 :=
      { toFun := fun o => match o with | none => 0 | some 0 => 1 | some 1 => 2
        invFun := fun k => match k.val with | 0 => none | 1 => some 0 | _ => some 1
        left_inv := fun o => by cases o with | none => rfl | some k => fin_cases k <;> rfl
        right_inv := fun k => by fin_cases k <;> rfl }
    have hsum6 :
        ∑ σ : Option (Fin 2) ≃ Fin 3, expectedPayoff r [] false (arrivalSeq X σ) =
        ∑ π : Equiv.Perm (Fin 3), expectedPayoff r [] false (arrivalSeq X (e0.trans π)) :=
      Fintype.sum_equiv
        { toFun := fun σ => e0.symm.trans σ
          invFun := fun π => e0.trans π
          left_inv := fun σ => by ext o; simp
          right_inv := fun π => by ext k; simp }
        _ _ (fun σ => by congr 2; ext o; simp)
    have hterm_bd : ∀ π : Equiv.Perm (Fin 3),
        expectedPayoff r [] false (arrivalSeq X (e0.trans π)) ≤
          if π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 then p y1 * y1 + (1 - p y1) * y2
          else if π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1 then p y2 * y2 + (1 - p y2) * y1
          else if π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2 then y2
          else if π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 then y1
          else 0 := by
      intro π
      have hs01 := r.sellP_bounds [none, some y1] y2
      have hs10 := r.sellP_bounds [none, some y2] y1
      have hs0b := r.sellP_bounds [some y1, none] y2
      have hs1b := r.sellP_bounds [some y2, none] y1
      have ht0 := r.takeP_bounds []
      have ht1 := r.takeP_bounds [some y1]
      have ht2 := r.takeP_bounds [some y2]
      have hp1 := r.sellP_bounds [none] y1
      have hp2 := r.sellP_bounds [none] y2
      have hlist : arrivalSeq X (e0.trans π) =
          [((e0.trans π).symm 0).map X, ((e0.trans π).symm 1).map X, ((e0.trans π).symm 2).map X] := by
        simp [arrivalSeq, List.ofFn_succ]
      have hinv : ∀ (a b c : Fin 3), π 0 = a → π 1 = b → π 2 = c →
          (e0.trans π).symm a = none ∧ (e0.trans π).symm b = some 0 ∧ (e0.trans π).symm c = some 1 := by
        intro a b c ha hb hc
        refine ⟨(e0.trans π).symm_apply_eq.mpr ?_, (e0.trans π).symm_apply_eq.mpr ?_, (e0.trans π).symm_apply_eq.mpr ?_⟩
        · exact ha.symm
        · exact hb.symm
        · exact hc.symm
      generalize h0 : π 0 = v0
      generalize h1 : π 1 = v1
      generalize h2 : π 2 = v2
      fin_cases v0 <;> fin_cases v1 <;> fin_cases v2
      all_goals try (exfalso; first | (have := π.injective (h0.trans h1.symm); simp at this) | (have := π.injective (h0.trans h2.symm); simp at this) | (have := π.injective (h1.trans h2.symm); simp at this))
      · -- 0, 1, 2
        obtain ⟨ha, hb, hc⟩ := hinv 0 1 2 h0 h1 h2
        rw [hlist, ha, hb, hc]; simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.map_some, Matrix.cons_val_zero, Matrix.cons_val_one,
          List.nil_append, List.singleton_append, mul_zero, add_zero, X, p]
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, and_self, ↓reduceIte]
        have hy1_nn : 0 ≤ y1 := by linarith
        have hy2_nn : 0 ≤ y2 := by linarith
        have h1m : 0 ≤ 1 - r.sellP [none] y1 := sub_nonneg.mpr hp1.2
        have h1t : 0 ≤ 1 - r.takeP [] := sub_nonneg.mpr ht0.2
        have hterm1 : r.sellP [none, some y1] y2 * y2 ≤ y2 :=
          by simpa using mul_le_mul_of_nonneg_right hs01.2 hy2_nn
        have hmid : r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * (r.sellP [none, some y1] y2 * y2) ≤
            r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * y2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm1 h1m)
        have hnn : 0 ≤ r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * y2 :=
          add_nonneg (mul_nonneg hp1.1 hy1_nn) (mul_nonneg h1m hy2_nn)
        calc
          r.takeP [] * (r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * (r.sellP [none, some y1] y2 * y2))
              ≤ r.takeP [] * (r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * y2) :=
                mul_le_mul_of_nonneg_left hmid ht0.1
          _ ≤ 1 * (r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * y2) :=
                mul_le_mul_of_nonneg_right ht0.2 hnn
          _ = r.sellP [none] y1 * y1 + (1 - r.sellP [none] y1) * y2 := one_mul _
      · -- 0, 2, 1
        obtain ⟨ha, hb, hc⟩ := hinv 0 2 1 h0 h1 h2
        rw [hlist, ha, hb, hc]; simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.map_some, Matrix.cons_val_zero, Matrix.cons_val_one,
          List.nil_append, List.singleton_append, mul_zero, add_zero, X, p]
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, and_self, Fin.reduceEq, and_false, false_and, ↓reduceIte]
        have hy1_nn : 0 ≤ y1 := by linarith
        have hy2_nn : 0 ≤ y2 := by linarith
        have h1m : 0 ≤ 1 - r.sellP [none] y2 := sub_nonneg.mpr hp2.2
        have hterm1 : r.sellP [none, some y2] y1 * y1 ≤ y1 :=
          by simpa using mul_le_mul_of_nonneg_right hs10.2 hy1_nn
        have hmid : r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * (r.sellP [none, some y2] y1 * y1) ≤
            r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * y1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm1 h1m)
        have hnn : 0 ≤ r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * y1 :=
          add_nonneg (mul_nonneg hp2.1 hy2_nn) (mul_nonneg h1m hy1_nn)
        calc
          r.takeP [] * (r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * (r.sellP [none, some y2] y1 * y1))
              ≤ r.takeP [] * (r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * y1) :=
                mul_le_mul_of_nonneg_left hmid ht0.1
          _ ≤ 1 * (r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * y1) :=
                mul_le_mul_of_nonneg_right ht0.2 hnn
          _ = r.sellP [none] y2 * y2 + (1 - r.sellP [none] y2) * y1 := one_mul _
      · -- 1, 0, 2
        obtain ⟨ha, hb, hc⟩ := hinv 1 0 2 h0 h1 h2
        rw [hlist, ha, hb, hc]; simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.map_some, Matrix.cons_val_zero, Matrix.cons_val_one,
          List.nil_append, List.singleton_append, mul_zero, add_zero, X]
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, and_self, Fin.reduceEq, and_false, false_and, ↓reduceIte]
        have hy2_nn : 0 ≤ y2 := by linarith
        calc
          r.takeP [some y1] * (r.sellP [some y1, none] y2 * y2)
              ≤ r.takeP [some y1] * y2 := mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hs0b.2 hy2_nn) ht1.1
          _ ≤ 1 * y2 := mul_le_mul_of_nonneg_right ht1.2 hy2_nn
          _ = y2 := one_mul _
      · -- 1, 2, 0  (arrival order: y2, none, y1 -> <= y1)
        obtain ⟨ha, hb, hc⟩ := hinv 1 2 0 h0 h1 h2
        rw [hlist, ha, hb, hc]; simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.map_some, Matrix.cons_val_zero, Matrix.cons_val_one,
          List.nil_append, List.singleton_append, mul_zero, add_zero, X]
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, and_self, Fin.reduceEq, and_false, false_and, ↓reduceIte]
        have hy1_nn : 0 ≤ y1 := by linarith
        calc
          r.takeP [some y2] * (r.sellP [some y2, none] y1 * y1)
              ≤ r.takeP [some y2] * y1 := mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hs1b.2 hy1_nn) ht2.1
          _ ≤ 1 * y1 := mul_le_mul_of_nonneg_right ht2.2 hy1_nn
          _ = y1 := one_mul _
      · -- 2, 0, 1  (arrival order: y1, y2, none -> 0)
        obtain ⟨ha, hb, hc⟩ := hinv 2 0 1 h0 h1 h2
        rw [hlist, ha, hb, hc]; simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.map_some, mul_zero, add_zero,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_false, false_and, le_refl]
      · -- 2, 1, 0
        obtain ⟨ha, hb, hc⟩ := hinv 2 1 0 h0 h1 h2
        rw [hlist, ha, hb, hc]; simp only [expectedPayoff, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some, mul_zero, add_zero, h0, h1, h2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_false, false_and, le_refl]
    have hsum_ub :
        ∑ π : Equiv.Perm (Fin 3), expectedPayoff r [] false (arrivalSeq X (e0.trans π)) ≤
        (2 + p y1 - p y2) * y1 + (2 - p y1 + p y2) * y2 := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 3)))) fun π _ => hterm_bd π
      let f : Equiv.Perm (Fin 3) → ℝ := fun π =>
        if π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 then p y1 * y1 + (1 - p y1) * y2
        else if π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1 then p y2 * y2 + (1 - p y2) * y1
        else if π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2 then y2
        else if π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 then y1
        else 0
      have h2 : ∑ π : Equiv.Perm (Fin 3), f π =
          (2 + p y1 - p y2) * y1 + (2 - p y1 + p y2) * y2 := by
        let p012 : Equiv.Perm (Fin 3) := 1
        let p021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        let p102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        let p201 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
        have hsub : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
            π ∉ ({p012, p021, p102, p201} : Finset (Equiv.Perm (Fin 3))) → f π = 0 := by
          intro π _ hnot
          have hne : π ≠ p012 ∧ π ≠ p021 ∧ π ≠ p102 ∧ π ≠ p201 := by
            simpa [not_or] using hnot
          dsimp [f]
          split_ifs with c1 c2 c3 c4
          · exfalso; apply hne.1; exact Equiv.ext fun k => by fin_cases k <;> simp [p012, c1.1, c1.2.1, c1.2.2]
          · exfalso; apply hne.2.1; exact Equiv.ext fun k => by fin_cases k <;> (simp [p021, c2.1, c2.2.1, c2.2.2]; try decide)
          · exfalso; apply hne.2.2.1; exact Equiv.ext fun k => by fin_cases k <;> (simp [p102, c3.1, c3.2.1, c3.2.2]; try decide)
          · exfalso; apply hne.2.2.2; exact Equiv.ext fun k => by fin_cases k <;> (simp [p201, c4.1, c4.2.1, c4.2.2]; try decide)
          · rfl
        rw [← Finset.sum_subset (Finset.subset_univ {p012, p021, p102, p201}) hsub]
        have hd1 : p012 ∉ ({p021, p102, p201} : Finset _) := by decide
        have hd2 : p021 ∉ ({p102, p201} : Finset _) := by decide
        have hd3 : p102 ∉ ({p201} : Finset _) := by decide
        rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
        have v1 : f p012 = p y1 * y1 + (1 - p y1) * y2 := by
          dsimp [f]; rw [if_pos (by decide)]
        have v2 : f p021 = p y2 * y2 + (1 - p y2) * y1 := by
          dsimp [f]; rw [if_neg (by decide), if_pos (by decide)]
        have v3 : f p102 = y2 := by
          dsimp [f]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        have v4 : f p201 = y1 := by
          dsimp [f]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        rw [v1, v2, v3, v4]; ring
      exact le_trans h1 (le_of_eq h2)
    have hp1 := r.sellP_bounds [none] y1
    have hp2 := r.sellP_bounds [none] y2
    have h6alg : 6 * alg r X ≤ (2 + 4 * ε) * y1 := by
      unfold alg
      rw [hsum6]
      have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfac]
      have hmul : 6 * ((∑ π : Equiv.Perm (Fin 3), expectedPayoff r [] false (arrivalSeq X (e0.trans π))) / 6) =
          ∑ π : Equiv.Perm (Fin 3), expectedPayoff r [] false (arrivalSeq X (e0.trans π)) := by ring
      rw [hmul]
      nlinarith
    have h6opt : 6 * opt X = 3 * y1 + y2 := by
      rw [opt_formula, Fin.sum_univ_two]; simp [X]; ring
    have h24 : (2 + 4 * ε) * y1 = (3 / q) * y1 := by dsimp [ε]; ring
    rw [h24] at h6alg
    have hlt : q * (6 * alg r X) < q * (6 * opt X / q) := by
      have hq3 : q * ((3 / q) * y1) = 3 * y1 := by field_simp [ne_of_gt hq0]
      have hqo : q * (6 * opt X / q) = 6 * opt X := by field_simp [ne_of_gt hq0]
      have := mul_le_mul_of_nonneg_left h6alg (le_of_lt hq0)
      linarith
    have hqo : q * (6 * opt X / q) = 6 * opt X := by field_simp [ne_of_gt hq0]
    rw [hqo] at hlt
    linarith

theorem OMA.solution : type_of% @OMA.S_finance_secretary_trading_weak_ratio.main := by
  refine ⟨opt_formula, alg_nonneg_le_opt, ?_, ?_, ?_⟩
  · intro n X hn hX
    exact greedy_formula n X hn hX
  · intro X hX
    have hg := (greedy_formula 1 X le_rfl hX).1
    rw [opt_formula, hg, Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num
  · refine ⟨fun X hX => ?_, c2_lower⟩
    have hg := (greedy_formula 2 X (by omega) hX).2
    norm_num at hg
    exact hg
