import OMAStatements.S_mo_491212

/-!
# Sampling finite preorders

The reduction and the proof of rigidity are from the merged
Open Math Agents PRs #191747 and #272085, respectively.
The remaining asymptotic enumeration is proved in namespace KR.
Removing vertices of low cover degree gives a recurrence. For the
remaining orders, the triangle-free cover graph admits a short
description by a set of tested edges and a subset of a container.
Stability gives a cut with few internal edges whenever the container
is large. A directed two-step forces the directions around a square,
so on typical cuts one bit per row suffices to orient the cross edges.
Summing their counts over the named middle set gives the normalizer.
The estimates hc and hf bound exceptional cuts and orders with no
suitable cut, respectively.
-/

namespace OMA.R_mo_491212_R1

open Filter OMA.S_mo_491212
open scoped BigOperators

/-- Almost all sampled 3-layer pairs `(L, S)` yield distinct partial orders: the cardinality of
the image of `relationFromLayers` is asymptotically equal to `normalizer n`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
        (normalizer n : ℝ))
    Filter.atTop (nhds 1)

/-- Kleitman-Rothschild asymptotic enumeration of finite partial orders: the number of labeled
partial orders on `n` elements is asymptotically equal to `normalizer n`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ => (partialOrderCount n : ℝ) / (normalizer n : ℝ))
    Filter.atTop (nhds 1)

section

/-! ### Part 1: Stirling decomposition of finite preorders -/

private lemma card_partialOrder_congr {α β : Type*} (e : α ≃ β) :
    Nat.card {R : α → α → Bool //
      ((∀ x, R x x = true) ∧ ∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      ∀ x y, R x y = true → R y x = true → x = y} =
    Nat.card {R : β → β → Bool //
      ((∀ x, R x x = true) ∧ ∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      ∀ x y, R x y = true → R y x = true → x = y} := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨R, hR⟩ => ⟨fun x y => R (e.symm x) (e.symm y),
        ⟨⟨fun x => hR.1.1 _, fun x y z hxy hyz => hR.1.2 _ _ _ hxy hyz⟩,
         fun x y hxy hyx => by
           have := hR.2 _ _ hxy hyx
           exact e.symm.injective this⟩⟩
      invFun := fun ⟨R, hR⟩ => ⟨fun x y => R (e x) (e y),
        ⟨⟨fun x => hR.1.1 _, fun x y z hxy hyz => hR.1.2 _ _ _ hxy hyz⟩,
         fun x y hxy hyx => by
           have := hR.2 _ _ hxy hyx
           exact e.injective this⟩⟩
      left_inv := fun ⟨R, _⟩ => by
        ext x y
        simp
      right_inv := fun ⟨R, _⟩ => by
        ext x y
        simp }

private lemma finite_setoid (n : ℕ) : Finite (Setoid (Fin n)) :=
  Finite.of_injective (fun s : Setoid (Fin n) => s.r)
    (fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

private lemma card_preorder_fiber {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} =
    partialOrderCount (Nat.card (Quotient s)) := by
  classical
  have h1 :
      Nat.card {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} =
      Nat.card {P : Quotient s → Quotient s → Bool //
        ((∀ x, P x x = true) ∧ ∀ x y z, P x y = true → P y z = true → P x z = true) ∧
        ∀ x y, P x y = true → P y x = true → x = y} := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨R, hRpre, hRs⟩ =>
          ⟨fun a b => R a.out b.out,
            ⟨⟨fun a => hRpre.1 a.out, fun a b c hab hbc => hRpre.2 _ _ _ hab hbc⟩,
             fun a b hab hba => by
               have hs : s.r a.out b.out := (hRs _ _).mpr ⟨hab, hba⟩
               exact (Quotient.out_eq a).symm.trans ((Quotient.sound hs).trans (Quotient.out_eq b))⟩⟩
        invFun := fun ⟨P, hP⟩ =>
          ⟨fun x y => P (Quotient.mk s x) (Quotient.mk s y),
            ⟨⟨fun x => hP.1.1 _, fun x y z hxy hyz => hP.1.2 _ _ _ hxy hyz⟩,
             fun x y => by
               constructor
               · intro h
                 have hq : Quotient.mk s x = Quotient.mk s y := Quotient.sound h
                 dsimp only
                 rw [hq]
                 exact ⟨hP.1.1 _, hP.1.1 _⟩
               · rintro ⟨hxy, hyx⟩
                 exact Quotient.exact (hP.2 _ _ hxy hyx)⟩⟩
        left_inv := fun ⟨R, hRpre, hRs⟩ => by
          apply Subtype.ext
          funext x y
          have hx := (hRs _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s x)))
          have hy := (hRs _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s y)))
          apply Bool.eq_iff_iff.mpr
          exact ⟨fun h => hRpre.2 _ _ _ hx.2 (hRpre.2 _ _ _ h hy.1),
                 fun h => hRpre.2 _ _ _ hx.1 (hRpre.2 _ _ _ h hy.2)⟩
        right_inv := fun ⟨P, _⟩ => by
          apply Subtype.ext
          funext a b
          simp only [Quotient.out_eq] }
  rw [h1]
  have : Finite (Quotient s) := Quotient.finite s
  exact card_partialOrder_congr (Finite.equivFin (Quotient s))

private lemma card_setoid_quotient_eq (n k : ℕ) :
    Nat.card {s : Setoid (Fin n) // Nat.card (Quotient s) = k} = Nat.stirlingSecond n k := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_self]
      have : Unique {s : Setoid (Fin 0) // Nat.card (Quotient s) = 0} :=
        { default := ⟨⟨fun x _ => Fin.elim0 x, ⟨fun x => Fin.elim0 x, fun {x} _ => Fin.elim0 x,
            fun {x} _ _ => Fin.elim0 x⟩⟩, by
              have : IsEmpty (Quotient (⟨fun x _ => Fin.elim0 x, ⟨fun x => Fin.elim0 x,
                fun {x} _ => Fin.elim0 x, fun {x} _ _ => Fin.elim0 x⟩⟩ : Setoid (Fin 0))) :=
                ⟨fun q => q.inductionOn Fin.elim0⟩
              exact Nat.card_of_isEmpty⟩
          uniq := fun ⟨s, _⟩ => by
            apply Subtype.ext
            ext x
            exact Fin.elim0 x }
      exact Nat.card_unique
    | succ k =>
      simp only [Nat.stirlingSecond_zero_succ]
      have : IsEmpty {s : Setoid (Fin 0) // Nat.card (Quotient s) = k + 1} :=
        ⟨fun ⟨s, hs⟩ => by
          have : IsEmpty (Quotient s) := ⟨fun q => q.inductionOn Fin.elim0⟩
          rw [Nat.card_of_isEmpty] at hs
          omega⟩
      exact Nat.card_of_isEmpty
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_succ_zero]
      have : IsEmpty {s : Setoid (Fin (n + 1)) // Nat.card (Quotient s) = 0} :=
        ⟨fun ⟨s, hs⟩ => by
          have : Nonempty (Quotient s) := ⟨Quotient.mk s 0⟩
          have : Finite (Quotient s) := Quotient.finite s
          have hpos : 0 < Nat.card (Quotient s) := Nat.card_pos
          omega⟩
      exact Nat.card_of_isEmpty
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ, ← ih k, ← ih (k + 1)]
      have : Finite (Setoid (Fin n)) := finite_setoid n
      let T := {s : Setoid (Fin (n + 1)) // Nat.card (Quotient s) = k + 1}
      let A := {s : Setoid (Fin n) // Nat.card (Quotient s) = k}
      let B := Σ s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1}, Quotient s.1
      have hB : Nat.card B = (k + 1) * Nat.card {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1} := by
        have : Fintype {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1} := Fintype.ofFinite _
        have : ∀ s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1}, Fintype (Quotient s.1) :=
          fun s => Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hsum : ∑ s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1},
            Fintype.card (Quotient s.1) =
            ∑ _s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1}, (k + 1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Nat.card_eq_fintype_card, s.2]
        rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
      rw [← hB]
      have hsum_card : Nat.card (B ⊕ A) = Nat.card B + Nat.card A := by
        have : Fintype B := Fintype.ofFinite _
        have : Fintype A := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      rw [← hsum_card]
      refine Nat.card_congr ?_
      let restrict (s : Setoid (Fin (n + 1))) : Setoid (Fin n) :=
        { r := fun i j => s.r i.castSucc j.castSucc
          iseqv := ⟨fun i => s.refl _, fun h => s.symm h, fun h1 h2 => s.trans h1 h2⟩ }
      let rNew (s' : Setoid (Fin n)) (x y : Fin (n + 1)) : Prop :=
        Fin.lastCases
          (Fin.lastCases True (fun _ => False) y)
          (fun i => Fin.lastCases False (fun j => s'.r i j) y) x
      let extendNew (s' : Setoid (Fin n)) : Setoid (Fin (n + 1)) :=
        { r := rNew s'
          iseqv := ⟨fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp [rNew]
              · simp [rNew],
            fun {x y} h => by
              dsimp only [rNew] at h ⊢
              revert h
              refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
              · simp
              · simp
              · simp
              · simp only [Fin.lastCases_castSucc]; exact fun h => s'.symm h,
            fun {x y z} h1 h2 => by
              dsimp only [rNew] at h1 h2 ⊢
              revert h1 h2
              refine Fin.lastCases ?_ (fun i => ?_) x <;>
                refine Fin.lastCases ?_ (fun j => ?_) y <;>
                refine Fin.lastCases ?_ (fun l => ?_) z <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              · intro _ _; trivial
              · intro _ h; exact h
              · intro h _; exact False.elim h
              · intro h _; exact False.elim h
              · intro h _; exact False.elim h
              · intro h _; exact False.elim h
              · intro _ h; exact False.elim h
              · exact fun h1 h2 => s'.trans h1 h2⟩ }
      let rJoin (s' : Setoid (Fin n)) (c : Quotient s') (x y : Fin (n + 1)) : Prop :=
        Fin.lastCases
          (Fin.lastCases True (fun j => Quotient.mk s' j = c) y)
          (fun i => Fin.lastCases (Quotient.mk s' i = c) (fun j => s'.r i j) y) x
      let extendJoin (s' : Setoid (Fin n)) (c : Quotient s') : Setoid (Fin (n + 1)) :=
        { r := rJoin s' c
          iseqv := ⟨fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp [rJoin]
              · simp [rJoin],
            fun {x y} h => by
              dsimp only [rJoin] at h ⊢
              revert h
              refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              · exact id
              · exact id
              · exact id
              · exact fun h => s'.symm h,
            fun {x y z} h1 h2 => by
              dsimp only [rJoin] at h1 h2 ⊢
              revert h1 h2
              refine Fin.lastCases ?_ (fun i => ?_) x <;>
                refine Fin.lastCases ?_ (fun j => ?_) y <;>
                refine Fin.lastCases ?_ (fun l => ?_) z <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              · intro _ _; trivial
              · intro _ h; exact h
              · intro _ _; trivial
              · intro h1 h2; exact (Quotient.sound h2).symm.trans h1
              · intro h _; exact h
              · intro h1 h2; exact Quotient.exact (h1.trans h2.symm)
              · intro h1 h2; exact (Quotient.sound h1).trans h2
              · exact fun h1 h2 => s'.trans h1 h2⟩ }
      have hcard_new : ∀ s' : Setoid (Fin n),
          Nat.card (Quotient (extendNew s')) = Nat.card (Quotient s') + 1 := by
        intro s'
        have : Fintype (Quotient s') := Fintype.ofFinite _
        have : Fintype (Quotient (extendNew s')) := Fintype.ofFinite _
        have heq : Quotient (extendNew s') ≃ Option (Quotient s') :=
          { toFun := Quotient.lift
              (fun x => Fin.lastCases none (fun i => some (Quotient.mk s' i)) x)
              (fun x y h => by
                change rNew s' x y at h
                dsimp only [rNew] at h
                revert h
                refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
                  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
                · intro _; trivial
                · intro h; exact False.elim h
                · intro h; exact False.elim h
                · intro h; exact congrArg some (Quotient.sound h))
            invFun := fun o => o.elim (Quotient.mk (extendNew s') (Fin.last n))
              (Quotient.lift (fun i => Quotient.mk (extendNew s') i.castSucc)
                (fun i j h => Quotient.sound (by
                  change rNew s' i.castSucc j.castSucc
                  dsimp only [rNew]
                  simpa only [Fin.lastCases_castSucc] using h)))
            left_inv := fun q => Quotient.inductionOn q fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x <;> simp
            right_inv := fun o => by
              cases o with
              | none => simp
              | some q => exact Quotient.inductionOn q fun i => by simp }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
      have hcard_join : ∀ (s' : Setoid (Fin n)) (c : Quotient s'),
          Nat.card (Quotient (extendJoin s' c)) = Nat.card (Quotient s') := by
        intro s' c
        refine Nat.card_congr ?_
        exact
          { toFun := Quotient.lift
              (fun x => Fin.lastCases c (fun i => Quotient.mk s' i) x)
              (fun x y h => by
                change rJoin s' c x y at h
                dsimp only [rJoin] at h
                revert h
                refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
                  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
                · intro _; trivial
                · intro h; exact h.symm
                · intro h; exact h
                · intro h; exact Quotient.sound h)
            invFun := Quotient.lift (fun i => Quotient.mk (extendJoin s' c) i.castSucc)
              (fun i j h => Quotient.sound (by
                change rJoin s' c i.castSucc j.castSucc
                dsimp only [rJoin]
                simpa only [Fin.lastCases_castSucc] using h))
            left_inv := fun q => Quotient.inductionOn q fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp only [Quotient.lift_mk, Fin.lastCases_last]
                refine Quotient.inductionOn c fun i => ?_
                exact Quotient.sound (by
                  change rJoin s' (Quotient.mk s' i) i.castSucc (Fin.last n)
                  dsimp only [rJoin]
                  simp only [Fin.lastCases_castSucc, Fin.lastCases_last])
              · simp
            right_inv := fun q => Quotient.inductionOn q fun i => by simp }
      have hrec_new : ∀ (s : Setoid (Fin (n + 1))),
          (¬ ∃ i : Fin n, s.r i.castSucc (Fin.last n)) → extendNew (restrict s) = s := by
        intro s hno
        ext x y
        change rNew (restrict s) x y ↔ s.r x y
        dsimp only [rNew]
        refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        · exact ⟨fun _ => s.refl _, fun _ => trivial⟩
        · exact ⟨False.elim, fun h => hno ⟨j, s.symm h⟩⟩
        · exact ⟨False.elim, fun h => hno ⟨i, h⟩⟩
        · exact Iff.rfl
      have hrec_join : ∀ (s : Setoid (Fin (n + 1))) (i₀ : Fin n),
          s.r i₀.castSucc (Fin.last n) →
          extendJoin (restrict s) (Quotient.mk (restrict s) i₀) = s := by
        intro s i₀ hi₀
        ext x y
        change rJoin (restrict s) (Quotient.mk (restrict s) i₀) x y ↔ s.r x y
        dsimp only [rJoin]
        refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        · exact ⟨fun _ => s.refl _, fun _ => trivial⟩
        · constructor
          · intro h
            have h1 : (restrict s).r j i₀ := Quotient.exact h
            exact s.symm (s.trans h1 hi₀)
          · intro h
            exact Quotient.sound (show (restrict s).r j i₀ from s.trans (s.symm h) (s.symm hi₀))
        · constructor
          · intro h
            have h1 : (restrict s).r i i₀ := Quotient.exact h
            exact s.trans h1 hi₀
          · intro h
            exact Quotient.sound (show (restrict s).r i i₀ from s.trans h (s.symm hi₀))
        · exact Iff.rfl
      exact
        { toFun := fun ⟨s, hs⟩ =>
            if h : ∃ i : Fin n, s.r i.castSucc (Fin.last n) then
              let i₀ := Classical.choose h
              have hi₀ : s.r i₀.castSucc (Fin.last n) := Classical.choose_spec h
              have heq : extendJoin (restrict s) (Quotient.mk (restrict s) i₀) = s :=
                hrec_join s i₀ hi₀
              Sum.inl ⟨⟨restrict s, by rw [← hcard_join (restrict s) (Quotient.mk (restrict s) i₀), heq, hs]⟩,
                Quotient.mk (restrict s) i₀⟩
            else
              have heq : extendNew (restrict s) = s := hrec_new s h
              Sum.inr ⟨restrict s, by
                have hc := hcard_new (restrict s)
                rw [heq, hs] at hc
                omega⟩
          invFun := fun z =>
            match z with
            | Sum.inl ⟨⟨s', hs'⟩, c⟩ => ⟨extendJoin s' c, by rw [hcard_join, hs']⟩
            | Sum.inr ⟨s', hs'⟩ => ⟨extendNew s', by rw [hcard_new, hs']⟩
          left_inv := fun ⟨s, hs⟩ => by
            by_cases h : ∃ i : Fin n, s.r i.castSucc (Fin.last n)
            · simp only [dif_pos h]
              apply Subtype.ext
              exact hrec_join s (Classical.choose h) (Classical.choose_spec h)
            · simp only [dif_neg h]
              apply Subtype.ext
              exact hrec_new s h
          right_inv := fun z => by
            cases z with
            | inl p =>
              rcases p with ⟨⟨s', hs'⟩, c⟩
              have hex : ∃ i : Fin n, (extendJoin s' c).r i.castSucc (Fin.last n) := by
                refine Quotient.inductionOn c fun i => ⟨i, by
                  change rJoin s' (Quotient.mk s' i) i.castSucc (Fin.last n)
                  dsimp only [rJoin]
                  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]⟩
              simp only [dif_pos hex]
              have hres : restrict (extendJoin s' c) = s' := by
                ext i j
                change rJoin s' c i.castSucc j.castSucc ↔ s'.r i j
                dsimp only [rJoin]
                simp only [Fin.lastCases_castSucc]
              have hspec : (extendJoin s' c).r (Classical.choose hex).castSucc (Fin.last n) :=
                Classical.choose_spec hex
              have hmk : Quotient.mk s' (Classical.choose hex) = c := by
                change rJoin s' c (Classical.choose hex).castSucc (Fin.last n) at hspec
                dsimp only [rJoin] at hspec
                simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using hspec
              congr 1
              refine Sigma.ext (Subtype.ext hres) ?_
              have hq : HEq (Quotient.mk (restrict (extendJoin s' c)) (Classical.choose hex))
                  (Quotient.mk s' (Classical.choose hex)) := by
                congr
              exact hq.trans (heq_of_eq hmk)
            | inr p =>
              rcases p with ⟨s', hs'⟩
              have hno : ¬ ∃ i : Fin n, (extendNew s').r i.castSucc (Fin.last n) := by
                rintro ⟨i, hi⟩
                change rNew s' i.castSucc (Fin.last n) at hi
                dsimp only [rNew] at hi
                simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hi
              simp only [dif_neg hno]
              congr 1
              apply Subtype.ext
              ext i j
              change rNew s' i.castSucc j.castSucc ↔ s'.r i j
              dsimp only [rNew]
              simp only [Fin.lastCases_castSucc] }

private lemma preorderCount_eq_sum (n : ℕ) :
    preorderCount n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * partialOrderCount k := by
  classical
  have : Finite (Setoid (Fin n)) := finite_setoid n
  have : Fintype (Setoid (Fin n)) := Fintype.ofFinite _
  let toSetoid (R : {R : Rel n // IsPreorder R}) : Setoid (Fin n) :=
    { r := fun x y => R.1 x y = true ∧ R.1 y x = true
      iseqv := ⟨fun x => ⟨R.2.1 x, R.2.1 x⟩,
        fun h => ⟨h.2, h.1⟩,
        fun h1 h2 => ⟨R.2.2 _ _ _ h1.1 h2.1, R.2.2 _ _ _ h2.2 h1.2⟩⟩ }
  have h1 : preorderCount n =
      ∑ s : Setoid (Fin n),
        Nat.card {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} := by
    unfold preorderCount
    have heq : {R : Rel n // IsPreorder R} ≃
        Σ s : Setoid (Fin n),
          {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} :=
      { toFun := fun R => ⟨toSetoid R, ⟨R.1, R.2, fun _ _ => Iff.rfl⟩⟩
        invFun := fun ⟨_, R, hR, _⟩ => ⟨R, hR⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, R, hR, hs⟩ => by
          have hseq : toSetoid ⟨R, hR⟩ = s := by
            ext x y
            exact (hs x y).symm
          exact Sigma.ext hseq (by cases hseq; rfl) }
    rw [Nat.card_congr heq]
    have : ∀ s : Setoid (Fin n),
        Fintype {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} :=
      fun _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.card_eq_fintype_card]
  have h2 : preorderCount n = ∑ s : Setoid (Fin n), partialOrderCount (Nat.card (Quotient s)) := by
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => card_preorder_fiber s
  rw [h2]
  have hle : ∀ s : Setoid (Fin n), Nat.card (Quotient s) ∈ Finset.range (n + 1) := by
    intro s
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hsurj : Function.Surjective (Quotient.mk s) := Quotient.mk_surjective
    have hcard := Nat.card_le_card_of_surjective (Quotient.mk s) hsurj
    simpa [Nat.card_fin] using hcard
  rw [← Finset.sum_fiberwise_of_maps_to (fun s _ => hle s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ s ∈ Finset.univ.filter (fun s : Setoid (Fin n) => Nat.card (Quotient s) = k),
      partialOrderCount (Nat.card (Quotient s)) =
      ∑ _s ∈ Finset.univ.filter (fun s : Setoid (Fin n) => Nat.card (Quotient s) = k),
      partialOrderCount k := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← card_setoid_quotient_eq n k, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Part 2: Normalization of `samplingMass` -/

private lemma optionalPairs_card {n : ℕ} (L : Layering n) :
    (optionalPairs L).card =
      (Finset.univ.filter fun x : Fin n => L x = 1).card *
      (n - (Finset.univ.filter fun x : Fin n => L x = 1).card) := by
  let A := Finset.univ.filter (fun x : Fin n => L x = 0)
  let M := Finset.univ.filter (fun x : Fin n => L x = 1)
  let C := Finset.univ.filter (fun x : Fin n => L x = 2)
  have hopt : optionalPairs L = A ×ˢ M ∪ M ×ˢ C := by
    ext ⟨x, y⟩
    simp only [optionalPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, A, M, C]
    constructor
    · intro h
      have hx : (L x).val < 3 := (L x).isLt
      have hy : (L y).val < 3 := (L y).isLt
      have h01 : (L x).val = 0 ∨ (L x).val = 1 := by omega
      rcases h01 with hx0 | hx1
      · left
        exact ⟨Fin.ext hx0, Fin.ext (by omega)⟩
      · right
        exact ⟨Fin.ext hx1, Fin.ext (by omega)⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy]
  have hdisj : Disjoint (A ×ˢ M) (M ×ˢ C) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, M] at h1 h2
    have : (0 : Fin 3) = 1 := h1.1.symm.trans h2.1
    exact absurd this (by decide)
  have hpart : A.card + M.card + C.card = n := by
    have hu : A ∪ M ∪ C = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, M, C]
      have hx := (L x).isLt
      have : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
      rcases this with h0 | h1 | h2
      · left; left; exact Fin.ext h0
      · left; right; exact Fin.ext h1
      · right; exact Fin.ext h2
    have hAM : Disjoint A M := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, M] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    have hAMC : Disjoint (A ∪ M) C := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, M, C] at h1 h2
      rcases h1 with h0 | h1
      · exact absurd (h0.symm.trans h2) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
    have hcard := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hAMC, Finset.card_union_of_disjoint hAM,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  rw [hopt, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  have hAC : A.card + C.card = n - M.card := by omega
  calc A.card * M.card + M.card * C.card
      = M.card * (A.card + C.card) := by ring
    _ = M.card * (n - M.card) := by rw [hAC]

private lemma sum_powerset_card_eq_normalizer (n : ℕ) :
    (∑ L : Layering n, ((optionalPairs L).powerset).card) = normalizer n := by
  classical
  have h1 : ∀ L : Layering n, ((optionalPairs L).powerset).card =
      2 ^ ((Finset.univ.filter fun x : Fin n => L x = 1).card *
           (n - (Finset.univ.filter fun x : Fin n => L x = 1).card)) := by
    intro L
    rw [Finset.card_powerset, optionalPairs_card]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun L : Layering n => Finset.univ.filter fun x : Fin n => L x = 1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ M : Finset (Fin n),
      (∑ L ∈ Finset.univ.filter (fun L : Layering n =>
          (Finset.univ.filter fun x : Fin n => L x = 1) = M),
        2 ^ ((Finset.univ.filter fun x : Fin n => L x = 1).card *
             (n - (Finset.univ.filter fun x : Fin n => L x = 1).card))) =
      2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) := by
    intro M
    have hconst :
        (∑ L ∈ Finset.univ.filter (fun L : Layering n =>
            (Finset.univ.filter fun x : Fin n => L x = 1) = M),
          2 ^ ((Finset.univ.filter fun x : Fin n => L x = 1).card *
               (n - (Finset.univ.filter fun x : Fin n => L x = 1).card))) =
        (Finset.univ.filter (fun L : Layering n =>
            (Finset.univ.filter fun x : Fin n => L x = 1) = M)).card *
        2 ^ (M.card * (n - M.card)) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [(Finset.mem_filter.mp hL).2]
    rw [hconst]
    congr 1
    have heq : {L : Layering n // (Finset.univ.filter fun x : Fin n => L x = 1) = M} ≃
        ({x : Fin n // x ∉ M} → Bool) :=
      { toFun := fun ⟨L, _⟩ ⟨x, _⟩ => decide (L x = 2)
        invFun := fun f =>
          ⟨fun x => if hx : x ∈ M then 1 else if f ⟨x, hx⟩ then 2 else 0, by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x ∈ M
            · simp [hx]
            · simp only [dif_neg hx]
              cases f ⟨x, hx⟩ <;> simp [hx]⟩
        left_inv := fun ⟨L, hL⟩ => by
          apply Subtype.ext
          funext x
          by_cases hx : x ∈ M
          · simp only [dif_pos hx]
            have hmem : x ∈ Finset.univ.filter (fun x : Fin n => L x = 1) := by rwa [hL]
            exact (Finset.mem_filter.mp hmem).2.symm
          · simp only [dif_neg hx]
            have hnot : L x ≠ 1 := by
              intro h1
              have hmem : x ∈ Finset.univ.filter (fun x : Fin n => L x = 1) := by simp [h1]
              rw [hL] at hmem
              exact hx hmem
            by_cases h2 : L x = 2
            · simp [h2]
            · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
              have hlt := (L x).isLt
              have hne1 : (L x).val ≠ 1 := fun hv => hnot (Fin.ext hv)
              have hne2 : (L x).val ≠ 2 := fun hv => h2 (Fin.ext hv)
              exact (Fin.ext (by omega)).symm
        right_inv := fun f => by
          funext ⟨x, hx⟩
          simp only [dif_neg hx]
          cases f ⟨x, hx⟩ <;> simp }
    have hcard := Fintype.card_congr heq
    rw [Fintype.card_subtype] at hcard
    rw [hcard, Fintype.card_fun, Fintype.card_bool]
    have hcompl : Fintype.card {x : Fin n // x ∉ M} = n - M.card := by
      have hc := Fintype.card_subtype_compl (fun x : Fin n => x ∈ M)
      simp only [Fintype.card_fin, Fintype.card_coe] at hc
      exact hc
    rw [hcompl]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun M : Finset (Fin n) => M.card)
    (t := Finset.range (n + 1))
    (fun M _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using M.card_le_univ)))]
  unfold normalizer
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = b),
        2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
      (Finset.univ.filter (fun M : Finset (Fin n) => M.card = b)).card *
        (2 ^ (n - b) * 2 ^ (b * (n - b))) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(Finset.mem_filter.mp hM).2]
  rw [hconst, ← mul_assoc]
  congr 1
  congr 1
  have hpc : Finset.univ.filter (fun M : Finset (Fin n) => M.card = b) =
      Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by
    ext M
    simp [Finset.mem_powersetCard]
  rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma normalizer_pos (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) h0
  have hpos : 0 < n.choose 0 * 2 ^ (n - 0) * 2 ^ (0 * (n - 0)) := by
    simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, pow_zero, one_mul, mul_one]
    positivity
  omega

private lemma sum_samplingMass (n : ℕ) : (∑ R : Rel n, samplingMass R) = 1 := by
  classical
  have hpos : (normalizer n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normalizer_pos n).ne'
  simp only [samplingMass, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ L : Layering n,
      (∑ R : Rel n, (((optionalPairs L).powerset.filter fun S => relationFromLayers L S = R).card : ℝ)) =
      (((optionalPairs L).powerset).card : ℝ) := by
    intro L
    norm_cast
    exact (Finset.card_eq_sum_card_fiberwise (f := fun S => relationFromLayers L S)
      (fun _ _ => Finset.mem_univ _)).symm
  simp_rw [hinner]
  rw [← Nat.cast_sum, sum_powerset_card_eq_normalizer, div_self hpos]

/-! ### Part 3: Reduction of `totalVariation → 0` to `H1` and `H2` -/

private lemma relationFromLayers_isPreorder {n : ℕ} (L : Layering n)
    (S : Finset (Fin n × Fin n)) (hS : S ⊆ optionalPairs L) :
    IsPreorder (relationFromLayers L S) := by
  constructor
  · intro x
    simp [relationFromLayers]
  · intro x y z hxy hyz
    simp only [relationFromLayers, decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with rfl | ⟨hx0, hy2⟩ | hxyS
    · exact hyz
    · rcases hyz with rfl | ⟨hy0, _⟩ | hyzS
      · right; left; exact ⟨hx0, hy2⟩
      · omega
      · have h1 := (Finset.mem_filter.mp (hS hyzS)).2
        dsimp only at h1
        have := (L z).isLt
        omega
    · rcases hyz with rfl | ⟨hy0, hz2⟩ | hyzS
      · right; right; exact hxyS
      · have h1 := (Finset.mem_filter.mp (hS hxyS)).2
        dsimp only at h1
        omega
      · have h1 := (Finset.mem_filter.mp (hS hxyS)).2
        have h2 := (Finset.mem_filter.mp (hS hyzS)).2
        dsimp only at h1 h2
        have hzlt := (L z).isLt
        right; left; omega

private lemma preorderCount_pos (n : ℕ) : 0 < preorderCount n := by
  unfold preorderCount
  have : Nonempty {R : Rel n // IsPreorder R} :=
    ⟨⟨fun _ _ => true, ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩⟩⟩
  have : Finite {R : Rel n // IsPreorder R} := Subtype.finite
  exact Nat.card_pos

private lemma sum_uniformMass (n : ℕ) : (∑ R : Rel n, uniformMass R) = 1 := by
  classical
  simp only [uniformMass]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun R : Rel n => IsPreorder R)).card = preorderCount n := by
    unfold preorderCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (preorderCount_pos n).ne')

private lemma totalVariation_eq_one_sub_min (n : ℕ) :
    totalVariation n = 1 - ∑ R : Rel n, min (samplingMass R) (uniformMass R) := by
  have hpoint : ∀ R : Rel n,
      |samplingMass R - uniformMass R| =
      samplingMass R + uniformMass R - 2 * min (samplingMass R) (uniformMass R) := by
    intro R
    rcases le_total (samplingMass R) (uniformMass R) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  unfold totalVariation
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_samplingMass, sum_uniformMass]
  ring

private lemma totalVariation_nonneg (n : ℕ) : 0 ≤ totalVariation n := by
  unfold totalVariation
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma totalVariation_le_one_sub_min_ratios (n : ℕ) :
    totalVariation n ≤
      1 - min
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (normalizer n : ℝ))
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (preorderCount n : ℝ)) := by
  classical
  rw [totalVariation_eq_one_sub_min]
  apply sub_le_sub_left
  let img : Finset (Rel n) :=
    Finset.univ.filter (fun R : Rel n => ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R)
  have hnonneg : ∀ R : Rel n, 0 ≤ min (samplingMass R) (uniformMass R) := by
    intro R
    refine le_min ?_ ?_
    · unfold samplingMass
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · unfold uniformMass
      split_ifs <;> positivity
  have hsub : ∑ R ∈ img, min (samplingMass R) (uniformMass R) ≤
      ∑ R : Rel n, min (samplingMass R) (uniformMass R) :=
    Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hlower : ∀ R ∈ img,
      min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) ≤
      min (samplingMass R) (uniformMass R) := by
    intro R hR
    obtain ⟨L, S, hS, rfl⟩ := (Finset.mem_filter.mp hR).2
    refine min_le_min ?_ ?_
    · unfold samplingMass
      rw [inv_eq_one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hterm : (1 : ℝ) ≤
          (((optionalPairs L).powerset.filter fun S' =>
            relationFromLayers L S' = relationFromLayers L S).card : ℝ) := by
        norm_cast
        exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, rfl⟩⟩
      exact hterm.trans (Finset.single_le_sum
        (f := fun L' : Layering n =>
          (((optionalPairs L').powerset.filter fun S' =>
            relationFromLayers L' S' = relationFromLayers L S).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ L))
    · unfold uniformMass
      rw [if_pos (relationFromLayers_isPreorder L S hS)]
  have hsum :
      (img.card : ℝ) * min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) ≤
      ∑ R ∈ img, min (samplingMass R) (uniformMass R) := by
    calc (img.card : ℝ) * min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹)
        = ∑ _R ∈ img, min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ R ∈ img, min (samplingMass R) (uniformMass R) := Finset.sum_le_sum hlower
  have hcard_eq : (img.card : ℝ) =
      (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) := by
    norm_cast
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc min
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (normalizer n : ℝ))
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (preorderCount n : ℝ))
      = (img.card : ℝ) * min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) := by
          rw [← hcard_eq, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), div_eq_mul_inv, div_eq_mul_inv]
    _ ≤ ∑ R : Rel n, min (samplingMass R) (uniformMass R) := hsum.trans hsub

private lemma stirlingSecond_le_pow (n k : ℕ) :
    Nat.stirlingSecond n k ≤ n ^ (2 * (n - k)) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      by_cases hk : k < n
      · have h1 : Nat.stirlingSecond n (k + 1) ≤ n ^ (2 * (n - (k + 1))) := ih (k + 1)
        have h2 : Nat.stirlingSecond n k ≤ n ^ (2 * (n - k)) := ih k
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        have hexp : 2 * (n - k) = 2 * (n - (k + 1)) + 2 := by omega
        have hexp1 : 2 * (n - k) = (2 * (n - (k + 1)) + 1) + 1 := by omega
        have hle1 : (k + 1) * Nat.stirlingSecond n (k + 1) ≤ (n + 1) ^ (2 * (n - (k + 1)) + 1) := by
          calc (k + 1) * Nat.stirlingSecond n (k + 1)
              ≤ (n + 1) * n ^ (2 * (n - (k + 1))) :=
                Nat.mul_le_mul (by omega) h1
            _ ≤ (n + 1) * (n + 1) ^ (2 * (n - (k + 1))) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
            _ = (n + 1) ^ (2 * (n - (k + 1)) + 1) := by rw [pow_succ']
        have hle2 : Nat.stirlingSecond n k ≤ n * (n + 1) ^ (2 * (n - (k + 1)) + 1) := by
          calc Nat.stirlingSecond n k
              ≤ n ^ (2 * (n - k)) := h2
            _ = n * n ^ (2 * (n - (k + 1)) + 1) := by rw [hexp1, pow_succ']
            _ ≤ n * (n + 1) ^ (2 * (n - (k + 1)) + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
        calc (k + 1) * Nat.stirlingSecond n (k + 1) + Nat.stirlingSecond n k
            ≤ (n + 1) ^ (2 * (n - (k + 1)) + 1) + n * (n + 1) ^ (2 * (n - (k + 1)) + 1) :=
              Nat.add_le_add hle1 hle2
          _ = (n + 1) * (n + 1) ^ (2 * (n - (k + 1)) + 1) := by ring
          _ = (n + 1) ^ (2 * (n - k)) := by rw [← pow_succ', ← hexp1]
      · by_cases hkn : k = n
        · subst hkn
          simp [Nat.stirlingSecond_eq_zero_of_lt, Nat.stirlingSecond_self]
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k + 1),
              Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]
          simp

private lemma normalizer_lower (n : ℕ) :
    2 ^ (n ^ 2 + 6 * n) ≤ ((n + 1) * normalizer n) ^ 4 := by
  let b := n / 2
  have hb_mem : b ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)) ≤ normalizer n :=
    Finset.single_le_sum (f := fun j => n.choose j * 2 ^ (n - j) * 2 ^ (j * (n - j)))
      (fun _ _ => Nat.zero_le _) hb_mem
  have hchoose : 2 ^ n ≤ (n + 1) * n.choose b := by
    rw [← Nat.sum_range_choose n]
    calc ∑ j ∈ Finset.range (n + 1), n.choose j
        ≤ ∑ _j ∈ Finset.range (n + 1), n.choose b :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
      _ = (n + 1) * n.choose b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hbase : 2 ^ (n + (n - b) + b * (n - b)) ≤ (n + 1) * normalizer n := by
    calc 2 ^ (n + (n - b) + b * (n - b))
        = 2 ^ n * 2 ^ (n - b) * 2 ^ (b * (n - b)) := by rw [pow_add, pow_add]
      _ ≤ ((n + 1) * n.choose b) * 2 ^ (n - b) * 2 ^ (b * (n - b)) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = (n + 1) * (n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b))) := by ring
      _ ≤ (n + 1) * normalizer n := Nat.mul_le_mul_left _ hterm
  have hexp : n ^ 2 + 6 * n ≤ 4 * (n + (n - b) + b * (n - b)) := by
    have hdiv : n = 2 * b + n % 2 := (Nat.div_add_mod n 2).symm
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hn : n = 2 * b := by omega
      have hsub : n - b = b := by omega
      rw [hsub, hn]
      nlinarith
    · have hn : n = 2 * b + 1 := by omega
      have hsub : n - b = b + 1 := by omega
      rw [hsub, hn]
      nlinarith
  calc 2 ^ (n ^ 2 + 6 * n)
      ≤ 2 ^ (4 * (n + (n - b) + b * (n - b))) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 ^ (n + (n - b) + b * (n - b))) ^ 4 := by rw [mul_comm, pow_mul]
    _ ≤ ((n + 1) * normalizer n) ^ 4 := Nat.pow_le_pow_left hbase 4

private lemma normalizer_upper (k : ℕ) :
    (normalizer k) ^ 4 ≤ (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) := by
  let f : ℕ → ℕ := fun b => k.choose b * 2 ^ (k - b) * 2 ^ (b * (k - b))
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := Finset.exists_max_image (Finset.range (k + 1)) f hne
  have hsum : normalizer k ≤ (k + 1) * f b₀ := by
    calc normalizer k
        = ∑ b ∈ Finset.range (k + 1), f b := rfl
      _ ≤ ∑ _b ∈ Finset.range (k + 1), f b₀ := Finset.sum_le_sum fun b hb => hb₀_max b hb
      _ = (k + 1) * f b₀ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hb₀_le : b₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₀_mem)
  have hchoose : k.choose b₀ ≤ 2 ^ k := by
    rw [← Nat.sum_range_choose k]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb₀_mem
  have hf_le : f b₀ ≤ 2 ^ (k + (k - b₀) + b₀ * (k - b₀)) := by
    calc f b₀
        = k.choose b₀ * 2 ^ (k - b₀) * 2 ^ (b₀ * (k - b₀)) := rfl
      _ ≤ 2 ^ k * 2 ^ (k - b₀) * 2 ^ (b₀ * (k - b₀)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = 2 ^ (k + (k - b₀) + b₀ * (k - b₀)) := by rw [pow_add, pow_add]
  have hexp : 4 * (k + (k - b₀) + b₀ * (k - b₀)) ≤ k ^ 2 + 6 * k + 1 := by
    zify [hb₀_le]
    nlinarith [sq_nonneg ((2 : ℤ) * (b₀ : ℤ) - ((k : ℤ) - 1))]
  calc (normalizer k) ^ 4
      ≤ ((k + 1) * f b₀) ^ 4 := Nat.pow_le_pow_left hsum 4
    _ = (k + 1) ^ 4 * (f b₀) ^ 4 := mul_pow _ _ _
    _ ≤ (k + 1) ^ 4 * (2 ^ (k + (k - b₀) + b₀ * (k - b₀))) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf_le 4)
    _ = (k + 1) ^ 4 * 2 ^ (4 * (k + (k - b₀) + b₀ * (k - b₀))) := by rw [← pow_mul, mul_comm _ 4]
    _ ≤ (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)

private lemma stirling_normalizer_tail_tendsto_zero :
    Filter.Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
          (normalizer n : ℝ))
      Filter.atTop (nhds 0) := by
  have ht8 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 8 / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)
  have ht20 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 20 / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 20 (by norm_num : (1 : ℝ) < 2)
    have hshift := h0.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 20 / (2 : ℝ) ^ (n + 1)))
        Filter.atTop (nhds (2 * 0)) := tendsto_const_nhds.mul hshift
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [pow_succ]
    ring
  have hbound_pow4 :
      Filter.Tendsto
        (fun n : ℕ =>
          ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
            (normalizer n : ℝ)) ^ 4)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ht20)
    · exact Filter.Eventually.of_forall fun n => by positivity
    · filter_upwards [ht8.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn8
      have hn8_le : (n : ℝ) ^ 8 / (2 : ℝ) ^ n ≤ 1 := le_of_lt hn8
      have hnorm_pos : (0 : ℝ) < (normalizer n : ℝ) := Nat.cast_pos.mpr (normalizer_pos n)
      have hterm : ∀ k ∈ Finset.range n,
          ((Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4 ≤
            2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hdiff_ge : (n - k) * n ≤ (n ^ 2 + 6 * n) - (k ^ 2 + 6 * k) := by
          have hk_le : k ≤ n := le_of_lt hkn
          have h1 : k ^ 2 + 6 * k ≤ n ^ 2 + 6 * n := by nlinarith
          zify [hk_le, h1]
          nlinarith
        have hnat :
            2 ^ ((n - k) * n) * (normalizer k) ^ 4 ≤
              2 * (n + 1) ^ 8 * (normalizer n) ^ 4 := by
          have h1 := normalizer_upper k
          have h2 := normalizer_lower n
          have h3 : (normalizer k) ^ 4 * 2 ^ (n ^ 2 + 6 * n) ≤
              (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) * ((n + 1) * normalizer n) ^ 4 :=
            Nat.mul_le_mul h1 h2
          have hpow_split : 2 ^ (n ^ 2 + 6 * n) =
              2 ^ (k ^ 2 + 6 * k) * 2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) := by
            rw [← pow_add, Nat.add_sub_of_le (by nlinarith : k ^ 2 + 6 * k ≤ n ^ 2 + 6 * n)]
          have hpow_cancel :
              2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4 ≤
                2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4 := by
            have h4 : 2 ^ (k ^ 2 + 6 * k) * (2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4) ≤
                2 ^ (k ^ 2 + 6 * k) * (2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4) := by
              calc 2 ^ (k ^ 2 + 6 * k) * (2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4)
                  = (normalizer k) ^ 4 * 2 ^ (n ^ 2 + 6 * n) := by rw [hpow_split]; ring
                _ ≤ (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) * ((n + 1) * normalizer n) ^ 4 := h3
                _ = 2 ^ (k ^ 2 + 6 * k) * (2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4) := by
                    rw [pow_succ]; ring
            exact Nat.le_of_mul_le_mul_left h4 (by positivity)
          calc 2 ^ ((n - k) * n) * (normalizer k) ^ 4
              ≤ 2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdiff_ge)
            _ ≤ 2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4 := hpow_cancel
            _ ≤ 2 * (n + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4 := by
                apply Nat.mul_le_mul_right
                apply Nat.mul_le_mul_left
                exact Nat.pow_le_pow_left (by omega) 4
            _ = 2 * (n + 1) ^ 8 * (normalizer n) ^ 4 := by ring
        have hnat_real :
            ((2 : ℝ) ^ n) ^ (n - k) * (normalizer k : ℝ) ^ 4 ≤
              2 * ((n + 1 : ℕ) : ℝ) ^ 8 * (normalizer n : ℝ) ^ 4 := by
          have hcast : ((2 ^ ((n - k) * n) * (normalizer k) ^ 4 : ℕ) : ℝ) ≤
              ((2 * (n + 1) ^ 8 * (normalizer n) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [Nat.cast_mul, Nat.cast_pow, mul_comm (n - k) n, pow_mul] using hcast
        have hratio_norm :
            ((normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4 ≤
              2 * ((n + 1 : ℕ) : ℝ) ^ 8 / ((2 : ℝ) ^ n) ^ (n - k) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [hnat_real]
        have hstirl : ((Nat.stirlingSecond n k : ℝ)) ^ 4 ≤ ((n : ℝ) ^ 8) ^ (n - k) := by
          have hs := Nat.pow_le_pow_left (stirlingSecond_le_pow n k) 4
          have hcast : (((Nat.stirlingSecond n k) ^ 4 : ℕ) : ℝ) ≤ (((n ^ (2 * (n - k))) ^ 4 : ℕ) : ℝ) := by
            exact_mod_cast hs
          push_cast at hcast
          calc (Nat.stirlingSecond n k : ℝ) ^ 4
              ≤ ((n : ℝ) ^ (2 * (n - k))) ^ 4 := hcast
            _ = ((n : ℝ) ^ 8) ^ (n - k) := by
                rw [← pow_mul, ← pow_mul]
                congr 1; ring
        have hpow_le : ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) ^ (n - k) ≤ (n : ℝ) ^ 8 / (2 : ℝ) ^ n := by
          have hge1 : 1 ≤ n - k := by omega
          exact pow_le_of_le_one (by positivity) hn8_le (by omega)
        calc ((Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4
            = (Nat.stirlingSecond n k : ℝ) ^ 4 * ((normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4 := by
              rw [mul_div_assoc, mul_pow]
          _ ≤ ((n : ℝ) ^ 8) ^ (n - k) * (2 * ((n + 1 : ℕ) : ℝ) ^ 8 / ((2 : ℝ) ^ n) ^ (n - k)) :=
              mul_le_mul hstirl hratio_norm (by positivity) (by positivity)
          _ = 2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) ^ (n - k) := by
              rw [div_pow]; ring
          _ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)⟩
        let g : ℕ → ℝ := fun k => (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ) / (normalizer n : ℝ)
        obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range n) g hne
        have hsum_le :
            (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) / (normalizer n : ℝ) ≤
              (n : ℝ) * g k₀ := by
          rw [Finset.sum_div]
          calc ∑ k ∈ Finset.range n, g k
              ≤ ∑ _k ∈ Finset.range n, g k₀ := Finset.sum_le_sum fun k hk => hk₀_max k hk
            _ = (n : ℝ) * g k₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsum_nonneg : 0 ≤ (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
            (normalizer n : ℝ) := by positivity
        have hle_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        calc ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
                (normalizer n : ℝ)) ^ 4
            ≤ ((n : ℝ) * g k₀) ^ 4 := pow_le_pow_left₀ hsum_nonneg hsum_le 4
          _ = (n : ℝ) ^ 4 * (g k₀) ^ 4 := mul_pow _ _ _
          _ ≤ (n : ℝ) ^ 4 * (2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left (hterm k₀ hk₀_mem) (by positivity)
          _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 8 * (n : ℝ) ^ 12) / (2 : ℝ) ^ n := by ring
          _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 8 * ((n + 1 : ℕ) : ℝ) ^ 12) / (2 : ℝ) ^ n := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ (Nat.cast_nonneg n) hle_n1 12
          _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 20 / (2 : ℝ) ^ n) := by ring
          _ ≤ 2 * ((((n : ℝ) + 1) ^ 20) / (2 : ℝ) ^ n) := by
              simp [Nat.cast_add, Nat.cast_one]
  rw [Metric.tendsto_atTop] at hbound_pow4 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbound_pow4 (ε ^ 4) (pow_pos hε 4)
  refine ⟨N, fun n hn => ?_⟩
  have hnn : 0 ≤ (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
      (normalizer n : ℝ) := by positivity
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn 4)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  by_contra hge
  push Not at hge
  have hpow : ε ^ 4 ≤
      ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
        (normalizer n : ℝ)) ^ 4 := pow_le_pow_left₀ hε.le hge 4
  linarith

private lemma preorderCount_div_normalizer_tendsto_one (h2 : H2) :
    Filter.Tendsto
      (fun n : ℕ => (preorderCount n : ℝ) / (normalizer n : ℝ))
      Filter.atTop (nhds 1) := by
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (partialOrderCount k : ℝ) ≤ C * (normalizer k : ℝ) := by
    have hev := h2.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let C : ℝ := max 2 (∑ k ∈ Finset.range N, (partialOrderCount k : ℝ) / (normalizer k : ℝ))
    refine ⟨C, le_trans (by norm_num) (le_max_left _ _), fun k => ?_⟩
    have hnorm_pos : (0 : ℝ) < (normalizer k : ℝ) := Nat.cast_pos.mpr (normalizer_pos k)
    by_cases hk : N ≤ k
    · have hlt : (partialOrderCount k : ℝ) / (normalizer k : ℝ) < 2 := hN k hk
      have hleC : (partialOrderCount k : ℝ) / (normalizer k : ℝ) ≤ C :=
        le_trans hlt.le (le_max_left _ _)
      exact (div_le_iff₀ hnorm_pos).mp hleC
    · have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle_sum : (partialOrderCount k : ℝ) / (normalizer k : ℝ) ≤
          ∑ j ∈ Finset.range N, (partialOrderCount j : ℝ) / (normalizer j : ℝ) :=
        Finset.single_le_sum (f := fun j => (partialOrderCount j : ℝ) / (normalizer j : ℝ))
          (fun _ _ => by positivity) hk_mem
      have hleC : (partialOrderCount k : ℝ) / (normalizer k : ℝ) ≤ C :=
        le_trans hle_sum (le_max_right _ _)
      exact (div_le_iff₀ hnorm_pos).mp hleC
  obtain ⟨C, hC_nonneg, hC⟩ := hbdd
  have hupper_tend :
      Filter.Tendsto
        (fun n : ℕ =>
          (partialOrderCount n : ℝ) / (normalizer n : ℝ) +
            C * ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
              (normalizer n : ℝ)))
        Filter.atTop (nhds 1) := by
    have h := h2.add ((tendsto_const_nhds (x := C)).mul stirling_normalizer_tail_tendsto_zero)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 hupper_tend ?_ ?_
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [preorderCount_eq_sum n, Finset.sum_range_succ, Nat.stirlingSecond_self, one_mul]
    push_cast
    linarith [show (0 : ℝ) ≤ ∑ k ∈ Finset.range n,
      (Nat.stirlingSecond n k : ℝ) * (partialOrderCount k : ℝ) by positivity]
  · intro n
    dsimp only
    rw [preorderCount_eq_sum n, Finset.sum_range_succ, Nat.stirlingSecond_self, one_mul]
    push_cast
    rw [add_div, add_comm]
    apply add_le_add le_rfl
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hCk := hC k
    have hs_nn : (0 : ℝ) ≤ (Nat.stirlingSecond n k : ℝ) := Nat.cast_nonneg _
    nlinarith

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_491212.main := by
  intro h1 h2
  refine ⟨preorderCount_eq_sum, sum_samplingMass, ?_⟩
  have hpre : Filter.Tendsto (fun n : ℕ => (preorderCount n : ℝ) / (normalizer n : ℝ))
      Filter.atTop (nhds 1) := preorderCount_div_normalizer_tendsto_one h2
  have himg_pre : Filter.Tendsto
      (fun n : ℕ =>
        (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (preorderCount n : ℝ))
      Filter.atTop (nhds 1) := by
    have hdiv := h1.div hpre one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [Pi.div_apply]
    have hnorm : (normalizer n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normalizer_pos n).ne'
    have hpre_ne : (preorderCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (preorderCount_pos n).ne'
    field_simp [hnorm, hpre_ne]
  have hmin : Filter.Tendsto
      (fun n : ℕ =>
        1 - min
          ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
            (normalizer n : ℝ))
          ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
            (preorderCount n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.min himg_pre)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmin
    totalVariation_nonneg totalVariation_le_one_sub_min_ratios

end OMA.R_mo_491212_R1

namespace OMA.P_mo_491212_R1_H1

open Filter OMA.S_mo_491212
open scoped BigOperators

private def layer0 {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 0

private def layer1 {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 1

private def layer2 {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 2

private lemma optionalPairs_eq_union {n : ℕ} (L : Layering n) :
    optionalPairs L = (layer0 L ×ˢ layer1 L) ∪ (layer1 L ×ˢ layer2 L) := by
  ext ⟨x, y⟩
  simp only [optionalPairs, layer0, layer1, layer2, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_product]
  constructor
  · intro h
    have hx := (L x).isLt
    have hy := (L y).isLt
    have h01 : (L x).val = 0 ∨ (L x).val = 1 := by omega
    rcases h01 with hx0 | hx1
    · left; exact ⟨Fin.ext hx0, Fin.ext (by omega)⟩
    · right; exact ⟨Fin.ext hx1, Fin.ext (by omega)⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy]

private lemma layers_card_sum {n : ℕ} (L : Layering n) :
    (layer0 L).card + (layer1 L).card + (layer2 L).card = n := by
  have hu : layer0 L ∪ layer1 L ∪ layer2 L = Finset.univ := by
    ext x
    simp only [layer0, layer1, layer2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hx := (L x).isLt
    have : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
    rcases this with h0 | h1 | h2
    · left; left; exact Fin.ext h0
    · left; right; exact Fin.ext h1
    · right; exact Fin.ext h2
  have h01 : Disjoint (layer0 L) (layer1 L) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [layer0, layer1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  have h012 : Disjoint (layer0 L ∪ layer1 L) (layer2 L) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [layer0, layer1, layer2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h0 | h1
    · exact absurd (h0.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01,
    Finset.card_univ, Fintype.card_fin] at hc
  exact hc

private lemma optionalPairs_card {n : ℕ} (L : Layering n) :
    (optionalPairs L).card = (layer1 L).card * (n - (layer1 L).card) := by
  have hdisj : Disjoint (layer0 L ×ˢ layer1 L) (layer1 L ×ˢ layer2 L) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [layer0, layer1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  rw [optionalPairs_eq_union, Finset.card_union_of_disjoint hdisj,
    Finset.card_product, Finset.card_product]
  have hsum := layers_card_sum L
  have h02 : (layer0 L).card + (layer2 L).card = n - (layer1 L).card := by omega
  calc (layer0 L).card * (layer1 L).card + (layer1 L).card * (layer2 L).card
      = (layer1 L).card * ((layer0 L).card + (layer2 L).card) := by ring
    _ = (layer1 L).card * (n - (layer1 L).card) := by rw [h02]

private lemma normalizer_pos (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum
    (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) h0
  have hpos : 0 < n.choose 0 * 2 ^ (n - 0) * 2 ^ (0 * (n - 0)) := by
    simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, pow_zero, one_mul, mul_one]
    positivity
  omega

private lemma card_layering_fixed_M {n : ℕ} (M : Finset (Fin n)) :
    (Finset.univ.filter fun L : Layering n => layer1 L = M).card = 2 ^ (n - M.card) := by
  classical
  have heq : {L : Layering n // layer1 L = M} ≃ (Mᶜ : Finset (Fin n)).powerset :=
    { toFun := fun ⟨L, hL⟩ =>
        ⟨layer0 L, Finset.mem_powerset.mpr fun x hx => by
          rw [Finset.mem_compl, ← hL]
          simp only [layer0, layer1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro h1
          exact absurd (hx.symm.trans h1) (by decide)⟩
      invFun := fun ⟨A, hA⟩ =>
        ⟨fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2, by
          ext x
          simp only [layer1, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxM : x ∈ M
          · simp [hxM]
          · by_cases hxA : x ∈ A <;> simp [hxM, hxA]⟩
      left_inv := fun ⟨L, hL⟩ => by
        apply Subtype.ext
        funext x
        by_cases hxM : x ∈ M
        · simp only [if_pos hxM]
          have hmem : x ∈ layer1 L := by rwa [hL]
          exact (Finset.mem_filter.mp hmem).2.symm
        · simp only [if_neg hxM]
          by_cases hx0 : L x = 0
          · have hmem : x ∈ layer0 L := by simp [layer0, hx0]
            simp [hmem, hx0]
          · have hnot0 : x ∉ layer0 L := by simp [layer0, hx0]
            have hnot1 : L x ≠ 1 := by
              intro h1
              have hmem : x ∈ layer1 L := by simp [layer1, h1]
              rw [hL] at hmem
              exact hxM hmem
            simp only [if_neg hnot0]
            have hlt := (L x).isLt
            have hne0 : (L x).val ≠ 0 := fun hv => hx0 (Fin.ext hv)
            have hne1 : (L x).val ≠ 1 := fun hv => hnot1 (Fin.ext hv)
            exact (Fin.ext (by omega)).symm
      right_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext
        ext x
        simp only [layer0, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxM : x ∈ M
        · have hxA : x ∉ A := by
            intro h
            exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hA h)) hxM
          simp [hxM, hxA]
        · by_cases hxA : x ∈ A <;> simp [hxM, hxA] }
  have hc := Fintype.card_congr heq
  rw [Fintype.card_subtype, Fintype.card_coe, Finset.card_powerset, Finset.card_compl,
    Fintype.card_fin] at hc
  exact hc

private lemma card_layering_fixed_M_small_layer0 {n : ℕ} (M : Finset (Fin n)) (m : ℕ) :
    (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < m).card =
      ∑ j ∈ Finset.range m, (n - M.card).choose j := by
  classical
  have hbij :
      (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < m).card =
      ((Mᶜ : Finset (Fin n)).powerset.filter fun A => A.card < m).card := by
    refine Finset.card_bij (fun L _ => layer0 L) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hM, hlt⟩ := (Finset.mem_filter.mp hL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, hlt⟩
      rw [Finset.mem_compl, ← hM]
      simp only [layer0, layer1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro h1
      exact absurd (hx.symm.trans h1) (by decide)
    · intro L₁ hL₁ L₂ hL₂ h0
      have hM₁ := (Finset.mem_filter.mp hL₁).2.1
      have hM₂ := (Finset.mem_filter.mp hL₂).2.1
      funext x
      by_cases hx1 : L₁ x = 1
      · have hxM : x ∈ M := by rw [← hM₁]; simp [layer1, hx1]
        have hx1' : L₂ x = 1 := by
          have : x ∈ layer1 L₂ := by rwa [hM₂]
          exact (Finset.mem_filter.mp this).2
        exact hx1.trans hx1'.symm
      · by_cases hx0 : L₁ x = 0
        · have hx0' : L₂ x = 0 := by
            have : x ∈ layer0 L₂ := by rw [← h0]; simp [layer0, hx0]
            exact (Finset.mem_filter.mp this).2
          exact hx0.trans hx0'.symm
        · have hx2 : L₁ x = 2 := by
            have hlt := (L₁ x).isLt
            have hne0 : (L₁ x).val ≠ 0 := fun hv => hx0 (Fin.ext hv)
            have hne1 : (L₁ x).val ≠ 1 := fun hv => hx1 (Fin.ext hv)
            exact Fin.ext (by omega)
          have hxnot1 : L₂ x ≠ 1 := by
            intro h
            have : x ∈ M := by rw [← hM₂]; simp [layer1, h]
            have : x ∈ layer1 L₁ := by rwa [hM₁]
            exact hx1 (Finset.mem_filter.mp this).2
          have hxnot0 : L₂ x ≠ 0 := by
            intro h
            have : x ∈ layer0 L₂ := by simp [layer0, h]
            rw [← h0] at this
            exact hx0 (Finset.mem_filter.mp this).2
          have hx2' : L₂ x = 2 := by
            have hlt := (L₂ x).isLt
            have hne0 : (L₂ x).val ≠ 0 := fun hv => hxnot0 (Fin.ext hv)
            have hne1 : (L₂ x).val ≠ 1 := fun hv => hxnot1 (Fin.ext hv)
            exact Fin.ext (by omega)
          exact hx2.trans hx2'.symm
    · intro A hA
      obtain ⟨hsub, hlt⟩ := Finset.mem_filter.mp hA
      refine ⟨fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · ext x
          simp only [layer1, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxM : x ∈ M
          · simp [hxM]
          · by_cases hxA : x ∈ A <;> simp [hxM, hxA]
        · have hAeq : layer0 (fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2) = A := by
            ext x
            simp only [layer0, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxM : x ∈ M
            · have hxA : x ∉ A := fun h => (Finset.mem_compl.mp (Finset.mem_powerset.mp hsub h)) hxM
              simp [hxM, hxA]
            · by_cases hxA : x ∈ A <;> simp [hxM, hxA]
          rwa [hAeq]
      · ext x
        simp only [layer0, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxM : x ∈ M
        · have hxA : x ∉ A := fun h => (Finset.mem_compl.mp (Finset.mem_powerset.mp hsub h)) hxM
          simp [hxM, hxA]
        · by_cases hxA : x ∈ A <;> simp [hxM, hxA]
  rw [hbij]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range m)
    (fun A hA => Finset.mem_range.mpr (Finset.mem_filter.mp hA).2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hpc : (((Mᶜ : Finset (Fin n)).powerset.filter fun A => A.card < m).filter fun A => A.card = j) =
      Finset.powersetCard j (Mᶜ : Finset (Fin n)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
    · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, Finset.mem_range.mp hj⟩, rfl⟩
  rw [hpc, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private lemma card_layering_fixed_M_small_layer2 {n : ℕ} (M : Finset (Fin n)) (m : ℕ) :
    (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer2 L).card < m).card =
      ∑ j ∈ Finset.range m, (n - M.card).choose j := by
  classical
  let flip : Layering n → Layering n := fun L x =>
    if L x = 0 then 2 else if L x = 2 then 0 else 1
  have hbij :
      (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer2 L).card < m).card =
      (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < m).card := by
    refine Finset.card_bij (fun L _ => flip L) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hM, hlt⟩ := (Finset.mem_filter.mp hL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hM]
        ext x
        simp only [layer1, flip, Finset.mem_filter, Finset.mem_univ, true_and]
        match L x with
        | 0 => simp
        | 1 => simp
        | 2 => simp
      · have h02 : layer0 (flip L) = layer2 L := by
          ext x
          simp only [layer0, layer2, flip, Finset.mem_filter, Finset.mem_univ, true_and]
          match L x with
          | 0 => simp
          | 1 => simp
          | 2 => simp
        rwa [h02]
    · intro L₁ _ L₂ _ h
      funext x
      have hx := congrFun h x
      dsimp only [flip] at hx
      match h1 : L₁ x, h2 : L₂ x with
      | 0, 0 => rfl
      | 0, 1 => simp [h1, h2] at hx
      | 0, 2 => simp [h1, h2] at hx
      | 1, 0 => simp [h1, h2] at hx
      | 1, 1 => rfl
      | 1, 2 => simp [h1, h2] at hx
      | 2, 0 => simp [h1, h2] at hx
      | 2, 1 => simp [h1, h2] at hx
      | 2, 2 => rfl
    · intro L hL
      obtain ⟨hM, hlt⟩ := (Finset.mem_filter.mp hL).2
      refine ⟨flip L, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hM]
          ext x
          simp only [layer1, flip, Finset.mem_filter, Finset.mem_univ, true_and]
          match L x with
          | 0 => simp
          | 1 => simp
          | 2 => simp
        · have h20 : layer2 (flip L) = layer0 L := by
            ext x
            simp only [layer0, layer2, flip, Finset.mem_filter, Finset.mem_univ, true_and]
            match L x with
            | 0 => simp
            | 1 => simp
            | 2 => simp
          rwa [h20]
      · funext x
        by_cases h0 : L x = 0
        · simp [flip, h0]
        · by_cases h2 : L x = 2
          · simp [flip, h2]
          · have h1 : L x = 1 := by
              have hlt := (L x).isLt
              have hne0 : (L x).val ≠ 0 := fun hv => h0 (Fin.ext hv)
              have hne2 : (L x).val ≠ 2 := fun hv => h2 (Fin.ext hv)
              exact Fin.ext (by omega)
            simp [flip, h1]
  rw [hbij, card_layering_fixed_M_small_layer0]

private lemma sum_powerset_card_eq_normalizer (n : ℕ) :
    (∑ L : Layering n, ((optionalPairs L).powerset).card) = normalizer n := by
  classical
  have h1 : ∀ L : Layering n,
      ((optionalPairs L).powerset).card = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
    intro L
    rw [Finset.card_powerset, optionalPairs_card]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun L : Layering n => layer1 L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ M : Finset (Fin n),
      (∑ L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
        2 ^ ((layer1 L).card * (n - (layer1 L).card))) =
      2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) := by
    intro M
    calc ∑ L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
            2 ^ ((layer1 L).card * (n - (layer1 L).card))
        = ∑ _L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
            2 ^ (M.card * (n - M.card)) := by
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [(Finset.mem_filter.mp hL).2]
      _ = (Finset.univ.filter (fun L : Layering n => layer1 L = M)).card *
            2 ^ (M.card * (n - M.card)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) := by
            rw [card_layering_fixed_M]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun M : Finset (Fin n) => M.card) (t := Finset.range (n + 1))
    (fun M _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using M.card_le_univ)))]
  unfold normalizer
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = b),
        2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
      (Finset.univ.filter (fun M : Finset (Fin n) => M.card = b)).card *
        (2 ^ (n - b) * 2 ^ (b * (n - b))) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(Finset.mem_filter.mp hM).2]
  rw [hconst, ← mul_assoc]
  congr 2
  have hpc : Finset.univ.filter (fun M : Finset (Fin n) => M.card = b) =
      Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by
    ext M
    simp [Finset.mem_powersetCard]
  rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def IsGood {n : ℕ} (L : Layering n) (S : Finset (Fin n × Fin n)) : Prop :=
  (∃ x : Fin n, L x = 0) ∧
  (∃ z : Fin n, L z = 2) ∧
  ∀ y : Fin n, L y = 1 →
    (∃ x : Fin n, L x = 0 ∧ (x, y) ∈ S) ∧ (∃ z : Fin n, L z = 2 ∧ (y, z) ∈ S)

private lemma layer_lt_of_rel_ne {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) {x y : Fin n} (hxy : relationFromLayers L S x y = true)
    (hne : x ≠ y) : (L x).val < (L y).val := by
  simp only [relationFromLayers, decide_eq_true_eq] at hxy
  rcases hxy with rfl | ⟨hx0, hy2⟩ | hmem
  · exact absurd rfl hne
  · omega
  · have hopt := (Finset.mem_filter.mp (hS hmem)).2
    dsimp only at hopt
    omega

private lemma layer_eq_zero_iff_no_pred {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hgood : IsGood L S) (x : Fin n) :
    L x = 0 ↔ ¬ ∃ u : Fin n, u ≠ x ∧ relationFromLayers L S u x = true := by
  constructor
  · intro hx0 ⟨u, hne, hux⟩
    have hlt := layer_lt_of_rel_ne hS hux hne
    rw [hx0] at hlt
    change (L u).val < 0 at hlt
    omega
  · intro hno
    rcases hgood with ⟨⟨x0, hx0⟩, _, hmid⟩
    match h : L x with
    | 0 => rfl
    | 1 =>
      obtain ⟨⟨u, hu0, huS⟩, _⟩ := hmid x h
      exfalso
      apply hno
      refine ⟨u, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hu0
        exact absurd hu0 (by decide)
      · simp [relationFromLayers, huS]
    | 2 =>
      exfalso
      apply hno
      refine ⟨x0, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hx0
        exact absurd hx0 (by decide)
      · simp [relationFromLayers, hx0, h]

private lemma layer_eq_two_iff_no_succ {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hgood : IsGood L S) (x : Fin n) :
    L x = 2 ↔ ¬ ∃ z : Fin n, z ≠ x ∧ relationFromLayers L S x z = true := by
  constructor
  · intro hx2 ⟨z, hne, hxz⟩
    have hlt := layer_lt_of_rel_ne hS hxz hne.symm
    have hzl := (L z).isLt
    rw [hx2] at hlt
    change 2 < (L z).val at hlt
    omega
  · intro hno
    rcases hgood with ⟨_, ⟨z2, hz2⟩, hmid⟩
    match h : L x with
    | 0 =>
      exfalso
      apply hno
      refine ⟨z2, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hz2
        exact absurd hz2 (by decide)
      · simp [relationFromLayers, h, hz2]
    | 1 =>
      obtain ⟨_, ⟨z, hz2', hzS⟩⟩ := hmid x h
      exfalso
      apply hno
      refine ⟨z, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hz2'
        exact absurd hz2' (by decide)
      · simp [relationFromLayers, hzS]
    | 2 => rfl

private lemma relationFromLayers_injOn_good {n : ℕ}
    {L₁ L₂ : Layering n} {S₁ S₂ : Finset (Fin n × Fin n)}
    (hS₁ : S₁ ⊆ optionalPairs L₁) (hS₂ : S₂ ⊆ optionalPairs L₂)
    (hg₁ : IsGood L₁ S₁) (hg₂ : IsGood L₂ S₂)
    (heq : relationFromLayers L₁ S₁ = relationFromLayers L₂ S₂) :
    L₁ = L₂ ∧ S₁ = S₂ := by
  have hL : L₁ = L₂ := by
    funext x
    have h0 : L₁ x = 0 ↔ L₂ x = 0 := by
      rw [layer_eq_zero_iff_no_pred hS₁ hg₁, layer_eq_zero_iff_no_pred hS₂ hg₂, heq]
    have h2 : L₁ x = 2 ↔ L₂ x = 2 := by
      rw [layer_eq_two_iff_no_succ hS₁ hg₁, layer_eq_two_iff_no_succ hS₂ hg₂, heq]
    match h1x : L₁ x, h2x : L₂ x with
    | 0, 0 => rfl
    | 0, 1 => simp [h1x, h2x] at h0
    | 0, 2 => simp [h1x, h2x] at h0
    | 1, 0 => simp [h1x, h2x] at h0
    | 1, 1 => rfl
    | 1, 2 => simp [h1x, h2x] at h2
    | 2, 0 => simp [h1x, h2x] at h2
    | 2, 1 => simp [h1x, h2x] at h2
    | 2, 2 => rfl
  subst hL
  refine ⟨rfl, ?_⟩
  ext ⟨x, y⟩
  constructor
  · intro hxy
    have hopt := (Finset.mem_filter.mp (hS₁ hxy)).2
    dsimp only at hopt
    have hrel : relationFromLayers L₁ S₂ x y = true := by
      rw [← heq]
      simp [relationFromLayers, hxy]
    simp only [relationFromLayers, decide_eq_true_eq] at hrel
    rcases hrel with rfl | ⟨hx0, hy2⟩ | hmem
    · omega
    · omega
    · exact hmem
  · intro hxy
    have hopt := (Finset.mem_filter.mp (hS₂ hxy)).2
    dsimp only at hopt
    have hrel : relationFromLayers L₁ S₁ x y = true := by
      rw [heq]
      simp [relationFromLayers, hxy]
    simp only [relationFromLayers, decide_eq_true_eq] at hrel
    rcases hrel with rfl | ⟨hx0, hy2⟩ | hmem
    · omega
    · omega
    · exact hmem

private noncomputable def imgCard (n : ℕ) : ℕ :=
  Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R}

private noncomputable def goodCount (n : ℕ) : ℕ := by
  classical
  exact ∑ L : Layering n, ((optionalPairs L).powerset.filter fun S => IsGood L S).card

private noncomputable def badCount (n : ℕ) : ℕ := by
  classical
  exact ∑ L : Layering n, ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card

private lemma goodCount_add_badCount (n : ℕ) :
    goodCount n + badCount n = normalizer n := by
  classical
  unfold goodCount badCount
  rw [← Finset.sum_add_distrib, ← sum_powerset_card_eq_normalizer]
  refine Finset.sum_congr rfl fun L _ => ?_
  exact Finset.card_filter_add_card_filter_not (fun S => IsGood L S)

private lemma imgCard_le_normalizer (n : ℕ) : imgCard n ≤ normalizer n := by
  classical
  unfold imgCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let allPairs : Finset (Σ L : Layering n, Finset (Fin n × Fin n)) :=
    Finset.univ.sigma fun L => (optionalPairs L).powerset
  have hsub : (Finset.univ.filter fun R : Rel n =>
      ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R) ⊆
      allPairs.image (fun p => relationFromLayers p.1 p.2) := by
    intro R hR
    obtain ⟨L, S, hS, rfl⟩ := (Finset.mem_filter.mp hR).2
    exact Finset.mem_image.mpr ⟨⟨L, S⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ L, Finset.mem_powerset.mpr hS⟩, rfl⟩
  calc (Finset.univ.filter fun R : Rel n =>
          ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R).card
      ≤ (allPairs.image (fun p => relationFromLayers p.1 p.2)).card := Finset.card_le_card hsub
    _ ≤ allPairs.card := Finset.card_image_le
    _ = ∑ L : Layering n, ((optionalPairs L).powerset).card := Finset.card_sigma _ _
    _ = normalizer n := sum_powerset_card_eq_normalizer n

private lemma goodCount_le_imgCard (n : ℕ) : goodCount n ≤ imgCard n := by
  classical
  unfold goodCount imgCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let goodPairs : Finset (Σ L : Layering n, Finset (Fin n × Fin n)) :=
    Finset.univ.sigma fun L => (optionalPairs L).powerset.filter fun S => IsGood L S
  have hcard : goodPairs.card =
      ∑ L : Layering n, ((optionalPairs L).powerset.filter fun S => IsGood L S).card :=
    Finset.card_sigma _ _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun p => relationFromLayers p.1 p.2) ?_ ?_
  · intro p hp
    rcases p with ⟨L, S⟩
    have hmem := (Finset.mem_sigma.mp hp).2
    have hS : S ⊆ optionalPairs L := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨L, S, hS, rfl⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨L₁, S₁⟩
    rcases p₂ with ⟨L₂, S₂⟩
    have h1 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2
    have h2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2
    obtain ⟨hL, hS⟩ := relationFromLayers_injOn_good
      (Finset.mem_powerset.mp h1.1) (Finset.mem_powerset.mp h2.1) h1.2 h2.2 heq
    subst hL
    subst hS
    rfl

private lemma normalizer_ge_mid (n : ℕ) :
    2 ^ ((n / 2) * (n - n / 2)) ≤ normalizer n := by
  unfold normalizer
  have hmem : n / 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) hmem
  have hpos1 : 1 ≤ n.choose (n / 2) := Nat.choose_pos (by omega)
  have hpos2 : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_pow _ _ (by norm_num)
  have hmul : 1 ≤ n.choose (n / 2) * 2 ^ (n - n / 2) := Nat.mul_pos hpos1 hpos2
  calc 2 ^ ((n / 2) * (n - n / 2))
      = 1 * 2 ^ ((n / 2) * (n - n / 2)) := (one_mul _).symm
    _ ≤ n.choose (n / 2) * 2 ^ (n - n / 2) * 2 ^ ((n / 2) * (n - n / 2)) :=
        Nat.mul_le_mul_right _ hmul
    _ ≤ normalizer n := hle

private lemma far_b_exp_gap {n b : ℕ} (hn : 108 ≤ n) (hb : b ≤ n)
    (hfar : 3 * b < n ∨ 2 * n < 3 * b) :
    b * (n - b) + 2 * n ≤ (n / 2) * (n - n / 2) := by
  let m := n / 2
  have hm_le : m ≤ n := by omega
  have h1 : 36 * (b * (n - b) + 2 * n) ≤ 36 * (m * (n - m)) := by
    have hm_bound : (n : ℤ) - 1 ≤ 2 * (m : ℤ) ∧ 2 * (m : ℤ) ≤ (n : ℤ) := by
      omega
    zify [hb, hm_le] at hfar hn ⊢
    rcases hfar with hlt | hgt
    · nlinarith
    · nlinarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private lemma binom_tail_bound {k m : ℕ} (hm : 4 * m ≤ k) :
    ((∑ j ∈ Finset.range m, k.choose j : ℕ) : ℝ) ≤
      (2 ^ k : ℝ) * (8 * (16 / 27 : ℝ) ^ m) := by
  have hnat : (∑ j ∈ Finset.range m, k.choose j) * 3 ^ (k - m) ≤ 4 ^ k := by
    calc (∑ j ∈ Finset.range m, k.choose j) * 3 ^ (k - m)
        = ∑ j ∈ Finset.range m, k.choose j * 3 ^ (k - m) := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range m, k.choose j * 3 ^ (k - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ ∑ j ∈ Finset.range (k + 1), k.choose j * 3 ^ (k - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro j hj
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      _ = (1 + 3) ^ k := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [mul_comm]
      _ = 4 ^ k := by norm_num
  have hnatR : ((∑ j ∈ Finset.range m, k.choose j : ℕ) : ℝ) * (3 ^ (k - m) : ℝ) ≤ (4 ^ k : ℝ) := by
    exact_mod_cast hnat
  have h3pow : (27 : ℝ) ^ (k / 4) ≤ (3 ^ (k - m) : ℝ) := by
    have hle : 3 * (k / 4) ≤ k - m := by omega
    calc (27 : ℝ) ^ (k / 4) = ((3 : ℝ) ^ 3) ^ (k / 4) := by norm_num
      _ = (3 : ℝ) ^ (3 * (k / 4)) := by rw [← pow_mul]
      _ ≤ (3 : ℝ) ^ (k - m) := by exact pow_le_pow_right₀ (by norm_num) hle
  have h2pow : (2 : ℝ) ^ k ≤ 8 * (16 : ℝ) ^ (k / 4) := by
    have hrem : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    have hmod : k % 4 ≤ 3 := by omega
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (4 * (k / 4) + k % 4) := by rw [← hrem]
      _ = ((2 : ℝ) ^ 4) ^ (k / 4) * (2 : ℝ) ^ (k % 4) := by rw [pow_add, pow_mul]
      _ = (16 : ℝ) ^ (k / 4) * (2 : ℝ) ^ (k % 4) := by norm_num
      _ ≤ (16 : ℝ) ^ (k / 4) * (2 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmod) (by positivity)
      _ = 8 * (16 : ℝ) ^ (k / 4) := by ring
  have hratio : (16 / 27 : ℝ) ^ (k / 4) ≤ (16 / 27 : ℝ) ^ m := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k - m) := by positivity
  have h27pos : (0 : ℝ) < (27 : ℝ) ^ (k / 4) := by positivity
  rw [← le_div_iff₀ h3pos] at hnatR
  calc ((∑ j ∈ Finset.range m, k.choose j : ℕ) : ℝ)
      ≤ (4 : ℝ) ^ k / (3 : ℝ) ^ (k - m) := hnatR
    _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ k / (3 : ℝ) ^ (k - m)) := by rw [h4eq, mul_div_assoc]
    _ ≤ (2 : ℝ) ^ k * ((8 * (16 : ℝ) ^ (k / 4)) / (27 : ℝ) ^ (k / 4)) := by
        gcongr
    _ = (2 : ℝ) ^ k * (8 * (16 / 27 : ℝ) ^ (k / 4)) := by rw [mul_div_assoc, div_pow]
    _ ≤ (2 : ℝ) ^ k * (8 * (16 / 27 : ℝ) ^ m) := by gcongr

open Classical in
private lemma bad_for_large_layers_bound {n : ℕ} (hn : 12 ≤ n) (L : Layering n)
    (ha : n / 12 ≤ (layer0 L).card) (hc : n / 12 ≤ (layer2 L).card) :
    (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ) ≤
      2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
  classical
  have ha_pos : 0 < (layer0 L).card := by omega
  have hc_pos : 0 < (layer2 L).card := by omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp ha_pos
  obtain ⟨z2, hz2⟩ := Finset.card_pos.mp hc_pos
  have hx0' : L x0 = 0 := (Finset.mem_filter.mp hx0).2
  have hz2' : L z2 = 2 := (Finset.mem_filter.mp hz2).2
  let missIn (y : Fin n) : Finset (Finset (Fin n × Fin n)) :=
    (optionalPairs L \ (layer0 L ×ˢ {y})).powerset
  let missOut (y : Fin n) : Finset (Finset (Fin n × Fin n)) :=
    (optionalPairs L \ ({y} ×ˢ layer2 L)).powerset
  have hsub : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S) ⊆
      (layer1 L).biUnion (fun y => missIn y ∪ missOut y) := by
    intro S hS
    obtain ⟨hSpow, hnot⟩ := Finset.mem_filter.mp hS
    have hSsub : S ⊆ optionalPairs L := Finset.mem_powerset.mp hSpow
    have hex : ∃ y : Fin n, L y = 1 ∧
        ((∀ x : Fin n, L x = 0 → (x, y) ∉ S) ∨ (∀ z : Fin n, L z = 2 → (y, z) ∉ S)) := by
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨⟨x0, hx0'⟩, ⟨z2, hz2'⟩, fun y hy => ?_⟩
      exact hall y hy
    obtain ⟨y, hy1, hmiss⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩, ?_⟩
    rcases hmiss with hin | hout
    · apply Finset.mem_union_left
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_sdiff.mpr ⟨hSsub hp, ?_⟩
      intro hprod
      rcases p with ⟨x, y'⟩
      simp only [Finset.mem_product, Finset.mem_singleton, layer0, Finset.mem_filter,
        Finset.mem_univ, true_and] at hprod
      rcases hprod with ⟨hx, rfl⟩
      exact hin x hx hp
    · apply Finset.mem_union_right
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_sdiff.mpr ⟨hSsub hp, ?_⟩
      intro hprod
      rcases p with ⟨y', z⟩
      simp only [Finset.mem_product, Finset.mem_singleton, layer2, Finset.mem_filter,
        Finset.mem_univ, true_and] at hprod
      rcases hprod with ⟨rfl, hz⟩
      exact hout z hz hp
  have hcard_le : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card ≤
      ∑ y ∈ layer1 L, ((missIn y).card + (missOut y).card) := by
    calc ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card
        ≤ ((layer1 L).biUnion (fun y => missIn y ∪ missOut y)).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ layer1 L, (missIn y ∪ missOut y).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ layer1 L, ((missIn y).card + (missOut y).card) :=
          Finset.sum_le_sum fun y _ => Finset.card_union_le _ _
  have hterm : ∀ y ∈ layer1 L,
      (((missIn y).card + (missOut y).card : ℕ) : ℝ) ≤
        2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
    intro y hy
    have hsubIn : layer0 L ×ˢ {y} ⊆ optionalPairs L := by
      intro ⟨x, y'⟩ hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rw [optionalPairs_eq_union]
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hp.1, hp.2 ▸ hy⟩)
    have hsubOut : {y} ×ˢ layer2 L ⊆ optionalPairs L := by
      intro ⟨y', z⟩ hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rw [optionalPairs_eq_union]
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp.1 ▸ hy, hp.2⟩)
    have hcardIn : (missIn y).card = 2 ^ ((optionalPairs L).card - (layer0 L).card) := by
      dsimp only [missIn]
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset hsubIn,
        Finset.card_product, Finset.card_singleton, mul_one]
    have hcardOut : (missOut y).card = 2 ^ ((optionalPairs L).card - (layer2 L).card) := by
      dsimp only [missOut]
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset hsubOut,
        Finset.card_product, Finset.card_singleton, one_mul]
    have hleIn : (layer0 L).card ≤ (optionalPairs L).card := by
      simpa using Finset.card_le_card hsubIn
    have hleOut : (layer2 L).card ≤ (optionalPairs L).card := by
      simpa using Finset.card_le_card hsubOut
    have hpowIn : ((missIn y).card : ℝ) =
        (2 : ℝ)⁻¹ ^ (layer0 L).card * (((optionalPairs L).powerset).card : ℝ) := by
      rw [hcardIn, Finset.card_powerset]
      push_cast
      rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hleIn]
    have hpowOut : ((missOut y).card : ℝ) =
        (2 : ℝ)⁻¹ ^ (layer2 L).card * (((optionalPairs L).powerset).card : ℝ) := by
      rw [hcardOut, Finset.card_powerset]
      push_cast
      rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hleOut]
    push_cast
    rw [hpowIn, hpowOut]
    have h1 : (2 : ℝ)⁻¹ ^ (layer0 L).card ≤ (2 : ℝ)⁻¹ ^ (n / 12) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) ha
    have h2 : (2 : ℝ)⁻¹ ^ (layer2 L).card ≤ (2 : ℝ)⁻¹ ^ (n / 12) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hc
    have hnonneg : (0 : ℝ) ≤ (((optionalPairs L).powerset).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlayer1 : ((layer1 L).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using (layer1 L).card_le_univ)
  calc (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ)
      ≤ ∑ y ∈ layer1 L, (((missIn y).card + (missOut y).card : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
    _ ≤ ∑ _y ∈ layer1 L, (2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ((layer1 L).card : ℝ) *
          (2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ)) := by
          have hnn : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
            positivity
          exact mul_le_mul_of_nonneg_right hlayer1 hnn
    _ = 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by ring

private lemma badCount_le {n : ℕ} (hn : 108 ≤ n) :
    (badCount n : ℝ) ≤
      ((3 / 4 : ℝ) ^ n + 16 * (16 / 27 : ℝ) ^ (n / 12) +
        2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)) * (normalizer n : ℝ) := by
  classical
  let f : Layering n → ℝ := fun L =>
    (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ)
  let S_far : Finset (Layering n) :=
    Finset.univ.filter fun L => 3 * (layer1 L).card < n ∨ 2 * n < 3 * (layer1 L).card
  let S_small : Finset (Layering n) :=
    Finset.univ.filter fun L =>
      3 * (layer1 L).card ≤ 2 * n ∧ ((layer0 L).card < n / 12 ∨ (layer2 L).card < n / 12)
  let S_large : Finset (Layering n) :=
    Finset.univ.filter fun L => n / 12 ≤ (layer0 L).card ∧ n / 12 ≤ (layer2 L).card
  have hcover : (Finset.univ : Finset (Layering n)) ⊆ S_far ∪ S_small ∪ S_large := by
    intro L _
    by_cases hfar : 3 * (layer1 L).card < n ∨ 2 * n < 3 * (layer1 L).card
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfar⟩))
    · by_cases hsm : (layer0 L).card < n / 12 ∨ (layer2 L).card < n / 12
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hsm⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
  have hsplit : (badCount n : ℝ) ≤
      (∑ L ∈ S_far, f L) + (∑ L ∈ S_small, f L) + (∑ L ∈ S_large, f L) := by
    unfold badCount
    rw [Nat.cast_sum]
    have hnn : ∀ L : Layering n, 0 ≤ f L := fun _ => Nat.cast_nonneg _
    have hsum_union : ∀ A B : Finset (Layering n),
        (∑ L ∈ A ∪ B, f L) ≤ (∑ L ∈ A, f L) + ∑ L ∈ B, f L := by
      intro A B
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
      have h2 : 0 ≤ ∑ L ∈ A ∩ B, f L := Finset.sum_nonneg fun L _ => hnn L
      linarith
    calc ∑ L : Layering n, f L
        ≤ ∑ L ∈ S_far ∪ S_small ∪ S_large, f L :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun L _ _ => hnn L)
      _ ≤ (∑ L ∈ S_far ∪ S_small, f L) + ∑ L ∈ S_large, f L :=
          hsum_union (S_far ∪ S_small) S_large
      _ ≤ (∑ L ∈ S_far, f L) + (∑ L ∈ S_small, f L) + ∑ L ∈ S_large, f L := by
          gcongr
          exact hsum_union S_far S_small
  have hfar_bound : (∑ L ∈ S_far, f L) ≤ (3 / 4 : ℝ) ^ n * (normalizer n : ℝ) := by
    have hterm : ∀ L ∈ S_far, f L ≤ (2 : ℝ) ^ ((n / 2) * (n - n / 2)) / (4 : ℝ) ^ n := by
      intro L hL
      have hfar := (Finset.mem_filter.mp hL).2
      have hb : (layer1 L).card ≤ n := by
        simpa [Fintype.card_fin] using (layer1 L).card_le_univ
      have hgap := far_b_exp_gap hn hb hfar
      have hle_pow : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card ≤
          2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
        calc ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card
            ≤ ((optionalPairs L).powerset).card := Finset.card_filter_le _ _
          _ = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
              rw [Finset.card_powerset, optionalPairs_card]
      have hmul : (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) * (4 : ℝ) ^ n ≤
          (2 : ℝ) ^ ((n / 2) * (n - n / 2)) := by
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
          rw [pow_mul]; norm_num
        rw [h4, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hgap
      have hcast : f L ≤ (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) := by
        change (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ) ≤ _
        exact_mod_cast hle_pow
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans hmul
    have hcard_far : (S_far.card : ℝ) ≤ (3 : ℝ) ^ n := by
      have h1 : S_far.card ≤ Fintype.card (Layering n) := Finset.card_le_univ S_far
      have h2 : Fintype.card (Layering n) = 3 ^ n := by
        simp [Layering, Fintype.card_fin]
      exact_mod_cast (h1.trans_eq h2)
    have hmid : ((2 : ℝ) ^ ((n / 2) * (n - n / 2))) ≤ (normalizer n : ℝ) := by
      exact_mod_cast normalizer_ge_mid n
    calc ∑ L ∈ S_far, f L
        ≤ ∑ _L ∈ S_far, ((2 : ℝ) ^ ((n / 2) * (n - n / 2)) / (4 : ℝ) ^ n) :=
          Finset.sum_le_sum hterm
      _ = (S_far.card : ℝ) * ((2 : ℝ) ^ ((n / 2) * (n - n / 2)) / (4 : ℝ) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ n * ((normalizer n : ℝ) / (4 : ℝ) ^ n) := by
          gcongr
      _ = (3 / 4 : ℝ) ^ n * (normalizer n : ℝ) := by
          rw [div_pow]; ring
  have hsmall_bound : (∑ L ∈ S_small, f L) ≤
      16 * (16 / 27 : ℝ) ^ (n / 12) * (normalizer n : ℝ) := by
    have hle_pow : ∀ L : Layering n,
        f L ≤ (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) := by
      intro L
      have h1 : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card ≤
          2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
        calc ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card
            ≤ ((optionalPairs L).powerset).card := Finset.card_filter_le _ _
          _ = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
              rw [Finset.card_powerset, optionalPairs_card]
      change (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ) ≤ _
      exact_mod_cast h1
    calc ∑ L ∈ S_small, f L
        ≤ ∑ L ∈ S_small, (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) :=
          Finset.sum_le_sum fun L _ => hle_pow L
      _ = ∑ M ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun M => 3 * M.card ≤ 2 * n),
            ∑ L ∈ S_small.filter (fun L => layer1 L = M),
              (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun L : Layering n => layer1 L)]
          intro L hL
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2.1⟩
      _ ≤ ∑ M ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun M => 3 * M.card ≤ 2 * n),
            16 * (16 / 27 : ℝ) ^ (n / 12) *
              ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by
          refine Finset.sum_le_sum fun M hM => ?_
          have hMle : 3 * M.card ≤ 2 * n := (Finset.mem_filter.mp hM).2
          have hconst :
              (∑ L ∈ S_small.filter (fun L => layer1 L = M),
                (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card))) =
              ((S_small.filter (fun L => layer1 L = M)).card : ℝ) *
                (2 : ℝ) ^ (M.card * (n - M.card)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [(Finset.mem_filter.mp hL).2]
          rw [hconst]
          have hsubM : S_small.filter (fun L => layer1 L = M) ⊆
              (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < n / 12) ∪
              (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer2 L).card < n / 12) := by
            intro L hL
            obtain ⟨hLsm, hLM⟩ := Finset.mem_filter.mp hL
            rcases (Finset.mem_filter.mp hLsm).2.2 with h0 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLM, h0⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLM, h2⟩)
          have hcardM : ((S_small.filter (fun L => layer1 L = M)).card : ℝ) ≤
              2 * ((∑ j ∈ Finset.range (n / 12), (n - M.card).choose j : ℕ) : ℝ) := by
            have hc1 := (Finset.card_le_card hsubM).trans (Finset.card_union_le _ _)
            rw [card_layering_fixed_M_small_layer0, card_layering_fixed_M_small_layer2, ← two_mul] at hc1
            exact_mod_cast hc1
          have htail := binom_tail_bound (k := n - M.card) (m := n / 12) (by omega)
          have hcardM2 : ((S_small.filter (fun L => layer1 L = M)).card : ℝ) ≤
              16 * (16 / 27 : ℝ) ^ (n / 12) * (2 : ℝ) ^ (n - M.card) := by
            nlinarith
          have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (M.card * (n - M.card)) := by positivity
          calc ((S_small.filter (fun L => layer1 L = M)).card : ℝ) * (2 : ℝ) ^ (M.card * (n - M.card))
              ≤ (16 * (16 / 27 : ℝ) ^ (n / 12) * (2 : ℝ) ^ (n - M.card)) *
                  (2 : ℝ) ^ (M.card * (n - M.card)) :=
                mul_le_mul_of_nonneg_right hcardM2 hpow_nn
            _ = 16 * (16 / 27 : ℝ) ^ (n / 12) *
                  ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by ring
      _ ≤ ∑ M : Finset (Fin n),
            16 * (16 / 27 : ℝ) ^ (n / 12) *
              ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = 16 * (16 / 27 : ℝ) ^ (n / 12) *
            ∑ M : Finset (Fin n), ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by
          rw [← Finset.mul_sum]
      _ = 16 * (16 / 27 : ℝ) ^ (n / 12) * (normalizer n : ℝ) := by
          congr 1
          have hsumM : (∑ M : Finset (Fin n), 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
              normalizer n := by
            rw [← sum_powerset_card_eq_normalizer]
            have h1 : ∀ L : Layering n,
                ((optionalPairs L).powerset).card = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
              intro L; rw [Finset.card_powerset, optionalPairs_card]
            simp_rw [h1]
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun L : Layering n => layer1 L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun M _ => ?_
            calc 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))
                = (Finset.univ.filter (fun L : Layering n => layer1 L = M)).card *
                    2 ^ (M.card * (n - M.card)) := by rw [card_layering_fixed_M]
              _ = ∑ _L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
                    2 ^ (M.card * (n - M.card)) := by rw [Finset.sum_const, smul_eq_mul]
              _ = ∑ L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
                    2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
                  refine Finset.sum_congr rfl fun L hL => ?_
                  rw [(Finset.mem_filter.mp hL).2]
          exact_mod_cast hsumM
  have hlarge_bound : (∑ L ∈ S_large, f L) ≤
      2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (normalizer n : ℝ) := by
    calc ∑ L ∈ S_large, f L
        ≤ ∑ L ∈ S_large,
            2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
          refine Finset.sum_le_sum fun L hL => ?_
          obtain ⟨ha, hc⟩ := (Finset.mem_filter.mp hL).2
          exact bad_for_large_layers_bound (by omega) L ha hc
      _ ≤ ∑ L : Layering n,
            2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) *
            ∑ L : Layering n, (((optionalPairs L).powerset).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (normalizer n : ℝ) := by
          rw [← Nat.cast_sum, sum_powerset_card_eq_normalizer]
  nlinarith

private lemma tendsto_div12 : Tendsto (fun n : ℕ => n / 12) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨12 * b, fun n hn => by omega⟩

private lemma tendsto_badCount_div_normalizer :
    Tendsto (fun n : ℕ => (badCount n : ℝ) / (normalizer n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => 16 * (16 / 27 : ℝ) ^ (n / 12)) atTop (nhds 0) := by
    have hbase : Tendsto (fun m : ℕ => 16 * (16 / 27 : ℝ) ^ m) atTop (nhds (16 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 16
    simpa [Function.comp_def] using hbase.comp tendsto_div12
  have h3 : Tendsto (fun n : ℕ => 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)) atTop (nhds 0) := by
    have hbase1 : Tendsto (fun m : ℕ => ((m : ℝ) ^ 1) / (2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have hbase0 : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdom : Tendsto (fun n : ℕ =>
        24 * (((n / 12 : ℕ) : ℝ) ^ 1 / (2 : ℝ) ^ (n / 12)) + 24 * (2 : ℝ)⁻¹ ^ (n / 12))
        atTop (nhds 0) := by
      have ha := (hbase1.const_mul 24).comp tendsto_div12
      have hb := (hbase0.const_mul 24).comp tendsto_div12
      simpa using ha.add hb
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hdom
    have hn_le : (n : ℝ) ≤ 12 * ((n / 12 : ℕ) : ℝ) + 12 := by
      exact_mod_cast (show n ≤ 12 * (n / 12) + 12 by omega)
    have hinv : (2 : ℝ)⁻¹ ^ (n / 12) = 1 / (2 : ℝ) ^ (n / 12) := by
      rw [inv_pow, one_div]
    calc 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)
        ≤ 2 * (12 * ((n / 12 : ℕ) : ℝ) + 12) * (2 : ℝ)⁻¹ ^ (n / 12) := by
          gcongr
      _ = 24 * (((n / 12 : ℕ) : ℝ) ^ 1 / (2 : ℝ) ^ (n / 12)) + 24 * (2 : ℝ)⁻¹ ^ (n / 12) := by
          rw [pow_one, hinv]; ring
  have hsum : Tendsto (fun n : ℕ =>
      (3 / 4 : ℝ) ^ n + 16 * (16 / 27 : ℝ) ^ (n / 12) +
        2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)) atTop (nhds 0) := by
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 108] with n hn
  have hpos : (0 : ℝ) < (normalizer n : ℝ) := Nat.cast_pos.mpr (normalizer_pos n)
  exact (div_le_iff₀ hpos).mpr (badCount_le hn)

end OMA.P_mo_491212_R1_H1

theorem OMA.rigidity491212 : OMA.R_mo_491212_R1.H1 := by
  unfold OMA.R_mo_491212_R1.H1
  have hlow : Filter.Tendsto
      (fun n : ℕ => 1 - (OMA.P_mo_491212_R1_H1.badCount n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub OMA.P_mo_491212_R1_H1.tendsto_badCount_div_normalizer
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun n => ?_
    have hpos : (0 : ℝ) < (OMA.S_mo_491212.normalizer n : ℝ) :=
      Nat.cast_pos.mpr (OMA.P_mo_491212_R1_H1.normalizer_pos n)
    have hadd : (OMA.P_mo_491212_R1_H1.goodCount n : ℝ) +
        (OMA.P_mo_491212_R1_H1.badCount n : ℝ) = (OMA.S_mo_491212.normalizer n : ℝ) := by
      exact_mod_cast OMA.P_mo_491212_R1_H1.goodCount_add_badCount n
    have hle : (OMA.P_mo_491212_R1_H1.goodCount n : ℝ) ≤
        (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) := by
      exact_mod_cast OMA.P_mo_491212_R1_H1.goodCount_le_imgCard n
    change 1 - (OMA.P_mo_491212_R1_H1.badCount n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ) ≤
      (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ)
    rw [sub_le_iff_le_add, ← add_div, one_le_div hpos]
    linarith
  · refine Filter.Eventually.of_forall fun n => ?_
    have hpos : (0 : ℝ) < (OMA.S_mo_491212.normalizer n : ℝ) :=
      Nat.cast_pos.mpr (OMA.P_mo_491212_R1_H1.normalizer_pos n)
    have hle : (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) ≤
        (OMA.S_mo_491212.normalizer n : ℝ) := by
      exact_mod_cast OMA.P_mo_491212_R1_H1.imgCard_le_normalizer n
    change (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ) ≤ 1
    exact (div_le_one hpos).mpr hle

namespace KR
open OMA.S_mo_491212 Filter
open scoped BigOperators
noncomputable section

abbrev PO (n : ℕ) := {r : OMA.S_mo_491212.Rel n // OMA.S_mo_491212.IsPartialOrder r}

namespace PO
variable {n : ℕ} (p : PO n)

def strict (x y : Fin n) : Prop := p.val x y = true ∧ x ≠ y

def arc (x y : Fin n) : Prop :=
  p.strict x y ∧ ∀ z, p.strict x z → p.strict z y → False

def adj (x y : Fin n) : Prop := p.arc x y ∨ p.arc y x

def rank (x : Fin n) : ℕ := (Finset.univ.filter fun z => p.val z x = true).card

theorem refl (x : Fin n) : p.val x x = true := p.property.1.1 x

theorem trans {x y z : Fin n} (h : p.val x y = true) (k : p.val y z = true) :
    p.val x z = true := p.property.1.2 x y z h k

theorem asym {x y : Fin n} (h : p.strict x y) (k : p.val y x = true) : False :=
  h.2 (p.property.2 x y h.1 k)

theorem chain {x y z : Fin n} (h : p.strict x y) (k : p.strict y z) : p.strict x z :=
  ⟨p.trans h.1 k.1, fun e => p.asym h (e.symm ▸ k.1)⟩

theorem flip {x y : Fin n} (h : p.adj x y) : p.adj y x := h.symm

theorem rank_lt {x y : Fin n} (h : p.strict x y) : p.rank x < p.rank y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.trans (Finset.mem_filter.mp hz).2 h.1⟩
  · intro sub
    exact p.asym h (Finset.mem_filter.mp
      (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ y, p.refl y⟩))).2

theorem rank_bound (x : Fin n) : p.rank x ≤ n := by
  simpa [rank] using (Finset.card_le_univ (Finset.univ.filter fun z => p.val z x = true))

theorem arc_iff {x y : Fin n} : p.arc x y ↔ p.adj x y ∧ p.rank x < p.rank y := by
  refine ⟨fun h => ⟨Or.inl h, p.rank_lt h.1⟩, ?_⟩
  rintro ⟨h | h, hlt⟩
  · exact h
  · exact False.elim (lt_asymm hlt (p.rank_lt h.1))

/-- A comparison can be proved by concatenating cover comparisons. -/
theorem extend {r : Fin n → Fin n → Prop} (step : ∀ x y, p.arc x y → r x y)
    (cat : ∀ x y z, r x y → r y z → r x z)
    (x y : Fin n) (h : p.strict x y) : r x y := by
  by_cases he : ∃ z, p.strict x z ∧ p.strict z y
  · obtain ⟨z, hxz, hzy⟩ := he
    have h₁ := p.rank_lt hxz
    have h₂ := p.rank_lt hzy
    exact cat x z y (extend step cat x z hxz) (extend step cat z y hzy)
  · exact step x y ⟨h, fun z a b => he ⟨z, a, b⟩⟩
termination_by p.rank y - p.rank x
decreasing_by all_goals omega

theorem le_of_arc {q : PO n} (h : ∀ x y, p.arc x y → q.val x y = true)
    (x y : Fin n) (hxy : p.val x y = true) : q.val x y = true := by
  by_cases e : x = y
  · subst y
    exact q.refl x
  · exact p.extend (r := fun a b => q.val a b = true) h
      (fun _ _ _ => q.trans) x y ⟨hxy, e⟩

theorem ext_arcs {q : PO n} (h : ∀ x y, p.arc x y ↔ q.arc x y) : p = q := by
  apply Subtype.ext
  funext x y
  exact Bool.eq_iff_iff.mpr
    ⟨p.le_of_arc (fun i j e => ((h i j).mp e).1.1) x y,
     q.le_of_arc (fun i j e => ((h i j).mpr e).1.1) x y⟩

theorem ext_off {q : PO n} (v : Fin n)
    (off : ∀ x y, x ≠ v → y ≠ v → p.val x y = q.val x y)
    (atv : ∀ x y, x = v ∨ y = v → (p.arc x y ↔ q.arc x y)) : p = q := by
  have h : ∀ a b : PO n, (∀ x y, x ≠ v → y ≠ v → a.val x y = b.val x y) →
      (∀ x y, x = v ∨ y = v → (a.arc x y ↔ b.arc x y)) →
      ∀ x y, a.arc x y → b.val x y = true := by
    intro a b h₁ h₂ x y he
    by_cases e : x = v ∨ y = v
    · exact ((h₂ x y e).mp he).1.1
    · rw [← h₁ x y (fun r => e (.inl r)) (fun r => e (.inr r))]
      exact he.1.1
  apply Subtype.ext
  funext x y
  exact Bool.eq_iff_iff.mpr ⟨p.le_of_arc (h p q off atv) x y,
    q.le_of_arc (h q p (fun i j a b => (off i j a b).symm)
      (fun i j e => (atv i j e).symm)) x y⟩

theorem no_triangle {x y z : Fin n} (a : p.adj x y) (b : p.adj y z) (c : p.adj z x) :
    False := by
  have aux : ∀ i j k, p.arc i j → p.arc j k → p.adj k i → False := by
    intro i j k hij hjk hki
    rcases hki with h | h
    · exact p.asym (p.chain hij.1 hjk.1) h.1.1
    · exact h.2 j hij.1 hjk.1
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    solve
    | exact aux _ _ _ a b (.inl c)
    | exact aux _ _ _ a b (.inr c)
    | exact aux _ _ _ b c (.inl a)
    | exact aux _ _ _ b c (.inr a)
    | exact aux _ _ _ c a (.inl b)
    | exact aux _ _ _ c a (.inr b)
    | exact aux _ _ _ b a (.inl c)
    | exact aux _ _ _ b a (.inr c)
    | exact aux _ _ _ c b (.inl a)
    | exact aux _ _ _ c b (.inr a)
    | exact aux _ _ _ a c (.inl b)
    | exact aux _ _ _ a c (.inr b)

/-- All common neighbors of endpoints of a directed two-step are intermediate. -/
theorem square {x y z w : Fin n} (a : p.arc x y) (b : p.arc y z)
    (c : p.adj x w) (d : p.adj w z) : p.arc x w ∧ p.arc w z := by
  have hxz := p.chain a.1 b.1
  rcases c with c | c <;> rcases d with d | d
  · exact ⟨c, d⟩
  · exact False.elim (c.2 z hxz d.1)
  · exact False.elim (d.2 x c.1 hxz)
  · exact False.elim (p.asym hxz (p.chain d.1 c.1).1)

def link (s : Finset (Fin n)) (x z : Fin n) : Prop :=
  ∃ y ∈ s, p.arc x y ∧ p.arc y z

theorem missing_cell {A B : Finset (Fin n)} {x z b d : Fin n}
    (a : p.link B x z) (c : p.link A b d)
    (xb : p.adj x b) (zb : p.adj z b) (xd : p.adj x d) : False := by
  obtain ⟨y, _, xy, yz⟩ := a
  obtain ⟨w, _, bw, wd⟩ := c
  have h := (p.square xy yz xb (p.flip zb)).1
  have k := (p.square bw wd (p.flip xb) xd).1
  exact p.asym h.1 k.1.1

open scoped Classical

def bit (a b : Fin n) : Bool := decide (p.arc a b)

theorem bit_yes {a b : Fin n} (h : p.arc a b) : p.bit a b = true := by
  simp [bit, h]

theorem bit_no {a b : Fin n} (h : p.arc b a) : p.bit a b = false := by
  have : ¬ p.arc a b := fun e => p.asym e.1 h.1.1
  simp [bit, this]

theorem same_on_square {a a' b z : Fin n} (ab : p.adj a b) (az : p.adj a z)
    (cb : p.adj a' b) (cz : p.adj a' z) (hne : p.bit a b ≠ p.bit a z) :
    p.bit a' b = p.bit a b ∧ p.bit a' z = p.bit a z := by
  rcases ab with ab | ab <;> rcases az with az | az
  · exact False.elim (hne ((p.bit_yes ab).trans (p.bit_yes az).symm))
  · obtain ⟨h, k⟩ := p.square az ab (p.flip cz) cb
    rw [p.bit_yes ab, p.bit_no az, p.bit_no h, p.bit_yes k]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h, k⟩ := p.square ab az (p.flip cb) cz
    rw [p.bit_no ab, p.bit_yes az, p.bit_no h, p.bit_yes k]
    exact ⟨rfl, rfl⟩
  · exact False.elim (hne ((p.bit_no ab).trans (p.bit_no az).symm))

def nb (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n) := S.filter (p.adj x)

@[simp] theorem mem_nb {S : Finset (Fin n)} {x b : Fin n} :
    b ∈ p.nb S x ↔ b ∈ S ∧ p.adj x b := Finset.mem_filter

/-- No empty t by t rectangle between A and B. -/
def Dense (A B : Finset (Fin n)) (t : ℕ) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B, t ≤ X.card → t ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, p.adj x y

def rowSign (C : Finset (Fin n)) (a : Fin n) : Bool :=
  decide (∃ z ∈ C, p.arc a z)

theorem clean_sign {A C : Finset (Fin n)}
    (clean : ∀ b ∈ C, ∀ z ∈ C, ¬ p.link A b z)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ C) (e : p.adj a b) :
    p.bit a b = p.rowSign C a := by
  rcases e with h | h
  · rw [p.bit_yes h]
    exact (decide_eq_true (show ∃ z ∈ C, p.arc a z from ⟨b, hb, h⟩)).symm
  · have hn : ¬ ∃ z ∈ C, p.arc a z := by
      rintro ⟨z, hz, haz⟩
      exact clean b hb z hz ⟨a, ha, h, haz⟩
    simp [p.bit_no h, rowSign, hn]

def disagrees (s : Fin n → Bool) (b a : Fin n) : Prop := p.bit a b ≠ s a

theorem agree_status {s : Fin n → Bool} {a a' b z : Fin n}
    (ab : p.adj a b) (az : p.adj a z) (cb : p.adj a' b) (cz : p.adj a' z)
    (ea : p.bit a z = s a) (ec : p.bit a' z = s a') :
    p.disagrees s b a ↔ p.disagrees s b a' := by
  unfold disagrees
  rw [← ea, ← ec]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := p.same_on_square ab az cb cz h
    rwa [h₁, h₂]
  · intro h
    obtain ⟨h₁, h₂⟩ := p.same_on_square cb cz ab az h
    rwa [h₁, h₂]

/-- All occupied cells of a column have the same disagreement status. -/
theorem uniform_column {A B C : Finset (Fin n)} {t : ℕ} {s : Fin n → Bool}
    (dense : p.Dense A B t) (sub : C ⊆ B)
    (many : ∀ a ∈ A, t ≤ (p.nb C a).card)
    (signs : ∀ a ∈ A, ∀ z ∈ C, p.adj a z → p.bit a z = s a)
    {b : Fin n} (deg : 2*t ≤ (p.nb A b).card)
    {a c : Fin n} (ha : a ∈ p.nb A b) (hc : c ∈ p.nb A b)
    (bad : p.disagrees s b a) : p.disagrees s b c := by
  have small : ∀ x ∈ p.nb A b, ∀ U ⊆ p.nb A b,
      (∀ u ∈ U, ¬ (p.disagrees s b x ↔ p.disagrees s b u)) → U.card < t := by
    intro x hx U hU hop
    obtain ⟨hxa, hbx⟩ := p.mem_nb.mp hx
    by_contra! hcard
    obtain ⟨u, hu, z, hz, huz⟩ := dense U
      (fun u hu => (p.mem_nb.mp (hU hu)).1) (p.nb C x)
      (fun z hz => sub (p.mem_nb.mp hz).1) hcard (many x hxa)
    obtain ⟨hzc, hxz⟩ := p.mem_nb.mp hz
    obtain ⟨hua, hbu⟩ := p.mem_nb.mp (hU hu)
    exact hop u hu (p.agree_status (p.flip hbx) hxz (p.flip hbu) huz
      (signs x hxa z hzc hxz) (signs u hua z hzc huz))
  by_contra good
  have h₁ := small a ha ((p.nb A b).filter fun u => ¬ p.disagrees s b u)
    (Finset.filter_subset _ _) (fun u hu h => (Finset.mem_filter.mp hu).2 (h.mp bad))
  have h₂ := small c hc ((p.nb A b).filter (p.disagrees s b))
    (Finset.filter_subset _ _) (fun u hu h => good (h.mpr (Finset.mem_filter.mp hu).2))
  have he := Finset.card_filter_add_card_filter_not (s := p.nb A b) (p.disagrees s b)
  omega

def flipped (A B : Finset (Fin n)) (s : Fin n → Bool) : Finset (Fin n) :=
  B.filter fun b => ∃ a ∈ p.nb A b, p.disagrees s b a

def Encodes (A B : Finset (Fin n)) (s : Fin n → Bool) (J : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, p.adj a b → (b ∈ J ↔ p.bit a b ≠ s a)

/-- The set W used to find the signs is not part of the encoding. -/
theorem encode {A B W : Finset (Fin n)} {t : ℕ}
    (dense : p.Dense A B t)
    (many : ∀ a ∈ A, t ≤ (p.nb (B \ W) a).card)
    (deg : ∀ b ∈ B, 2*t ≤ (p.nb A b).card)
    (clean : ∀ b ∈ B \ W, ∀ z ∈ B \ W, ¬ p.link A b z) :
    ∃ s J, J ⊆ W ∧ J ⊆ B ∧ p.Encodes A B s J := by
  let s := p.rowSign (B \ W)
  have hs : ∀ a ∈ A, ∀ z ∈ B \ W, p.adj a z → p.bit a z = s a :=
    fun _ ha _ hz h => p.clean_sign clean ha hz h
  refine ⟨s, p.flipped A B s, ?_, Finset.filter_subset _ _, ?_⟩
  · intro b hb
    obtain ⟨hb, a, ha, h⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha, hba⟩ := p.mem_nb.mp ha
    by_contra hw
    exact h (hs a ha b (Finset.mem_sdiff.mpr ⟨hb, hw⟩) (p.flip hba))
  · intro a ha b hb e
    have hmem : a ∈ p.nb A b := p.mem_nb.mpr ⟨ha, p.flip e⟩
    constructor
    · intro hj
      obtain ⟨_, c, hc, h⟩ := Finset.mem_filter.mp hj
      exact p.uniform_column dense Finset.sdiff_subset many hs (deg b hb) hc hmem h
    · intro h
      exact Finset.mem_filter.mpr ⟨hb, a, hmem, h⟩

theorem forced_sign {A B J : Finset (Fin n)} {s : Fin n → Bool}
    (enc : p.Encodes A B s J) {b z : Fin n}
    (hb : b ∈ B) (hz : z ∈ B) (hj : b ∈ J) (hzj : z ∉ J) :
    ∃ u : Bool, ∀ a ∈ A, p.adj a b → p.adj a z → s a = u := by
  have good : ∀ a ∈ A, p.adj a z → p.bit a z = s a := by
    intro a ha e
    exact not_not.mp (mt (enc a ha z hz e).mpr hzj)
  by_cases h : ∃ a ∈ A, p.adj a b ∧ p.adj a z
  · obtain ⟨a, ha, ab, az⟩ := h
    refine ⟨s a, fun c hc cb cz => ?_⟩
    have hne : p.bit a b ≠ p.bit a z := by
      rw [good a ha az]
      exact (enc a ha b hb ab).mp hj
    rw [← good c hc cz, ← good a ha az]
    exact (p.same_on_square ab az cb cz hne).2
  · exact ⟨false, fun a ha ab az => False.elim (h ⟨a, ha, ab, az⟩)⟩

end PO

open scoped Classical

/-- A relation of descriptions need only be single-valued in the decoding direction. -/
theorem count_by_codes {α β : Type*} [Finite β] {P : α → Prop} (r : α → β → Prop)
    (exists_code : ∀ p, P p → ∃ c, r p c)
    (unique : ∀ p q c, r p c → r q c → p = q) :
    Nat.card {p // P p} ≤ Nat.card β := by
  have h : ∀ p : {p // P p}, ∃ c, r p.val c := fun p => exists_code p p.property
  choose f hf using h
  apply Nat.card_le_card_of_injective f
  intro p q he
  exact Subtype.ext (unique _ _ (f q) (he ▸ hf p) (hf q))

theorem count_cover {α ι : Type*} [Finite α] [Fintype ι]
    {P : α → Prop} (Q : ι → α → Prop) (h : ∀ a, P a → ∃ i, Q i a) :
    Nat.card {a // P a} ≤ ∑ i, Nat.card {a // Q i a} := by
  rw [← Nat.card_sigma]
  refine count_by_codes (fun a (c : Σ i, {a // Q i a}) => a = c.2.val) ?_ ?_
  · intro a ha
    obtain ⟨i, hi⟩ := h a ha
    exact ⟨⟨i, a, hi⟩, rfl⟩
  · exact fun _ _ _ hp hq => hp.trans hq.symm

def wt (n b : ℕ) : ℕ := 2^(n-b) * 2^(b*(n-b))

theorem sum_wt {α : Type*} (S : Finset α) :
    ∑ B ∈ S.powerset, wt S.card B.card = normalizer S.card := by
  rw [Finset.sum_powerset, normalizer]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_powersetCard b S (wt S.card), smul_eq_mul, wt, mul_assoc]

theorem norm_pos (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun b => n.choose b * 2^(n-b) * 2^(b*(n-b)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos n)))
  simp

theorem wt_succ {n b : ℕ} (hb : b ≤ n) :
    2^((n+1)/2) * wt n b ≤ wt (n+1) b + wt (n+1) (b+1) := by
  have h : n + 1 - b = n - b + 1 := by omega
  have h₁ : wt (n+1) b = 2^(b+1) * wt n b := by
    unfold wt
    rw [h, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have h₂ : wt (n+1) (b+1) = 2^(n-b) * wt n b := by
    unfold wt
    rw [Nat.add_sub_add_right, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [h₁, h₂, ← add_mul]
  apply Nat.mul_le_mul_right
  rcases le_total ((n+1)/2) (b+1) with hle | hle
  · exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle) (Nat.le_add_right _ _)
  · exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (n+1)/2 ≤ n-b by omega)) (Nat.le_add_left _ _)

theorem norm_succ (n : ℕ) : 2^((n+1)/2) * normalizer n ≤ normalizer (n+1) := by
  let v : Fin (n+1) := Fin.last n
  let S : Finset (Fin (n+1)) := Finset.univ.erase v
  have hv : v ∉ S := Finset.notMem_erase _ _
  have hs : S.card = n := by simp [S, Finset.card_erase_of_mem]
  have h₁ := sum_wt S
  have h₂ := sum_wt (insert v S)
  rw [hs] at h₁
  rw [Finset.card_insert_of_notMem hv, hs, Finset.sum_powerset_insert hv] at h₂
  rw [← h₁, ← h₂, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b hb
  have hsub := Finset.mem_powerset.mp hb
  rw [Finset.card_insert_of_notMem (fun h => hv (hsub h))]
  exact wt_succ ((Finset.card_le_card hsub).trans hs.le)

def thin (α : Type*) [Fintype α] (k : ℕ) : Finset (Finset α) :=
  (Finset.univ : Finset α).powerset.filter fun s => s.card ≤ k

@[simp] theorem mem_thin {α : Type*} [Fintype α] {k : ℕ} {s : Finset α} :
    s ∈ thin α k ↔ s.card ≤ k := by simp [thin]

theorem thin_le (α : Type*) [Fintype α] (k : ℕ) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    ((thin α k).card : ℝ) * x^k ≤ (1+x)^Fintype.card α := by
  have h := Finset.prod_one_add (f := fun _ : α => x) Finset.univ
  simp only [Finset.prod_const, Finset.card_univ] at h
  rw [h, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum (g := fun a : Finset α => x^a.card) ?_).trans ?_
  · exact fun a ha => pow_le_pow_of_le_one hx.le hx' (mem_thin.mp ha)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => pow_nonneg hx.le _)

namespace PO
variable {n : ℕ} (p : PO n)

def incident (v : Fin n) : Finset (Fin n × Bool) :=
  (p.nb Finset.univ v).image fun x => (x, p.bit v x)

theorem card_incident (v : Fin n) :
    (p.incident v).card ≤ (p.nb Finset.univ v).card := Finset.card_image_le

theorem out_iff (v x : Fin n) : (x, true) ∈ p.incident v ↔ p.arc v x := by
  simp only [incident, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨y, _, rfl, e⟩
    exact of_decide_eq_true e
  · intro h
    exact ⟨x, p.mem_nb.mpr ⟨Finset.mem_univ _, Or.inl h⟩, rfl, p.bit_yes h⟩

theorem in_iff (v x : Fin n) : (x, false) ∈ p.incident v ↔ p.arc x v := by
  simp only [incident, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, e⟩
    rcases (p.mem_nb.mp hy).2 with h | h
    · rw [p.bit_yes h] at e
      contradiction
    · exact h
  · intro h
    exact ⟨x, p.mem_nb.mpr ⟨Finset.mem_univ _, Or.inr h⟩, rfl, p.bit_no h⟩

def erase (q : PO (n+1)) (v : Fin (n+1)) : PO n :=
  ⟨fun x y => q.val (v.succAbove x) (v.succAbove y),
    ⟨⟨fun _ => q.refl _, fun _ _ _ => q.trans⟩,
      fun _ _ a b => Fin.succAbove_right_injective (q.property.2 _ _ a b)⟩⟩

theorem ext_erase {q r : PO (n+1)} {v : Fin (n+1)}
    (h : q.erase v = r.erase v) (e : q.incident v = r.incident v) : q = r := by
  apply q.ext_off v
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hy
    exact congrArg (fun t : PO n => t.val a b) h
  · rintro x y (rfl | rfl)
    · rw [← q.out_iff, ← r.out_iff, e]
    · rw [← q.in_iff, ← r.in_iff, e]

def Sparse (k : ℕ) : Prop := ∃ v, (p.nb Finset.univ v).card ≤ k

theorem sparse_bound (n k : ℕ) :
    Nat.card {p : PO (n+1) // p.Sparse k} ≤
      (n+1) * (partialOrderCount n * (thin (Fin (n+1) × Bool) k).card) := by
  let T := thin (Fin (n+1) × Bool) k
  have hc : Nat.card (Fin (n+1) × PO n × ↥T) =
      (n+1) * (partialOrderCount n * T.card) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_finsetCard T]
    simp only [Nat.card_fin, partialOrderCount, PO]
  rw [← hc]
  refine count_by_codes (fun p (c : Fin (n+1) × PO n × ↥T) =>
    p.erase c.1 = c.2.1 ∧ p.incident c.1 = c.2.2.val) ?_ ?_
  · rintro p ⟨v, hv⟩
    exact ⟨⟨v, p.erase v, p.incident v, mem_thin.mpr ((p.card_incident v).trans hv)⟩,
      rfl, rfl⟩
  · intro a b c h g
    exact ext_erase (h.1.trans g.1.symm) (h.2.trans g.2.symm)

end PO

/-- We allow both signs as separate elements in the ambient set. -/
theorem incident_volume (n : ℕ) (hn : 128 ≤ n) :
    ((thin (Fin n × Bool) (n/32)).card : ℝ) * 2^(n/8) ≤ (2:ℝ)^(n/2) := by
  have h := thin_le (Fin n × Bool) (n/32) (1/32) (by norm_num) (by norm_num)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have h₁ : ((thin (Fin n × Bool) (n/32)).card : ℝ) ≤
      (1+1/32:ℝ)^(n*2) * 2^(5*(n/32)) := by
    rw [pow_mul (2:ℝ) 5, show (2:ℝ)^5 = 32 by norm_num, ← div_le_iff₀ (by positivity)]
    simpa only [one_div, inv_pow, div_eq_mul_inv, one_mul] using h
  have h₂ : (1+1/32:ℝ)^(n*2) ≤ (2:ℝ)^(n/8+1) := by
    calc
      _ ≤ (1+1/32:ℝ)^(16*(n/8+1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ ≤ ((2:ℝ)^(n/8+1) * 2^(5*(n/32))) * 2^(n/8) :=
      mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
        (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

def core (n : ℕ) := Nat.card {p : PO n // ¬ p.Sparse (n/32)}

def ratio (n : ℕ) : ℝ := (partialOrderCount n : ℝ) / normalizer n

def loss (n : ℕ) : ℝ := n / (2:ℝ)^(n/8)

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by unfold loss; positivity

theorem split_count (n : ℕ) : partialOrderCount n =
    core n + Nat.card {p : PO n // p.Sparse (n/32)} := by
  change Nat.card (PO n) = Nat.card {p : PO n // ¬ p.Sparse (n/32)} + _
  let := Fintype.ofFinite (PO n)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  exact (Nat.sub_add_cancel (Fintype.card_subtype_le (fun p : PO n => p.Sparse (n/32)))).symm

theorem ratio_step (n : ℕ) (hn : 128 ≤ n+1) :
    ratio (n+1) ≤ (core (n+1) : ℝ) / normalizer (n+1) + loss (n+1) * ratio n := by
  have h₀ : (0:ℝ) < normalizer n := Nat.cast_pos.mpr (norm_pos _)
  have h₁ : (0:ℝ) < normalizer (n+1) := Nat.cast_pos.mpr (norm_pos _)
  have hg : (2:ℝ)^((n+1)/2) * normalizer n ≤ normalizer (n+1) := by
    exact_mod_cast norm_succ n
  have hv := incident_volume (n+1) hn
  have hs : (Nat.card {p : PO (n+1) // p.Sparse ((n+1)/32)} : ℝ) ≤
      ((n+1:ℕ):ℝ) * ((partialOrderCount n:ℝ) *
        (thin (Fin (n+1) × Bool) ((n+1)/32)).card) := by
    exact_mod_cast PO.sparse_bound n ((n+1)/32)
  unfold ratio loss
  rw [split_count (n+1), Nat.cast_add, add_div]
  apply add_le_add le_rfl
  rw [div_mul_div_comm, div_le_div_iff₀ h₁ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  calc
    _ = (((n+1:ℕ):ℝ) * partialOrderCount n) *
        (((thin (Fin (n+1) × Bool) ((n+1)/32)).card : ℝ) * 2^((n+1)/8) * normalizer n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hv h₀.le).trans hg) (by positivity)

theorem tendsto_loss : Tendsto loss atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => n/8) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨8*b, fun n hn => ?_⟩
    omega
  have h : Tendsto (fun n : ℕ => (n:ℝ)^1 / 2^n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
  have h' : Tendsto (fun n : ℕ => (n:ℝ)^0 / 2^n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num)
  have hh : Tendsto (fun n : ℕ => (8*((n/8:ℕ):ℝ)+8)/2^(n/8)) atTop (nhds 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, add_mul, mul_assoc] using
      (((h.const_mul 8).add (h'.const_mul 8)).comp ht)
  refine squeeze_zero loss_nonneg (fun n => ?_) hh
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show n ≤ 8*(n/8)+8 by omega)

def Im (n : ℕ) := {r : OMA.S_mo_491212.Rel n //
  ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = r}

theorem layers_partial {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hs : S ⊆ optionalPairs L) :
    OMA.S_mo_491212.IsPartialOrder (relationFromLayers L S) := by
  have rise : ∀ x y, relationFromLayers L S x y = true →
      x = y ∨ (L x).val < (L y).val := by
    intro x y h
    simp only [relationFromLayers, decide_eq_true_eq] at h
    rcases h with e | ⟨h₀, h₂⟩ | h
    · exact .inl e
    · exact .inr (by omega)
    · have he : (L x).val + 1 = (L y).val := (Finset.mem_filter.mp (hs h)).2
      exact .inr (by omega)
  refine ⟨⟨fun x => by simp [relationFromLayers], ?_⟩, ?_⟩
  · intro x y z h k
    rcases rise x y h with rfl | hx
    · exact k
    rcases rise y z k with rfl | hy
    · exact h
    simp only [relationFromLayers, decide_eq_true_eq]
    exact Or.inr (Or.inl (by have := (L z).isLt; omega))
  · intro x y h k
    rcases rise x y h with e | a
    · exact e
    rcases rise y x k with e | b
    · exact e.symm
    · exact False.elim (lt_asymm a b)

theorem image_le (n : ℕ) : Nat.card (Im n) ≤ partialOrderCount n := by
  have ok : ∀ r : Im n, OMA.S_mo_491212.IsPartialOrder r.val := by
    rintro ⟨_, L, S, hs, rfl⟩
    exact layers_partial hs
  exact Nat.card_le_card_of_injective (fun r : Im n => (⟨r.val, ok r⟩ : PO n))
    (fun _ _ e => Subtype.ext (congrArg (fun q : PO n => q.val) e))

/-- The sole remaining upper estimate concerns orders of minimum cover
degree strictly above n/32. Any explicit vanishing error is sufficient. -/
def CoreUpper : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
    ∀ᶠ n in atTop, (core n : ℝ) / normalizer n ≤ 1 + e n

theorem h2_of_core_upper
    (h1 : Tendsto (fun n => (Nat.card (Im n) : ℝ) / normalizer n) atTop (nhds 1))
    (hcore : CoreUpper) :
    Tendsto (fun n => (partialOrderCount n : ℝ) / normalizer n) atTop (nhds 1) := by
  obtain ⟨e, he, hu⟩ := hcore
  have hstep : ∀ᶠ n in atTop, ratio (n+1) ≤ 1 + e (n+1) + loss (n+1) * ratio n ∧
      e (n+1) ≤ 1 ∧ loss (n+1) ≤ 1/2 := by
    have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
    filter_upwards [eventually_ge_atTop 128, hs.eventually hu,
      hs.eventually (he.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))),
      hs.eventually (tendsto_loss.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2)))]
      with n hn h h' h''
    exact ⟨(ratio_step n (by omega)).trans (add_le_add h le_rfl), h', h''⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  let C := max 4 (ratio N)
  have hC : 4 ≤ C := le_max_left _ _
  have hb : ∀ n, N ≤ n → ratio n ≤ C := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_right _ _
    | succ n hn ih =>
      obtain ⟨h, h', h''⟩ := hN n hn
      have hm := mul_le_mul h'' ih (show 0 ≤ ratio n by unfold ratio; positivity)
        (by norm_num : (0:ℝ) ≤ 1/2)
      linarith
  have htop : Tendsto (fun n => 1 + e n + loss n * C) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add he).add (tendsto_loss.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 htop ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (image_le n)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (N+1)] with n hn
    cases n with
    | zero => omega
    | succ n =>
      have h : N ≤ n := by omega
      exact (hN n h).1.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hb n h) (loss_nonneg _)))

namespace PO
variable {n : ℕ} (p : PO n)

def CrossOnly (B : Finset (Fin n)) : Prop :=
  ∀ x y, p.adj x y → (x ∈ B ↔ y ∉ B)

def Axis (B J : Finset (Fin n)) : Prop :=
  p.CrossOnly B ∧ ∃ s, p.Encodes Bᶜ B s J

def cell (a b : Fin n) : Bool := decide (p.adj a b)

@[simp] theorem cell_iff {a b : Fin n} : p.cell a b = true ↔ p.adj a b :=
  decide_eq_true_iff

theorem same_cross {q : PO n} {B J : Finset (Fin n)} {s t : Fin n → Bool}
    (hp : p.Encodes Bᶜ B s J) (hq : q.Encodes Bᶜ B t J)
    (hs : ∀ a ∈ Bᶜ, s a = t a)
    (he : ∀ a ∈ Bᶜ, ∀ b ∈ B, p.cell a b = q.cell a b)
    {a b : Fin n} (ha : a ∈ Bᶜ) (hb : b ∈ B) :
    (p.arc a b ↔ q.arc a b) ∧ (p.arc b a ↔ q.arc b a) := by
  have ha' : p.adj a b ↔ q.adj a b := by rw [← p.cell_iff, ← q.cell_iff, he a ha b hb]
  by_cases h : p.adj a b
  · have k := ha'.mp h
    have hd := (hp a ha b hb h).symm.trans (hq a ha b hb k)
    rw [hs a ha] at hd
    have hbit : p.bit a b = q.bit a b := by
      cases ep : p.bit a b <;> cases eq : q.bit a b <;> cases et : t a <;>
        simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
          not_false_eq_true, iff_false, iff_true]
    rcases h with h | h <;> rcases k with k | k
    · have h' : ¬ p.arc b a := fun v => p.asym h.1 v.1.1
      have k' : ¬ q.arc b a := fun v => q.asym k.1 v.1.1
      simp [h, k, h', k']
    · rw [p.bit_yes h, q.bit_no k] at hbit
      contradiction
    · rw [p.bit_no h, q.bit_yes k] at hbit
      contradiction
    · have h' : ¬ p.arc a b := fun v => p.asym h.1 v.1.1
      have k' : ¬ q.arc a b := fun v => q.asym k.1 v.1.1
      simp [h, k, h', k']
  · have k := mt ha'.mpr h
    unfold adj at h k
    simp only [not_or] at h k
    simp [h.1, h.2, k.1, k.2]

theorem cross_ext {q : PO n} {B J : Finset (Fin n)} {s t : Fin n → Bool}
    (cp : p.CrossOnly B) (cq : q.CrossOnly B)
    (hp : p.Encodes Bᶜ B s J) (hq : q.Encodes Bᶜ B t J)
    (hs : ∀ a ∈ Bᶜ, s a = t a)
    (he : ∀ a ∈ Bᶜ, ∀ b ∈ B, p.cell a b = q.cell a b) : p = q := by
  apply p.ext_arcs
  intro x y
  have same := fun {a b : Fin n} (ha : a ∈ Bᶜ) (hb : b ∈ B) =>
    p.same_cross hp hq hs he ha hb
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · exact iff_of_false (fun h => (cp x y (.inl h)).mp hx hy)
      (fun h => (cq x y (.inl h)).mp hx hy)
  · exact (same (Finset.mem_compl.mpr hy) hx).2
  · exact (same (Finset.mem_compl.mpr hx) hy).1
  · exact iff_of_false (fun h => hx ((cp x y (.inl h)).mpr hy))
      (fun h => hx ((cq x y (.inl h)).mpr hy))

abbrev Row (B : Finset (Fin n)) := Bool × (↥B → Bool)

def rows (B : Finset (Fin n)) (s : Fin n → Bool) (a : ↥(Bᶜ : Finset (Fin n))) : Row B :=
  (s a.val, fun b => p.cell a.val b.val)

theorem rows_ext {q : PO n} {B J : Finset (Fin n)} {s t : Fin n → Bool}
    (cp : p.CrossOnly B) (cq : q.CrossOnly B)
    (hp : p.Encodes Bᶜ B s J) (hq : q.Encodes Bᶜ B t J)
    (he : ∀ a, p.rows B s a = q.rows B t a) : p = q := by
  apply p.cross_ext cp cq hp hq
  · exact fun a ha => congrArg Prod.fst (he ⟨a, ha⟩)
  · exact fun a ha b hb => congrFun (congrArg Prod.snd (he ⟨a, ha⟩)) ⟨b, hb⟩

theorem axis_bound (B J : Finset (Fin n)) :
    Nat.card {p : PO n // p.Axis B J} ≤ wt n B.card := by
  let U := ↥(Bᶜ : Finset (Fin n)) → Row B
  have h : Nat.card U = wt n B.card := by
    unfold U Row wt
    rw [Nat.card_fun, Nat.card_prod, Nat.card_fun,
        Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, Finset.card_compl,
        Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_pow, pow_mul]
  rw [← h]
  refine count_by_codes (fun p (c : U) => p.CrossOnly B ∧ ∃ s,
    p.Encodes Bᶜ B s J ∧ p.rows B s = c) ?_ ?_
  · rintro p ⟨cp, s, hs⟩
    exact ⟨_, cp, s, hs, rfl⟩
  · rintro p q c ⟨cp, s, hs, hp⟩ ⟨cq, t, ht, hq⟩
    exact p.rows_ext cp cq hs ht (congrFun (hp.trans hq.symm))

/-- Fixed column set, no internal edges, all cross edges determined by row signs. -/
theorem principal_bound (n : ℕ) :
    Nat.card {p : PO n // ∃ B, p.Axis B ∅} ≤ normalizer n := by
  refine (count_cover (fun (B : Finset (Fin n)) (p : PO n) => p.Axis B ∅) (fun _ h => h)).trans ?_
  refine (Finset.sum_le_sum (fun B _ => axis_bound B ∅)).trans ?_
  have h := sum_wt (Finset.univ : Finset (Fin n))
  simpa using h.le

/-- One of eight triples is excluded. The Bool for the common sign is fixed. -/
abbrev Triple (u : Bool) := {t : Bool × Bool × Bool //
  t.2.1 = true → t.2.2 = true → t.1 = u}

theorem triple_card (u : Bool) : Nat.card (Triple u) = 7 := by
  unfold Triple
  rw [Nat.card_eq_fintype_card]
  cases u <;> decide

def Flagged (B J : Finset (Fin n)) (b z : Fin n) (u : Bool) : Prop :=
  p.CrossOnly B ∧ ∃ s, p.Encodes Bᶜ B s J ∧
    ∀ a ∈ Bᶜ, p.adj a b → p.adj a z → s a = u

abbrev Packed (B : Finset (Fin n)) (b z : Fin n) (u : Bool) :=
  Triple u × (↥((B.erase b).erase z) → Bool)

def Prints (B : Finset (Fin n)) (b z : Fin n) (u : Bool)
    (s : Fin n → Bool) (c : ↥(Bᶜ : Finset (Fin n)) → Packed B b z u) : Prop :=
  ∀ a, (c a).1.val = (s a.val, p.cell a.val b, p.cell a.val z) ∧
    ∀ y, (c a).2 y = p.cell a.val y.val

theorem flagged_bound {B J : Finset (Fin n)} {b z : Fin n} (hb : b ∈ B)
    (hz : z ∈ B) (h : b ≠ z) (u : Bool) :
    Nat.card {p : PO n // p.Flagged B J b z u} ≤
      (7 * 2^(B.card-2))^(n-B.card) := by
  let U := ↥(Bᶜ : Finset (Fin n)) → Packed B b z u
  have hc : Nat.card U = (7 * 2^(B.card-2))^(n-B.card) := by
    have hm : z ∈ B.erase b := Finset.mem_erase.mpr ⟨h.symm, hz⟩
    unfold U Packed
    rw [Nat.card_fun, Nat.card_prod, triple_card, Nat.card_fun,
      Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, Finset.card_compl,
      Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool,
      Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hb]
    rfl
  rw [← hc]
  refine count_by_codes (fun p (c : U) => p.CrossOnly B ∧ ∃ s,
    p.Encodes Bᶜ B s J ∧ p.Prints B b z u s c) ?_ ?_
  · rintro p ⟨cp, s, hs, forced⟩
    let c : U := fun a => (⟨(s a.val, p.cell a.val b, p.cell a.val z),
      fun e f => forced a.val a.property (p.cell_iff.mp e) (p.cell_iff.mp f)⟩,
      fun y => p.cell a.val y.val)
    exact ⟨c, cp, s, hs, fun a => ⟨rfl, fun _ => rfl⟩⟩
  · rintro p q c ⟨cp, s, hs, hp⟩ ⟨cq, t, ht, hq⟩
    have eqs := fun a => Prod.mk.inj ((hp a).1.symm.trans (hq a).1)
    apply p.cross_ext cp cq hs ht
    · exact fun x hx => (eqs ⟨x, hx⟩).1
    · intro x hx y hy
      let a : ↥(Bᶜ : Finset (Fin n)) := ⟨x, hx⟩
      by_cases hyb : y = b
      · subst y
        exact (Prod.mk.inj (eqs a).2).1
      by_cases hyz : y = z
      · subst y
        exact (Prod.mk.inj (eqs a).2).2
      let w : ↥((B.erase b).erase z) :=
        ⟨y, Finset.mem_erase.mpr ⟨hyz, Finset.mem_erase.mpr ⟨hyb, hy⟩⟩⟩
      exact ((hp a).2 w).symm.trans ((hq a).2 w)

theorem flagged_union {B J : Finset (Fin n)}
    (sub : J ⊆ B) (nonempty : J.Nonempty) (proper : (B \ J).Nonempty) :
    Nat.card {p : PO n // p.Axis B J} ≤ 2 * (7 * 2^(B.card-2))^(n-B.card) := by
  obtain ⟨b, hb⟩ := nonempty
  obtain ⟨z, hz⟩ := proper
  obtain ⟨hz, hzj⟩ := Finset.mem_sdiff.mp hz
  have hne : b ≠ z := fun h => hzj (h ▸ hb)
  refine (count_cover (fun u p => p.Flagged B J b z u) ?_).trans ?_
  · rintro p ⟨cp, s, hs⟩
    obtain ⟨u, hu⟩ := p.forced_sign hs (sub hb) hz hb hzj
    exact ⟨u, cp, s, hs, hu⟩
  · refine (Finset.sum_le_sum (fun u _ =>
      flagged_bound (J := J) (sub hb) hz hne u)).trans ?_
    simp

end PO

/-- An elementary bound on the number of sets of reversed columns. -/
theorem flips_volume (n : ℕ) (hn : 128 ≤ n) :
    (thin (Fin n) (n/8192)).card ≤ 2^(n/32) := by
  have h := thin_le (Fin n) (n/8192) (1/128) (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at h
  have h₁ : ((thin (Fin n) (n/8192)).card : ℝ) ≤
      (1+1/128:ℝ)^n * 2^(7*(n/8192)) := by
    rw [pow_mul (2:ℝ) 7, show (2:ℝ)^7 = 128 by norm_num, ← div_le_iff₀ (by positivity)]
    simpa only [one_div, inv_pow, div_eq_mul_inv, one_mul] using h
  have h₂ : (1+1/128:ℝ)^n ≤ (2:ℝ)^(n/64+1) := by
    calc
      _ ≤ (1+1/128:ℝ)^(64*(n/64+1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hv : ((thin (Fin n) (n/8192)).card : ℝ) ≤ (2:ℝ)^(n/32) := by
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast hv

theorem seven_gain (m : ℕ) : 2^(m/6) * 7^m ≤ 8^m := by
  have h : m = 6*(m/6) + m%6 := by omega
  calc
    _ = (2*7^6)^(m/6) * 7^(m%6) := by
      rw [mul_pow, mul_assoc, ← pow_mul, ← pow_add, ← h]
    _ ≤ (8^6)^(m/6) * 8^(m%6) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 8^m := by rw [← pow_mul, ← pow_add, ← h]

theorem flagged_gain {n b : ℕ} (hn : 1024 ≤ n) (hb : 2 ≤ b) (hm : n ≤ 4*(n-b)) :
    (thin (Fin n) (n/8192)).card * (2 * (7 * 2^(b-2))^(n-b)) * 2^(n/128)
      ≤ wt n b := by
  have h : (thin (Fin n) (n/8192)).card * 2 * 2^(n/128) ≤ 2^((n-b)/6) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (flips_volume n (by omega)))).trans ?_
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = ((thin (Fin n) (n/8192)).card * 2 * 2^(n/128)) * (7 * 2^(b-2))^(n-b) := by ring
    _ ≤ 2^((n-b)/6) * (7 * 2^(b-2))^(n-b) := Nat.mul_le_mul_right _ h
    _ ≤ 8^(n-b) * (2^(b-2))^(n-b) := by
      rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (seven_gain _)
    _ = wt n b := by
      rw [← mul_pow, show 8 * 2^(b-2) = 2*2^b by
        rw [show (8:ℕ) = 2^3 by decide, ← pow_add, mul_comm 2 (2^b), ← pow_succ, show 3+(b-2) = b+1 by omega],
        mul_pow, ← pow_mul]
      rfl

theorem count_mono {α : Type*} [Finite α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun a : {x // P x} => (⟨a.val, h a a.property⟩ : {x // Q x}))
    (by intro a b e; exact Subtype.ext (congrArg (fun x : {x // Q x} => x.val) e))

theorem count_or {α : Type*} [Finite α] {P Q R : α → Prop}
    (h : ∀ x, P x → Q x ∨ R x) :
    Nat.card {x // P x} ≤ Nat.card {x // Q x} + Nat.card {x // R x} := by
  let := Fintype.ofFinite α
  rw [← Nat.card_sum]
  refine count_by_codes (fun a (c : {x // Q x} ⊕ {x // R x}) =>
    a = Sum.elim Subtype.val Subtype.val c) ?_ ?_
  · intro a ha
    rcases h a ha with hq | hr
    · exact ⟨.inl ⟨a, hq⟩, rfl⟩
    · exact ⟨.inr ⟨a, hr⟩, rfl⟩
  · exact fun _ _ _ e f => e.trans f.symm

namespace PO
variable {n : ℕ} (p : PO n)

def Tilt (B : Finset (Fin n)) : Prop :=
  2 ≤ B.card ∧ n ≤ 4*(n-B.card) ∧ ∃ J : ↥(thin (Fin n) (n/8192)),
    J.val ⊆ B ∧ J.val.Nonempty ∧ (B \ J.val).Nonempty ∧ p.Axis B J.val

theorem tilt_fixed (B : Finset (Fin n)) (hn : 1024 ≤ n) :
    Nat.card {p : PO n // p.Tilt B} * 2^(n/128) ≤ wt n B.card := by
  by_cases he : ∃ p : PO n, p.Tilt B
  · obtain ⟨p, hb, hm, _⟩ := he
    let Q := fun (J : ↥(thin (Fin n) (n/8192))) (p : PO n) =>
      J.val ⊆ B ∧ J.val.Nonempty ∧ (B \ J.val).Nonempty ∧ p.Axis B J.val
    have hJ : ∀ J, Nat.card {p // Q J p} ≤ 2*(7*2^(B.card-2))^(n-B.card) := by
      intro J
      by_cases ex : ∃ p, Q J p
      · obtain ⟨_, hs, hj, hproper, _⟩ := ex
        exact (count_mono (P := Q J) (Q := fun p => p.Axis B J.val)
          (fun _ h => h.2.2.2)).trans (flagged_union hs hj hproper)
      · let _ : IsEmpty {p // Q J p} := ⟨fun r => ex ⟨r.val, r.property⟩⟩
        simp
    refine (Nat.mul_le_mul_right _ (count_cover Q (fun _ h => h.2.2))).trans ?_
    refine (Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun J _ => hJ J))).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe]
    exact flagged_gain hn hb hm
  · let _ : IsEmpty {p : PO n // p.Tilt B} := ⟨fun r => he ⟨r.val, r.property⟩⟩
    simp

theorem tilt_bound (n : ℕ) (hn : 1024 ≤ n) :
    Nat.card {p : PO n // ∃ B, p.Tilt B} * 2^(n/128) ≤ normalizer n := by
  refine (Nat.mul_le_mul_right _ (count_cover (fun B (p : PO n) => p.Tilt B)
    (fun _ h => h))).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun B _ => tilt_fixed B hn)).trans ?_
  simpa using (sum_wt (Finset.univ : Finset (Fin n))).le

def Standard : Prop := (∃ B, p.Axis B ∅) ∨ ∃ B, p.Tilt B

theorem standard_of_encode {B W : Finset (Fin n)} {t : ℕ}
    (cp : p.CrossOnly B) (hb : 2 ≤ B.card) (hm : n ≤ 4*(n-B.card))
    (hw : W.card ≤ n/8192) (hw' : W.card < B.card)
    (dense : p.Dense Bᶜ B t)
    (many : ∀ a ∈ Bᶜ, t ≤ (p.nb (B \ W) a).card)
    (deg : ∀ b ∈ B, 2*t ≤ (p.nb Bᶜ b).card)
    (clean : ∀ b ∈ B \ W, ∀ z ∈ B \ W, ¬ p.link Bᶜ b z) : p.Standard := by
  obtain ⟨s, J, hsub, hj, enc⟩ := p.encode dense many deg clean
  by_cases h : J = ∅
  · subst J
    exact Or.inl ⟨B, cp, s, enc⟩
  · have hc := Finset.card_le_card hsub
    have hdiff : (B \ J).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hj]
      omega
    exact Or.inr ⟨B, hb, hm, ⟨J, mem_thin.mpr (hc.trans hw)⟩, hj,
      Finset.nonempty_iff_ne_empty.mpr h, hdiff, cp, s, enc⟩

end PO

def residual (n : ℕ) := Nat.card {p : PO n // ¬ p.Sparse (n/32) ∧ ¬ p.Standard}

theorem split_core (n : ℕ) :
    core n ≤ normalizer n + Nat.card {p : PO n // ∃ B, p.Tilt B} + residual n := by
  have h := count_or (P := fun p : PO n => ¬ p.Sparse (n/32))
    (Q := fun p => p.Standard) (R := fun p => ¬ p.Sparse (n/32) ∧ ¬ p.Standard)
    (fun _ h => or_iff_not_imp_left.mpr fun hn => ⟨h, hn⟩)
  refine h.trans (Nat.add_le_add_right ?_ _)
  exact (count_or (P := fun p : PO n => p.Standard)
    (Q := fun p => ∃ B, p.Axis B ∅) (R := fun p => ∃ B, p.Tilt B)
    (fun _ h => h)).trans (Nat.add_le_add_right (PO.principal_bound _) _)

theorem core_upper_of_residual
    (h : Tendsto (fun n => (residual n : ℝ) / normalizer n) atTop (nhds 0)) :
    CoreUpper := by
  have ht : Tendsto (fun n : ℕ => n/128) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨128*b, fun n hn => ?_⟩
    omega
  have hl : Tendsto (fun n : ℕ => ((2:ℝ)⁻¹)^(n/128)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num)).comp ht
  refine ⟨fun n => ((2:ℝ)⁻¹)^(n/128) + residual n / (normalizer n:ℝ),
    by simpa using hl.add h, ?_⟩
  filter_upwards [eventually_ge_atTop 1024] with n hn
  have hu : (core n:ℝ) ≤ (normalizer n:ℝ) +
      Nat.card {p : PO n // ∃ B, p.Tilt B} + residual n := by
    exact_mod_cast split_core n
  have hp : 0 < (normalizer n:ℝ) := Nat.cast_pos.mpr (norm_pos _)
  have hv : (Nat.card {p : PO n // ∃ B, p.Tilt B}:ℝ) * 2^(n/128) ≤ normalizer n := by
    exact_mod_cast PO.tilt_bound n hn
  refine (div_le_div_of_nonneg_right hu hp.le).trans ?_
  rw [add_div, add_div, div_self hp.ne', add_assoc, inv_pow, ← one_div]
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  rw [div_le_div_iff₀ hp (by positivity), one_mul]
  exact hv

theorem h2_of_residual
    (h1 : Tendsto (fun n => (Nat.card (Im n) : ℝ) / normalizer n) atTop (nhds 1))
    (h : Tendsto (fun n => (residual n : ℝ) / normalizer n) atTop (nhds 0)) :
    Tendsto (fun n => (partialOrderCount n : ℝ) / normalizer n) atTop (nhds 1) :=
  h2_of_core_upper h1 (core_upper_of_residual h)

/-- A word in which at least one bit is zero. -/
abbrev Hole (K : Type*) := {w : K → Bool // w ≠ fun _ => true}

theorem hole_card (K : Type*) [Fintype K] : Nat.card (Hole K) = 2^Nat.card K - 1 := by
  unfold Hole
  simp only [Ne, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_eq]

def misses {X I K : Type*} (f : I × K → X) (w : X → Bool) : Prop :=
  ∀ i, ¬ ∀ k, w (f (i,k)) = true

/-- Count cell sets with at least one absent bit in every disjoint block. -/
theorem blocks {X I K : Type*} [Fintype X] [Fintype I] [Fintype K]
    {f : I × K → X} (hf : Function.Injective f) :
    Nat.card {w : X → Bool // misses f w} ≤
      (2^Nat.card K - 1)^Nat.card I * 2^(Nat.card X - Nat.card I * Nat.card K) := by
  let U := {x : X // x ∉ Set.range f}
  let T := (I → Hole K) × (U → Bool)
  have hu : Nat.card U = Nat.card X - Nat.card I * Nat.card K := by
    rw [← Nat.card_prod, ← Nat.card_range_of_injective hf]
    unfold U
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hc : Nat.card T =
      (2^Nat.card K - 1)^Nat.card I * 2^(Nat.card X - Nat.card I * Nat.card K) := by
    unfold T
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, hole_card, hu]
    simp [Nat.card_eq_fintype_card]
  rw [← hc]
  refine count_by_codes (fun w (c : T) =>
    (∀ i k, (c.1 i).val k = w (f (i,k))) ∧ (∀ x : U, c.2 x = w x.val)) ?_ ?_
  · intro w hw
    exact ⟨⟨fun i => ⟨fun k => w (f (i,k)), fun h => hw i (fun k => congrFun h k)⟩,
      fun x => w x.val⟩, fun _ _ => rfl, fun _ => rfl⟩
  · intro v w c hv hw
    funext x
    by_cases h : x ∈ Set.range f
    · obtain ⟨⟨i, k⟩, rfl⟩ := h
      exact (hv.1 i k).symm.trans (hw.1 i k)
    · exact (hv.2 ⟨x, h⟩).symm.trans (hw.2 ⟨x, h⟩)

def AvoidPairs {A B : Type*} {m : ℕ} (M : Fin m × Bool → A) (w : A × B → Bool) : Prop :=
  ∀ i b, w (M (i,false), b) = true → w (M (i,true), b) ≠ true

theorem pair_blocks {A B : Type*} [Fintype A] [Fintype B] {m : ℕ}
    {M : Fin m × Bool → A} (hm : Function.Injective M) :
    Nat.card {w : A × B → Bool // AvoidPairs M w} ≤
      3^(m * Nat.card B) * 2^(Nat.card A * Nat.card B - m * Nat.card B * 2) := by
  let f : (Fin m × B) × Bool → A × B := fun t => (M (t.1.1, t.2), t.1.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨i, b⟩, s⟩ ⟨⟨j, c⟩, t⟩ e
    have h : (i,s) = (j,t) := hm (congrArg Prod.fst e)
    have k : b = c := congrArg Prod.snd e
    cases k
    cases h
    rfl
  refine (count_mono (Q := misses f) ?_).trans ?_
  · intro w hw i hall
    exact hw i.1 i.2 (hall false) (hall true)
  · simpa only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by
      simp [Nat.card_eq_fintype_card], show (2:ℕ)^2 - 1 = 3 by decide] using blocks hf

def AvoidQuads {A B : Type*} {m l : ℕ} (M : Fin m × Bool → A) (L : Fin l × Bool → B)
    (w : A × B → Bool) : Prop :=
  ∀ i j, ¬ ∀ s t, w (M (i,s), L (j,t)) = true

theorem quad_blocks {A B : Type*} [Fintype A] [Fintype B] {m l : ℕ}
    {M : Fin m × Bool → A} {L : Fin l × Bool → B}
    (hm : Function.Injective M) (hl : Function.Injective L) :
    Nat.card {w : A × B → Bool // AvoidQuads M L w} ≤
      15^(m*l) * 2^(Nat.card A * Nat.card B - m*l*4) := by
  let f : (Fin m × Fin l) × (Bool × Bool) → A × B :=
    fun u => (M (u.1.1, u.2.1), L (u.1.2, u.2.2))
  have hf : Function.Injective f := by
    rintro ⟨⟨i,j⟩,s,t⟩ ⟨⟨i',j'⟩,s',t'⟩ e
    have h : (i,s) = (i',s') := hm (congrArg Prod.fst e)
    have k : (j,t) = (j',t') := hl (congrArg Prod.snd e)
    cases h
    cases k
    rfl
  refine (count_mono (Q := misses f) ?_).trans ?_
  · intro w hw i hall
    exact hw i.1 i.2 (fun s t => hall (s,t))
  · simpa only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by
      simp [Nat.card_eq_fintype_card], show (2:ℕ)*2 = 4 by decide,
      show (2:ℕ)^4-1 = 15 by decide] using blocks hf

namespace PO
variable {n : ℕ} (p : PO n)

def cells (A B : Finset (Fin n)) (u : ↥A × ↥B) : Bool := p.cell u.1.val u.2.val

def Pairs {m : ℕ} {A : Finset (Fin n)} (M : Fin m × Bool → ↥A) : Prop :=
  Function.Injective M ∧ ∀ i, p.adj (M (i,false)).val (M (i,true)).val

def Links {m : ℕ} {A : Finset (Fin n)} (B : Finset (Fin n))
    (M : Fin m × Bool → ↥A) : Prop :=
  Function.Injective M ∧ ∀ i, p.link B (M (i,false)).val (M (i,true)).val

theorem cells_pairs {m : ℕ} {A : Finset (Fin n)} (B : Finset (Fin n))
    {M : Fin m × Bool → ↥A} (hm : p.Pairs M) :
    AvoidPairs M (p.cells A B) := by
  intro i b h k
  exact p.no_triangle (hm.2 i) (p.cell_iff.mp k) (p.flip (p.cell_iff.mp h))

theorem cells_links {m l : ℕ} {A B : Finset (Fin n)}
    {M : Fin m × Bool → ↥A} {L : Fin l × Bool → ↥B}
    (hm : p.Links B M) (hl : p.Links A L) : AvoidQuads M L (p.cells A B) := by
  intro i j h
  exact p.missing_cell (hm.2 i) (hl.2 j) (p.cell_iff.mp (h false false))
    (p.cell_iff.mp (h true false)) (p.cell_iff.mp (h false true))

end PO

/-- Stop at the requested size or at a matching whose endpoints cover the relation. -/
theorem greedy {α : Type*} (r : α → α → Prop) (irr : ∀ a, ¬ r a a) (k : ℕ) :
    ∃ m ≤ k, ∃ M : Fin m × Bool → α, Function.Injective M ∧
      (∀ i, r (M (i,false)) (M (i,true))) ∧
      (m = k ∨ ∀ a b, r a b → a ∈ Set.range M ∨ b ∈ Set.range M) := by
  induction k with
  | zero =>
    exact ⟨0, le_rfl, fun t => Fin.elim0 t.1,
      fun t => Fin.elim0 t.1, fun i => Fin.elim0 i, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨m, hm, M, inj, pairs, alt⟩ := ih
    by_cases h : ∀ a b, r a b → a ∈ Set.range M ∨ b ∈ Set.range M
    · exact ⟨m, by omega, M, inj, pairs, Or.inr h⟩
    have he := alt.resolve_right h
    push Not at h
    obtain ⟨a,b,hab,ha,hb⟩ := h
    have hne : a ≠ b := by rintro rfl; exact irr _ hab
    let v := fun s : Bool => if s then b else a
    have vInj : Function.Injective v := by
      intro s t
      cases s <;> cases t <;> simp [v, hne, hne.symm]
    have fresh : ∀ s u, v s ≠ M u := by
      intro s u e
      cases s
      · exact ha ⟨u, e.symm⟩
      · exact hb ⟨u, e.symm⟩
    let N : Fin (m+1) × Bool → α :=
      fun t => Fin.cases (v t.2) (fun i => M (i,t.2)) t.1
    have z (s : Bool) : N (0,s) = v s := rfl
    have su (i : Fin m) (s : Bool) : N (i.succ,s) = M (i,s) := by simp [N]
    refine ⟨m+1, by omega, N, ?_, ?_, .inl (by omega)⟩
    · rintro ⟨i,s⟩ ⟨j,t⟩ e
      cases i using Fin.cases <;> cases j using Fin.cases
      · rw [z,z] at e
        rw [vInj e]
      · rw [z,su] at e
        exact False.elim (fresh _ _ e)
      · rw [su,z] at e
        exact False.elim (fresh _ _ e.symm)
      · rw [su,su] at e
        cases inj e
        rfl
    · intro i
      cases i using Fin.cases with
      | zero => exact hab
      | succ i => rw [su,su]; exact pairs i

namespace PO
variable {n : ℕ} (p : PO n)

theorem link_irrefl (A : Finset (Fin n)) (x : Fin n) : ¬ p.link A x x := by
  rintro ⟨y, _, h, k⟩
  exact p.asym h.1 k.1.1

theorem links_or_cover (A B : Finset (Fin n)) (k : ℕ) :
    (∃ M : Fin k × Bool → ↥B, p.Links A M) ∨
      ∃ W : Finset (Fin n), W.card ≤ 2*(k-1) ∧
        ∀ b ∈ B \ W, ∀ z ∈ B \ W, ¬ p.link A b z := by
  obtain ⟨m, hm, M, hM, h, alt⟩ :=
    greedy (fun a b : ↥B => p.link A a.val b.val) (fun x => p.link_irrefl A x.val) k
  by_cases e : m = k
  · subst m
    exact .inl ⟨M, hM, h⟩
  · let W := Finset.univ.image fun i => (M i).val
    refine .inr ⟨W, ?_, ?_⟩
    · have hle : W.card ≤ Fintype.card (Fin m × Bool) :=
        Finset.card_image_le.trans_eq Finset.card_univ
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
      omega
    · intro b hb z hz hlink
      obtain ⟨hb, hb'⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hz, hz'⟩ := Finset.mem_sdiff.mp hz
      rcases alt.resolve_left e ⟨b,hb⟩ ⟨z,hz⟩ hlink with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact hb' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩)
      · exact hz' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩)

def scale (n : ℕ) := (n+16383)/16384

/-- Hypotheses on one named side of a balanced cut. -/
structure Regular (B : Finset (Fin n)) : Prop where
  large : n ≤ 4*B.card
  other : n ≤ 4*(n-B.card)
  dense : p.Dense Bᶜ B (scale n)
  left : ∀ a ∈ Bᶜ, n < 64*(p.nb B a).card
  right : ∀ b ∈ B, n < 64*(p.nb Bᶜ b).card

theorem Regular.flip_side {p : PO n} {B : Finset (Fin n)} (h : p.Regular B) :
    p.Regular Bᶜ := by
  have hc : (Bᶜ : Finset (Fin n)).card = n-B.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hb : B.card ≤ n := by simpa using Finset.card_le_univ B
  refine ⟨by rw [hc]; exact h.other, by rw [hc, Nat.sub_sub_self hb]; exact h.large,
      ?_, ?_, ?_⟩
  · rw [compl_compl]
    intro X hx Y hy hX hY
    obtain ⟨y, hy, x, hx, e⟩ := h.dense Y hy X hx hY hX
    exact ⟨x, hx, y, hy, p.flip e⟩
  · rw [compl_compl]
    exact h.right
  · rw [compl_compl]
    exact h.left

theorem regular_encode {B : Finset (Fin n)} (hn : 1024 ≤ n) (reg : p.Regular B)
    (h : ¬ ∃ M : Fin (scale n) × Bool → ↥B, p.Links Bᶜ M) :
    ∃ s J, J ⊆ B ∧ J.card ≤ n/8192 ∧ p.Encodes Bᶜ B s J := by
  obtain ⟨W, hw, clean⟩ := (p.links_or_cover Bᶜ B (scale n)).resolve_left h
  have many : ∀ a ∈ Bᶜ, scale n ≤ (p.nb (B \ W) a).card := by
    intro a ha
    have he : p.nb (B \ W) a = p.nb B a \ W := by
      ext x
      simp only [mem_nb, Finset.mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [he]
    apply le_trans _ (Finset.le_card_sdiff _ _)
    have := reg.left a ha
    unfold scale at *
    omega
  have deg : ∀ b ∈ B, 2*scale n ≤ (p.nb Bᶜ b).card := by
    intro b hb
    have := reg.right b hb
    unfold scale
    omega
  obtain ⟨s, J, hsub, hj, enc⟩ := p.encode reg.dense many deg clean
  refine ⟨s, J, hj, ?_, enc⟩
  have := Finset.card_le_card hsub
  unfold scale at hw
  omega

theorem regular_internal_bound {B : Finset (Fin n)} (reg : p.Regular B)
    {x : Fin n} (hx : x ∈ B) : (p.nb B x).card < scale n := by
  by_contra! h
  have hx' : scale n ≤ (p.nb Bᶜ x).card := by
    have := reg.right x hx
    unfold scale
    omega
  obtain ⟨a, ha, b, hb, e⟩ := reg.dense (p.nb Bᶜ x)
    (fun _ h => (p.mem_nb.mp h).1) (p.nb B x)
    (fun _ h => (p.mem_nb.mp h).1) hx' h
  exact p.no_triangle (p.mem_nb.mp ha).2 e (p.flip (p.mem_nb.mp hb).2)

theorem regular_standard {B : Finset (Fin n)} (hn : 1024 ≤ n) (reg : p.Regular B)
    (h : ¬ ∃ M : Fin (scale n) × Bool → ↥B, p.Links Bᶜ M)
    (cp : p.CrossOnly B) : p.Standard := by
  obtain ⟨s, J, hj, hc, enc⟩ := p.regular_encode hn reg h
  have hl := reg.large
  by_cases hz : J = ∅
  · subst J
    exact .inl ⟨B, cp, s, enc⟩
  · have hdiff : (B \ J).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hj]
      omega
    exact .inr ⟨B, by omega, reg.other, ⟨J, mem_thin.mpr hc⟩, hj,
      Finset.nonempty_iff_ne_empty.mpr hz, hdiff, cp, s, enc⟩

end PO

namespace PO
variable {n : ℕ} (p : PO n)

def MaxPairs {m : ℕ} {A : Finset (Fin n)} (M : Fin m × Bool → ↥A) : Prop :=
  p.Pairs M ∧ ∀ a b : ↥A, p.adj a.val b.val → a ∈ Set.range M ∨ b ∈ Set.range M

theorem maximal_pairs (A : Finset (Fin n)) :
    ∃ m ≤ n, ∃ M : Fin m × Bool → ↥A, p.MaxPairs M := by
  obtain ⟨m, _, M, hm, h, alt⟩ :=
    greedy (fun a b : ↥A => p.adj a.val b.val)
      (by intro a he; rcases he with h | h <;> exact h.1.2 rfl) (n+1)
  have hle := Fintype.card_le_of_injective M hm
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hle
  have ha : A.card ≤ n := by simpa using Finset.card_le_univ A
  exact ⟨m, by omega, M, ⟨hm, h⟩, alt.resolve_left (by omega)⟩

def star (A : Finset (Fin n)) (x : Fin n) : Finset (Fin n × Bool) :=
  (p.incident x).filter fun y => y.1 ∈ A

theorem star_size (A : Finset (Fin n)) (x : Fin n) :
    (p.star A x).card ≤ (p.nb A x).card := by
  let f := fun z => (z, p.bit x z)
  refine (Finset.card_le_card (t := (p.nb A x).image f) ?_).trans Finset.card_image_le
  intro e he
  obtain ⟨he, hA⟩ := Finset.mem_filter.mp he
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_image.mpr ⟨z, p.mem_nb.mpr ⟨hA, (p.mem_nb.mp hz).2⟩, rfl⟩

theorem regular_star {B : Finset (Fin n)} (h : p.Regular B) (b : ↥B) :
    p.star B b.val ∈ thin (Fin n × Bool) (n/16384) := by
  have hu := (p.star_size B b.val).trans_lt (p.regular_internal_bound h b.property)
  unfold scale at hu
  exact mem_thin.mpr (by omega)

theorem internal_step {q : PO n} {A : Finset (Fin n)} {m : ℕ} {M : Fin m × Bool → ↥A}
    (maximal : p.MaxPairs M)
    (same : ∀ i, p.star A (M i).val = q.star A (M i).val)
    {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) (e : p.arc x y) : q.arc x y := by
  rcases maximal.2 ⟨x,hx⟩ ⟨y,hy⟩ (.inl e) with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h : p.star A x = q.star A x := by simpa [hi] using same i
    have hmem : (y,true) ∈ p.star A x := Finset.mem_filter.mpr ⟨(p.out_iff x y).mpr e, hy⟩
    rw [h] at hmem
    exact (q.out_iff x y).mp (Finset.mem_filter.mp hmem).1
  · have h : p.star A y = q.star A y := by simpa [hi] using same i
    have hmem : (x,false) ∈ p.star A y := Finset.mem_filter.mpr ⟨(p.in_iff y x).mpr e, hx⟩
    rw [h] at hmem
    exact (q.in_iff y x).mp (Finset.mem_filter.mp hmem).1

theorem all_ext {q : PO n} {B J : Finset (Fin n)} {s t : Fin n → Bool}
    {m l : ℕ} {M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))} {L : Fin l × Bool → ↥B}
    (mp : p.MaxPairs M) (mq : q.MaxPairs M) (lp : p.MaxPairs L) (lq : q.MaxPairs L)
    (hp : p.Encodes Bᶜ B s J) (hq : q.Encodes Bᶜ B t J)
    (hs : ∀ a ∈ Bᶜ, s a = t a)
    (he : p.cells Bᶜ B = q.cells Bᶜ B)
    (ha : ∀ i, p.star Bᶜ (M i).val = q.star Bᶜ (M i).val)
    (hb : ∀ i, p.star B (L i).val = q.star B (L i).val) : p = q := by
  have he' : ∀ a ∈ Bᶜ, ∀ b ∈ B, p.cell a b = q.cell a b :=
    fun a h b k => congrFun he (⟨a,h⟩,⟨b,k⟩)
  apply p.ext_arcs
  intro x y
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · exact ⟨p.internal_step lp hb hx hy, q.internal_step lq (fun i => (hb i).symm) hx hy⟩
  · exact (p.same_cross hp hq hs he' (Finset.mem_compl.mpr hy) hx).2
  · exact (p.same_cross hp hq hs he' (Finset.mem_compl.mpr hx) hy).1
  · have cx := Finset.mem_compl.mpr hx
    have cy := Finset.mem_compl.mpr hy
    exact ⟨p.internal_step mp ha cx cy, q.internal_step mq (fun i => (ha i).symm) cx cy⟩

def WithPairs (B : Finset (Fin n)) {m l : ℕ}
    (M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))) (L : Fin l × Bool → ↥B) : Prop :=
  p.Regular B ∧ (¬ ∃ F : Fin (scale n) × Bool → ↥B, p.Links Bᶜ F) ∧
  p.MaxPairs M ∧ p.MaxPairs L

abbrev Stars (n m : ℕ) := Fin m × Bool → ↥(thin (Fin n × Bool) (n/16384))

abbrev InternalCode (B : Finset (Fin n)) (m l : ℕ) :=
  (↥(Bᶜ : Finset (Fin n)) → Bool) × ↥(thin (Fin n) (n/8192)) × Stars n m × Stars n l

theorem internal_card (B : Finset (Fin n)) (m l : ℕ) :
    Nat.card (InternalCode B m l) = 2^(n-B.card) * (thin (Fin n) (n/8192)).card *
      (thin (Fin n × Bool) (n/16384)).card^(2*(m+l)) := by
  unfold InternalCode Stars
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_finsetCard, Nat.card_fin,
    Finset.card_compl, Fintype.card_fin, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  rw [← pow_add, show m*2+l*2=2*(m+l) by omega, mul_assoc]

def PrintsInternal (B : Finset (Fin n)) {m l : ℕ}
    (M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))) (L : Fin l × Bool → ↥B)
    (c : InternalCode B m l) : Prop :=
  p.MaxPairs M ∧ p.MaxPairs L ∧ (∃ s, p.Encodes Bᶜ B s c.2.1.val ∧
      ∀ a, s a.val = c.1 a) ∧
    (∀ i, p.star Bᶜ (M i).val = (c.2.2.1 i).val) ∧
    (∀ i, p.star B (L i).val = (c.2.2.2 i).val)

theorem with_pairs_code (hn : 1024 ≤ n) {B : Finset (Fin n)} {m l : ℕ}
    {M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))} {L : Fin l × Bool → ↥B}
    (h : p.WithPairs B M L) : ∃ c, p.PrintsInternal B M L c := by
  obtain ⟨s, J, _, hc, enc⟩ := p.regular_encode hn h.1 h.2.1
  exact ⟨⟨fun a => s a.val, ⟨J, mem_thin.mpr hc⟩,
    fun i => ⟨_, p.regular_star h.1.flip_side (M i)⟩,
    fun i => ⟨_, p.regular_star h.1 (L i)⟩⟩,
    h.2.2.1, h.2.2.2, ⟨s, enc, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

theorem with_pairs_inj {q : PO n} {B : Finset (Fin n)} {m l : ℕ}
    {M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))} {L : Fin l × Bool → ↥B}
    {c : InternalCode B m l} (hp : p.PrintsInternal B M L c)
    (hq : q.PrintsInternal B M L c) (h : p.cells Bᶜ B = q.cells Bᶜ B) : p = q := by
  obtain ⟨mp, lp, ⟨s, hs, es⟩, ep, fp⟩ := hp
  obtain ⟨mq, lq, ⟨t, ht, et⟩, eq, fq⟩ := hq
  exact p.all_ext mp mq lp lq hs ht (fun a ha => (es ⟨a,ha⟩).trans (et ⟨a,ha⟩).symm)
    h (fun i => (ep i).trans (eq i).symm) (fun i => (fp i).trans (fq i).symm)

def pairCost (a b m : ℕ) : ℕ := 3^(m*b)*2^(a*b-m*b*2)

theorem with_pairs_bound (hn : 1024 ≤ n) {B : Finset (Fin n)} {m l : ℕ}
    (M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))) (L : Fin l × Bool → ↥B) :
    Nat.card {p : PO n // p.WithPairs B M L} ≤
      Nat.card (InternalCode B m l) * min (pairCost (n-B.card) B.card m)
        (pairCost B.card (n-B.card) l) := by
  by_cases ex : ∃ p : PO n, p.WithPairs B M L
  · obtain ⟨p, _, _, hM, hL⟩ := ex
    rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
    apply le_min
    · let U := {w : ↥(Bᶜ : Finset (Fin n)) × ↥B → Bool // AvoidPairs M w}
      have hc : Nat.card U ≤ pairCost (n-B.card) B.card m := by
        simpa only [Nat.card_eq_finsetCard, Finset.card_compl, Fintype.card_fin,
          pairCost] using (pair_blocks (B := ↥B) hM.1.1)
      refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
      rw [← Nat.card_prod]
      refine count_by_codes (fun q (d : InternalCode B m l × U) =>
        q.PrintsInternal B M L d.1 ∧ q.cells Bᶜ B = d.2.val) ?_ ?_
      · intro q hq
        obtain ⟨c, hc⟩ := q.with_pairs_code hn hq
        exact ⟨⟨c, _, q.cells_pairs B hq.2.2.1.1⟩, hc, rfl⟩
      · exact fun q r _ h g => q.with_pairs_inj h.1 g.1 (h.2.trans g.2.symm)
    · let U := {w : ↥B × ↥(Bᶜ : Finset (Fin n)) → Bool // AvoidPairs L w}
      have hc : Nat.card U ≤ pairCost B.card (n-B.card) l := by
        simpa only [Nat.card_eq_finsetCard, Finset.card_compl, Fintype.card_fin,
          pairCost] using (pair_blocks (B := ↥(Bᶜ : Finset (Fin n))) hL.1.1)
      refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
      rw [← Nat.card_prod]
      refine count_by_codes (fun q (d : InternalCode B m l × U) =>
        q.PrintsInternal B M L d.1 ∧ q.cells B Bᶜ = d.2.val) ?_ ?_
      · intro q hq
        obtain ⟨c, hc⟩ := q.with_pairs_code hn hq
        exact ⟨⟨c, _, q.cells_pairs Bᶜ hq.2.2.2.1⟩, hc, rfl⟩
      · intro q r _ h g
        apply q.with_pairs_inj h.1 g.1
        funext e
        have he := congrFun (h.2.trans g.2.symm) e.swap
        apply Bool.eq_iff_iff.mpr
        change q.cell e.1.val e.2.val = true ↔ r.cell e.1.val e.2.val = true
        change q.cell e.2.val e.1.val = r.cell e.2.val e.1.val at he
        rw [cell_iff, cell_iff]
        exact ⟨fun a => r.flip (r.cell_iff.mp (he ▸ q.cell_iff.mpr (q.flip a))),
          fun a => q.flip (q.cell_iff.mp (he.symm ▸ r.cell_iff.mpr (r.flip a)))⟩
  · let _ : IsEmpty {p : PO n // p.WithPairs B M L} := ⟨fun r => ex ⟨_, r.property⟩⟩
    simp

end PO

def fee (n : ℕ) := 2^(n/256)

theorem fee_large {n : ℕ} (hn : 1048576 ≤ n) : n+1 ≤ fee n := by
  have h : ∀ k : ℕ, 4 ≤ k → k*k ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  refine le_trans ?_ (h (n/256) (by omega))
  have hh : 257*(n/256) ≤ (n/256)*(n/256) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem block_pow_le_two (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hk : (k:ℝ)*x ≤ 1/2) : (1+x)^k ≤ 2 := by
  have hlow : (1:ℝ)/2 ≤ (1+ -x)^k := by
    apply le_trans _ (one_add_mul_le_pow (a := -x) (by linarith) k)
    linarith
  have hmul : (1+x)^k * (1+ -x)^k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  linarith only [hmul, mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ (1+x)^k by positivity)]

theorem thin_fee {n k : ℕ} (hn : 1048576 ≤ n) (α : Type*) [Fintype α]
    (ha : Fintype.card α ≤ 2*n) (hk : k ≤ n/8192) :
    (thin α k).card ≤ fee n := by
  let x : ℝ := 1/16384
  have h₀ : 0 < x := by norm_num [x]
  have h₁ : x ≤ 1 := by norm_num [x]
  have h₂ : (1+x)^8192 ≤ 2 := block_pow_le_two x 8192 h₀.le h₁ (by norm_num [x])
  have h₃ : ((thin α k).card : ℝ) ≤ (1+x)^Fintype.card α * 2^(14*k) := by
    rw [pow_mul (2:ℝ) 14, show (2:ℝ)^14 = 16384 by norm_num, ← div_le_iff₀ (by positivity)]
    have h := thin_le α k x h₀ h₁
    simpa only [x, one_div, inv_pow, div_eq_mul_inv, one_mul] using h
  have h₄ : (1+x)^Fintype.card α ≤ (2:ℝ)^(n/4096+1) := by
    calc
      _ ≤ (1+x)^(8192*(n/4096+1)) := pow_le_pow_right₀ (le_add_of_nonneg_right h₀.le) (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (add_nonneg zero_le_one h₀.le) _) h₂ _
  have h₅ : ((thin α k).card : ℝ) ≤ (2:ℝ)^(n/256) := by
    refine h₃.trans ((mul_le_mul_of_nonneg_right h₄ (by positivity)).trans ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold fee
  exact_mod_cast h₅

theorem cover_fee {α ι : Type*} [Finite α] [Fintype ι] {n k l T : ℕ}
    {P : α → Prop} (Q : ι → α → Prop) (h : ∀ a, P a → ∃ i, Q i a)
    (hi : Fintype.card ι ≤ fee n ^ k)
    (hu : ∀ i, Nat.card {a // Q i a} * fee n ^ (l+k) ≤ T) :
    Nat.card {a // P a} * fee n ^ l ≤ T := by
  have hp : 0 < fee n ^ k := by unfold fee; positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_right _ (count_cover Q h)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm T]
  exact Nat.mul_le_mul_right _ hi

namespace PO
variable {n : ℕ}

theorem three_gain (m : ℕ) : 2^(m/3) * 3^m ≤ 4^m := by
  have h : m = 3*(m/3) + m%3 := by omega
  calc
    _ = (2*3^3)^(m/3) * 3^(m%3) := by
      rw [mul_pow, mul_assoc, ← pow_mul, ← pow_add, ← h]
    _ ≤ (4^3)^(m/3) * 4^(m%3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 4^m := by rw [← pow_mul, ← pow_add, ← h]

theorem pair_saving {a b m l : ℕ} (ha : 2*m ≤ a) (hb : n ≤ 4*b) (hl : l ≤ m) :
    fee n ^ (9*(m+l)) * pairCost a b m ≤ 2^(a*b) := by
  have hexp : (n/256)*(9*(m+l)) ≤ m*b/3 := by
    have h₁ := Nat.mul_le_mul_left (n/256) (show 9*(m+l) ≤ 18*m by omega)
    have h₂ := Nat.mul_le_mul_right m (show 54*(n/256) ≤ b by omega)
    rw [show (n/256)*(18*m) = 18*(n/256*m) by ring] at h₁
    rw [mul_assoc, mul_comm b m] at h₂
    omega
  have hg : m*b*2 ≤ a*b := by
    rw [show m*b*2 = 2*m*b by ring]
    exact Nat.mul_le_mul_right b ha
  unfold fee pairCost
  rw [← pow_mul, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) hexp)).trans (three_gain _))).trans ?_
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, show 2*(m*b) + (a*b-m*b*2) = a*b by omega]

theorem internal_small {B : Finset (Fin n)} (hn : 1048576 ≤ n) (m l : ℕ) :
    Nat.card (InternalCode B m l) ≤ 2^(n-B.card) * fee n ^ (1+2*(m+l)) := by
  rw [internal_card, pow_add, pow_one, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (thin_fee hn (Fin n) (by rw [Fintype.card_fin]; omega) le_rfl)
    (Nat.pow_le_pow_left (thin_fee hn (Fin n × Bool) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) (by omega)) _))

theorem fixed_saving (hn : 1048576 ≤ n) {B : Finset (Fin n)} {m l : ℕ}
    (hp : 1 ≤ m+l)
    (M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))) (L : Fin l × Bool → ↥B) :
    Nat.card {p : PO n // p.WithPairs B M L} * fee n ^ (4 + 2*(m+l)) ≤ wt n B.card := by
  by_cases he : ∃ p : PO n, p.WithPairs B M L
  · obtain ⟨p, reg, _, hm, hl⟩ := he
    have hmc := Fintype.card_le_of_injective _ hm.1.1
    have hlc := Fintype.card_le_of_injective _ hl.1.1
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, Finset.card_compl] at hmc hlc
    let t := min (pairCost (n-B.card) B.card m) (pairCost B.card (n-B.card) l)
    have hsave : fee n ^ (9*(m+l)) * t ≤ 2^(B.card*(n-B.card)) := by
      rcases le_total m l with h | h
      · rw [add_comm m l]
        exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
          (pair_saving (by omega) reg.other h)
      · rw [mul_comm B.card (n-B.card)]
        exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
          (pair_saving (by omega) reg.large h)
    refine (Nat.mul_le_mul_right _ ((with_pairs_bound (by omega) M L).trans
      (Nat.mul_le_mul_right t (internal_small hn m l)))).trans ?_
    calc
      _ = 2^(n-B.card) * (fee n ^ ((1+2*(m+l))+(4+2*(m+l))) * t) := by rw [pow_add]; ring
      _ ≤ 2^(n-B.card) * (fee n ^ (9*(m+l)) * t) := by
        have hfee : 0 < fee n := by unfold fee; positivity
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hfee (by omega)))
      _ ≤ _ := Nat.mul_le_mul_left _ hsave
  · let _ : IsEmpty {p : PO n // p.WithPairs B M L} := ⟨fun r => he ⟨_, r.property⟩⟩
    simp

def SizedPairs (p : PO n) (B : Finset (Fin n)) (m l : ℕ) : Prop :=
  1 ≤ m+l ∧ ∃ (M : Fin m × Bool → ↥(Bᶜ : Finset (Fin n))) (L : Fin l × Bool → ↥B),
    p.WithPairs B M L

theorem sized_saving (hn : 1048576 ≤ n) (B : Finset (Fin n)) (m l : ℕ) :
    Nat.card {p : PO n // p.SizedPairs B m l} * fee n ^ 4 ≤ wt n B.card := by
  let U := (Fin m × Bool → ↥(Bᶜ : Finset (Fin n))) × (Fin l × Bool → ↥B)
  by_cases hp : 1 ≤ m+l
  · refine cover_fee (k := 2*(m+l)) (fun u : U => fun p : PO n => p.WithPairs B u.1 u.2)
      ?_ ?_ (fun u => fixed_saving hn hp u.1 u.2)
    · rintro p ⟨_, M, L, h⟩
      exact ⟨⟨M,L⟩,h⟩
    · have h₀ := fee_large hn
      have hb : B.card ≤ n := by simpa using Finset.card_le_univ B
      simp only [U, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_coe, Finset.card_compl]
      rw [show 2*(m+l) = m*2+l*2 by omega, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  · let _ : IsEmpty {p : PO n // p.SizedPairs B m l} := ⟨fun r => hp r.property.1⟩
    simp

def Defect (p : PO n) (B : Finset (Fin n)) : Prop :=
  p.Regular B ∧ (¬ ∃ F : Fin (scale n) × Bool → ↥B, p.Links Bᶜ F) ∧ ¬ p.Standard

theorem defect_desc {p : PO n} {B : Finset (Fin n)} (hn : 1024 ≤ n)
    (h : p.Defect B) : ∃ i : Fin (n+1) × Fin (n+1), p.SizedPairs B i.1.val i.2.val := by
  obtain ⟨m, hm, M, hM⟩ := p.maximal_pairs Bᶜ
  obtain ⟨l, hl, L, hL⟩ := p.maximal_pairs B
  refine ⟨⟨⟨m, by omega⟩, ⟨l, by omega⟩⟩, ?_, M, L, h.1, h.2.1, hM, hL⟩
  change 1 ≤ m+l
  by_contra! he
  apply h.2.2
  apply p.regular_standard hn h.1 h.2.1
  intro x y e
  constructor
  · intro hx hy
    rcases hL.2 ⟨x,hx⟩ ⟨y,hy⟩ e with ⟨i,_⟩ | ⟨i,_⟩ <;> have := i.1.isLt <;> omega
  · intro hy
    by_contra hx
    rcases hM.2 ⟨x,Finset.mem_compl.mpr hx⟩ ⟨y,Finset.mem_compl.mpr hy⟩ e with
      ⟨i,_⟩ | ⟨i,_⟩ <;> have := i.1.isLt <;> omega

theorem defect_fixed (hn : 1048576 ≤ n) (B : Finset (Fin n)) :
    Nat.card {p : PO n // p.Defect B} * fee n ^ 2 ≤ wt n B.card := by
  refine cover_fee (k := 2)
    (fun (i : Fin (n+1) × Fin (n+1)) (p : PO n) => p.SizedPairs B i.1.val i.2.val)
    (fun _ h => defect_desc (by omega) h) ?_ (fun i => sized_saving hn B _ _)
  rw [Fintype.card_prod, Fintype.card_fin, sq]
  exact Nat.mul_le_mul (fee_large hn) (fee_large hn)

theorem defect_bound (hn : 1048576 ≤ n) :
    Nat.card {p : PO n // ∃ B, p.Defect B} * fee n ^ 2 ≤ normalizer n := by
  refine (Nat.mul_le_mul_right _ (count_cover (fun B (p : PO n) => p.Defect B)
    (fun _ h => h))).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun B _ => defect_fixed hn B)).trans ?_
  simpa using (sum_wt (Finset.univ : Finset (Fin n))).le

end PO

/-- A cut for which the fine count suffices. -/
def Ready {n : ℕ} (p : PO n) : Prop :=
  ∃ B : Finset (Fin n), p.Regular B ∧
    ¬ ∃ F : Fin (PO.scale n) × Bool → ↥B, p.Links Bᶜ F

def rough (n : ℕ) := Nat.card {p : PO n // ¬ p.Sparse (n/32) ∧ ¬ Ready p}

theorem rough_split (n : ℕ) :
    residual n ≤ rough n + Nat.card {p : PO n // ∃ B, p.Defect B} := by
  apply count_or
  rintro p ⟨hs, hns⟩
  by_cases e : Ready p
  · obtain ⟨B, h, k⟩ := e
    exact Or.inr ⟨B, h, k, hns⟩
  · exact Or.inl ⟨hs, e⟩

theorem residual_of_rough
    (h : Tendsto (fun n => (rough n : ℝ) / normalizer n) atTop (nhds 0)) :
    Tendsto (fun n => (residual n : ℝ) / normalizer n) atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => n/256) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨256*b, fun n hn => ?_⟩
    omega
  have hl : Tendsto (fun n : ℕ => ((2:ℝ)⁻¹)^(n/256)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num)).comp ht
  have hu : Tendsto (fun n => (rough n : ℝ) / normalizer n + ((2:ℝ)⁻¹)^(n/256))
      atTop (nhds 0) := by simpa using h.add hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1048576] with n hn
  have hb : (residual n:ℝ) ≤ (rough n:ℝ) + Nat.card {p : PO n // ∃ B, p.Defect B} := by
    exact_mod_cast rough_split n
  have hp : 0 < (normalizer n:ℝ) := Nat.cast_pos.mpr (norm_pos _)
  refine (div_le_div_of_nonneg_right hb hp.le).trans ?_
  rw [add_div, inv_pow, ← one_div]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ hp (by positivity), one_mul]
  have hf : fee n ≤ fee n ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by unfold fee; positivity)
  have hv := (Nat.mul_le_mul_left _ hf).trans (PO.defect_bound hn)
  unfold fee at hv
  exact_mod_cast hv

theorem h2_of_rough
    (h1 : Tendsto (fun n => (Nat.card (Im n) : ℝ) / normalizer n) atTop (nhds 1))
    (h : Tendsto (fun n => (rough n : ℝ) / normalizer n) atTop (nhds 0)) :
    Tendsto (fun n => (partialOrderCount n : ℝ) / normalizer n) atTop (nhds 1) :=
  h2_of_residual h1 (residual_of_rough h)

namespace PO
variable {n : ℕ} (p : PO n)

/-- Explicit auxiliary data for the quadratic-error estimates. -/
def internal (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => (e.1 ∈ B ↔ e.2 ∈ B) ∧ p.arc e.1 e.2

def heights (x : Fin n) : Fin (n+1) := ⟨p.rank x, Nat.lt_succ_of_le (p.rank_bound x)⟩

theorem graph_ext {q : PO n} {B : Finset (Fin n)} (hr : p.heights = q.heights)
    (hi : p.internal B = q.internal B) (hc : p.cells Bᶜ B = q.cells Bᶜ B) :
    p = q := by
  have hr' : ∀ x, p.rank x = q.rank x := fun x =>
    congrArg Fin.val (congrFun hr x)
  have cross : ∀ a ∈ Bᶜ, ∀ b ∈ B, p.adj a b ↔ q.adj a b := by
    intro a ha b hb
    rw [← p.cell_iff, ← q.cell_iff]
    have h : p.cell a b = q.cell a b := congrFun hc (⟨a,ha⟩,⟨b,hb⟩)
    rw [h]
  apply p.ext_arcs
  intro x y
  by_cases h : x ∈ B ↔ y ∈ B
  · have e : (x,y) ∈ p.internal B ↔ (x,y) ∈ q.internal B := by rw [hi]
    simpa [internal, h] using e
  rw [p.arc_iff, q.arc_iff, hr', hr']
  by_cases hx : x ∈ B
  · have hy : y ∉ B := fun hy => h (iff_of_true hx hy)
    have hc' := cross y (Finset.mem_compl.mpr hy) x hx
    exact and_congr ⟨fun e => q.flip (hc'.mp (p.flip e)),
      fun e => p.flip (hc'.mpr (q.flip e))⟩ Iff.rfl
  · have hy : y ∈ B := Classical.byContradiction fun hy => h (iff_of_false hx hy)
    exact and_congr (cross x (Finset.mem_compl.mpr hx) y hy) Iff.rfl

def overhead (n d : ℕ) : ℕ := (n+1)^n * (thin (Fin n × Fin n) d).card

theorem graph_count (B : Finset (Fin n)) (d : ℕ)
    {P : PO n → Prop} (Q : (↥(Bᶜ : Finset (Fin n)) × ↥B → Bool) → Prop)
    (h : ∀ p, P p → (p.internal B).card ≤ d ∧ Q (p.cells Bᶜ B)) :
    Nat.card {p // P p} ≤ overhead n d * Nat.card {w // Q w} := by
  let U := ((Fin n → Fin (n+1)) × ↥(thin (Fin n × Fin n) d)) × {w // Q w}
  have hc : Nat.card U = overhead n d * Nat.card {w // Q w} := by
    unfold U overhead
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      Nat.card_eq_finsetCard]
  rw [← hc]
  refine count_by_codes (fun p (c : U) => p.heights = c.1.1 ∧
    p.internal B = c.1.2.val ∧ p.cells Bᶜ B = c.2.val) ?_ ?_
  · intro p hp
    obtain ⟨hi, hq⟩ := h p hp
    exact ⟨⟨⟨p.heights, _, mem_thin.mpr hi⟩, _, hq⟩, rfl, rfl, rfl⟩
  · rintro p q _ ⟨a,b,c⟩ ⟨e,f,g⟩
    exact p.graph_ext (a.trans e.symm) (b.trans f.symm) (c.trans g.symm)

theorem plain_count (B : Finset (Fin n)) (d : ℕ) :
    Nat.card {p : PO n // (p.internal B).card ≤ d} ≤
      overhead n d * 2^((n-B.card)*B.card) := by
  refine (graph_count B d (fun _ => True) (fun _ h => ⟨h, trivial⟩)).trans ?_
  rw [Nat.card_subtype_true, Nat.card_fun, Nat.card_prod, Nat.card_eq_finsetCard,
    Nat.card_eq_finsetCard, Finset.card_compl, Fintype.card_fin,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]

theorem double_fixed (B : Finset (Fin n)) (d k : ℕ)
    (M : Fin k × Bool → ↥(Bᶜ : Finset (Fin n))) (L : Fin k × Bool → ↥B) :
    Nat.card {p : PO n // (p.internal B).card ≤ d ∧ p.Links B M ∧ p.Links Bᶜ L} ≤
      overhead n d * (15^(k*k) * 2^((n-B.card)*B.card-k*k*4)) := by
  by_cases h : Function.Injective M ∧ Function.Injective L
  · refine (graph_count B d (AvoidQuads M L)
      (fun p hp => ⟨hp.1, p.cells_links hp.2.1 hp.2.2⟩)).trans ?_
    apply Nat.mul_le_mul_left
    simpa only [Nat.card_eq_finsetCard, Finset.card_compl, Fintype.card_fin] using
      quad_blocks h.1 h.2
  · let _ : IsEmpty {p : PO n // (p.internal B).card ≤ d ∧ p.Links B M ∧ p.Links Bᶜ L} :=
      ⟨fun r => h ⟨r.property.2.1.1, r.property.2.2.1⟩⟩
    simp

def Double (B : Finset (Fin n)) (d k : ℕ) : Prop :=
  (p.internal B).card ≤ d ∧
    (∃ M : Fin k × Bool → ↥(Bᶜ : Finset (Fin n)), p.Links B M) ∧
    (∃ L : Fin k × Bool → ↥B, p.Links Bᶜ L)

theorem double_count (B : Finset (Fin n)) (d k : ℕ) :
    Nat.card {p : PO n // p.Double B d k} ≤
      n^(4*k) * (overhead n d * (15^(k*k) * 2^((n-B.card)*B.card-k*k*4))) := by
  let U := (Fin k × Bool → ↥(Bᶜ : Finset (Fin n))) × (Fin k × Bool → ↥B)
  refine (count_cover (fun (u : U) (p : PO n) => (p.internal B).card ≤ d ∧
    p.Links B u.1 ∧ p.Links Bᶜ u.2) ?_).trans ?_
  · rintro p ⟨h, ⟨M, hm⟩, L, hl⟩
    exact ⟨⟨M,L⟩, h, hm, hl⟩
  · refine (Finset.sum_le_sum (fun u _ => double_fixed B d k u.1 u.2)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    apply Nat.mul_le_mul_right
    have hb : B.card ≤ n := by simpa using Finset.card_le_univ B
    simp only [U, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe, Finset.card_compl]
    rw [show 4*k = k*2+k*2 by omega, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) _) (Nat.pow_le_pow_left hb _)

theorem double_of_not_ready {B : Finset (Fin n)} {d : ℕ} (r : p.Regular B)
    (hi : (p.internal B).card ≤ d) (h : ¬ Ready p) : p.Double B d (scale n) := by
  refine ⟨hi, ?_, ?_⟩
  · have h' : ∃ M : Fin (scale n) × Bool → ↥(Bᶜ : Finset (Fin n)), p.Links (Bᶜ)ᶜ M :=
      Classical.byContradiction fun e => h ⟨Bᶜ, r.flip_side, e⟩
    rwa [compl_compl] at h'
  · exact Classical.byContradiction fun e => h ⟨B, r, e⟩

theorem empty_fixed (B : Finset (Fin n)) (d : ℕ)
    (X Y : Finset (Fin n)) (hx : X ⊆ Bᶜ) (hy : Y ⊆ B) :
    Nat.card {p : PO n // (p.internal B).card ≤ d ∧
      ∀ a ∈ X, ∀ b ∈ Y, ¬ p.adj a b} ≤
      overhead n d * 2^((n-B.card)*B.card-X.card*Y.card) := by
  let f : (↥X × ↥Y) × Unit → ↥(Bᶜ : Finset (Fin n)) × ↥B :=
    fun t => (⟨t.1.1.val, hx t.1.1.property⟩, ⟨t.1.2.val, hy t.1.2.property⟩)
  have hf : Function.Injective f := by
    intro x y h
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) h))
      (Subtype.ext (congrArg (fun z => z.2.val) h))) (Subsingleton.elim _ _)
  refine (graph_count B d (misses f) ?_).trans ?_
  · intro p hp
    exact ⟨hp.1, fun i all => hp.2 _ i.1.property _ i.2.property
      (p.cell_iff.mp (all ()))⟩
  · apply Nat.mul_le_mul_left
    simpa only [Nat.card_prod, Nat.card_eq_finsetCard, Finset.card_compl, Fintype.card_fin,
      show Nat.card Unit = 1 by simp [Nat.card_eq_fintype_card], pow_one, mul_one, one_pow,
      one_mul, show (2:ℕ)-1=1 by decide] using blocks hf

end PO

namespace PO
variable {n : ℕ} (p : PO n)

def Near (B : Finset (Fin n)) (d : ℕ) : Prop :=
  (p.internal B).card ≤ d ∧
  (∀ a ∈ Bᶜ, n < 64*(p.nb B a).card) ∧ (∀ b ∈ B, n < 64*(p.nb Bᶜ b).card)

def blankCost (n d a k : ℕ) : ℕ := 2^(2*n) * (overhead n d * 2^(a-k*k))

theorem blank_bound (B : Finset (Fin n)) (d k : ℕ) :
    Nat.card {p : PO n // (p.internal B).card ≤ d ∧ ¬ p.Dense Bᶜ B k} ≤
      blankCost n d ((n-B.card)*B.card) k := by
  let U := Finset (Fin n) × Finset (Fin n)
  let Q := fun (u : U) (p : PO n) => (p.internal B).card ≤ d ∧
    u.1 ⊆ Bᶜ ∧ u.2 ⊆ B ∧ k ≤ u.1.card ∧ k ≤ u.2.card ∧
    ∀ a ∈ u.1, ∀ b ∈ u.2, ¬ p.adj a b
  have cost : ∀ u, Nat.card {p // Q u p} ≤ overhead n d * 2^((n-B.card)*B.card-k*k) := by
    intro u
    by_cases e : ∃ p, Q u p
    · obtain ⟨_, _, hx, hy, ha, hb, _⟩ := e
      refine (count_mono (P := Q u) (Q := fun p : PO n => (p.internal B).card ≤ d ∧
        ∀ a ∈ u.1, ∀ b ∈ u.2, ¬ p.adj a b)
        (fun _ h => ⟨h.1, h.2.2.2.2.2⟩)).trans ?_
      refine (empty_fixed B d u.1 u.2 hx hy).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_left (Nat.mul_le_mul ha hb) _))
    · let _ : IsEmpty {p // Q u p} := ⟨fun r => e ⟨_, r.property⟩⟩
      simp
  refine (count_cover Q ?_).trans ?_
  · rintro p ⟨hp, h⟩
    unfold Dense at h
    push Not at h
    obtain ⟨X,hx,Y,hy,ha,hb,he⟩ := h
    exact ⟨(X,Y),hp,hx,hy,ha,hb,he⟩
  · refine (Finset.sum_le_sum (fun u _ => cost u)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    unfold blankCost U
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← pow_add, two_mul]

def cutCost (n d b : ℕ) : ℕ :=
  let k := scale n
  let a := (n-b)*b
  if n ≤ 4*b ∧ n ≤ 4*(n-b) then
    blankCost n d a k + n^(4*k) * (overhead n d * (15^(k*k) * 2^(a-k*k*4)))
  else overhead n d * 2^a

theorem cut_bound (B : Finset (Fin n)) (d : ℕ) :
    Nat.card {p : PO n // p.Near B d ∧ ¬ Ready p} ≤ cutCost n d B.card := by
  unfold cutCost
  dsimp only
  split_ifs with h
  · refine (count_or (Q := fun p : PO n =>
        (p.internal B).card ≤ d ∧ ¬ p.Dense Bᶜ B (scale n))
      (R := fun p => p.Double B d (scale n)) ?_).trans
        (Nat.add_le_add (blank_bound B d _) (double_count B d _))
    rintro p ⟨⟨hi, ha, hb⟩, hnr⟩
    by_cases hd : p.Dense Bᶜ B (scale n)
    · exact .inr (p.double_of_not_ready ⟨h.1,h.2,hd,ha,hb⟩ hi hnr)
    · exact .inl ⟨hi, hd⟩
  · exact (count_mono (Q := fun p : PO n => (p.internal B).card ≤ d)
      (fun _ h => h.1.1)).trans (plain_count B d)

end PO

def far (n d : ℕ) := Nat.card {p : PO n // ¬ p.Sparse (n/32) ∧ ¬ ∃ B, p.Near B d}

theorem rough_count (n d : ℕ) :
    rough n ≤ far n d + ∑ B : Finset (Fin n), PO.cutCost n d B.card := by
  refine (count_or (Q := fun p : PO n => ¬ p.Sparse (n/32) ∧ ¬ ∃ B, p.Near B d)
    (R := fun p => ∃ B, p.Near B d ∧ ¬ Ready p) ?_).trans (Nat.add_le_add_left ?_ _)
  · rintro p ⟨hs, hn⟩
    by_cases h : ∃ B, p.Near B d
    · obtain ⟨B,hb⟩ := h
      exact .inr ⟨B,hb,hn⟩
    · exact .inl ⟨hs,h⟩
  · exact (count_cover (fun B (p : PO n) => p.Near B d ∧ ¬ Ready p)
      (fun _ h => h)).trans (Finset.sum_le_sum (fun B _ => PO.cut_bound B d))

def allowance (n : ℕ) := n^2 / 2^48

theorem h2_of_containers
    (h1 : Tendsto (fun n => (Nat.card (Im n) : ℝ) / normalizer n) atTop (nhds 1))
    (hf : Tendsto (fun n => (far n (allowance n) : ℝ) / normalizer n) atTop (nhds 0))
    (hc : Tendsto (fun n =>
      ((∑ B : Finset (Fin n), PO.cutCost n (allowance n) B.card : ℕ) : ℝ) / normalizer n)
      atTop (nhds 0)) :
    Tendsto (fun n => (partialOrderCount n : ℝ) / normalizer n) atTop (nhds 1) := by
  apply h2_of_rough h1
  have hu := hf.add hc
  rw [zero_add] at hu
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hu
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rough_count n _)) (Nat.cast_nonneg _)


/-! ## Numerical bounds for exceptional cuts and small containers -/

def largeN : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639936
def reserve (n : ℕ) := n^2 / 18014398509481984
def quarter (n : ℕ) := n^2 / 4

theorem thin_bits (α : Type*) [Fintype α] (r t k b : ℕ)
    (ht : 2*t ≤ 2^r) (hb : Fintype.card α ≤ t*b) :
    (thin α k).card ≤ 2^(b+r*k) := by
  let x : ℝ := ((2:ℝ)^r)⁻¹
  have h₀ : 0 < x := by unfold x; positivity
  have h₁ : x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hx : (t:ℝ)*x ≤ 1/2 := by
    rw [show x = ((2:ℝ)^r)⁻¹ by rfl, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by norm_num), one_mul, mul_comm]
    exact_mod_cast ht
  have h₂ := block_pow_le_two x t h₀.le h₁ hx
  have h₃ : (1+x)^Fintype.card α ≤ (2:ℝ)^b := by
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right h₀.le) hb).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (add_nonneg zero_le_one h₀.le) _) h₂ _
  have h : ((thin α k).card : ℝ) ≤ (2:ℝ)^(b+r*k) := by
    rw [pow_add, pow_mul, ← div_le_iff₀ (by positivity), div_eq_mul_inv, ← inv_pow]
    exact (thin_le α k x h₀ h₁).trans h₃
  exact_mod_cast h

theorem reserve_large {n : ℕ} (hn : largeN ≤ n) : n ≤ reserve n := by
  unfold largeN at hn
  unfold reserve
  rw [sq]
  have := Nat.mul_le_mul_right n (show 18014398509481984 ≤ n by omega)
  omega

theorem labels {n : ℕ} (hn : largeN ≤ n) : (n+1)^n ≤ 2^(reserve n) := by
  have h : ∀ k : ℕ, 4 ≤ k → k*k ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  unfold largeN at hn
  let l := n/18014398509481984
  have hl : n+1 ≤ 2^l := by
    have hh : 36028797018963968*l ≤ l*l := Nat.mul_le_mul_right _ (by unfold l; omega)
    refine le_trans ?_ (h l (by unfold l; omega))
    unfold l at *
    omega
  refine (Nat.pow_le_pow_left hl n).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold reserve
  rw [sq]
  have := Nat.mul_le_mul_right n (show 18014398509481984*l ≤ n by unfold l; omega)
  rw [mul_assoc] at this
  omega

theorem quarter_le (n : ℕ) : 2^(quarter n) ≤ normalizer n := by
  unfold normalizer
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun b => n.choose b * 2^(n-b) * 2^(b*(n-b)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr
      (show n/2 < n+1 by omega)))
  rw [mul_assoc, ← pow_add]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega : n/2 ≤ n)))
  apply Nat.pow_le_pow_right (by decide)
  unfold quarter
  have h : n^2 ≤ 4*(n-n/2+n/2*(n-n/2)) := by
    by_cases e : n = 0
    · simp [e]
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he|he
    · rw [show n-n/2 = n/2 by omega]
      nlinarith only [congrArg (fun t : ℕ => t^2) he, Nat.zero_le (n/2)]
    · rw [show n-n/2 = n/2+1 by omega]
      nlinarith only [congrArg (fun t : ℕ => t^2) he, Nat.zero_le (n/2)]
  omega

theorem negligible (a : ℕ → ℕ)
    (h : ∀ n, largeN ≤ n → 2^n * a n ≤ 2^(quarter n)) :
    Tendsto (fun n => (a n:ℝ) / normalizer n) atTop (nhds 0) := by
  have hu : Tendsto (fun n : ℕ => ((2:ℝ)⁻¹)^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop largeN] with n hn
  have hp : 0 < (normalizer n:ℝ) := Nat.cast_pos.mpr (norm_pos _)
  rw [inv_pow, ← one_div, div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
  exact_mod_cast (h n hn).trans (quarter_le n)

theorem overhead_bound {n : ℕ} (hn : largeN ≤ n) :
    PO.overhead n (allowance n) ≤ 2^(n^2/1099511627776) := by
  have hv := thin_bits (Fin n × Fin n) 48 140737488355328 (allowance n) (n^2/140737488355328+1)
    (by decide) (by rw [Fintype.card_prod, Fintype.card_fin, sq]; omega)
  refine (Nat.mul_le_mul (labels hn) hv).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh := reserve_large hn
  unfold largeN at hn
  unfold reserve at *
  unfold allowance
  rw [show (2:ℕ)^48 = 281474976710656 by decide]
  omega

theorem fifteen_gain (m : ℕ) : 2^(m/16) * 15^m ≤ 16^m := by
  have h : m = 16*(m/16) + m%16 := by omega
  calc
    _ = (2*15^16)^(m/16) * 15^(m%16) := by
      rw [mul_pow, mul_assoc, ← pow_mul, ← pow_add, ← h]
    _ ≤ (16^16)^(m/16) * 16^(m%16) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 16^m := by rw [← pow_mul, ← pow_add, ← h]


theorem quad_saving {m a : ℕ} (h : m*4 ≤ a) :
    15^m * 2^(a-m*4) ≤ 2^(a-m/16) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(m/16))
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (fifteen_gain _)).trans ?_
  rw [show (16:ℕ) = 2^4 by decide, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem area {n u v : ℕ} (he : u+v=n) : 4*(u*v) ≤ n^2 := by
  rw [← he]
  nlinarith [sq_nonneg ((u:ℤ)-v)]

theorem off_area {n u v : ℕ} (he : u+v=n) (hu : 4*u < n) : 16*(u*v) ≤ 3*n^2 := by
  rw [← he] at *
  have hh : 3*u ≤ v := by omega
  nlinarith [Nat.mul_le_mul hh hh, Nat.mul_le_mul_left v hh]

theorem cut_bits {n b : ℕ} (hn : largeN ≤ n) (hb : b ≤ n) :
    2^(2*n) * PO.cutCost n (allowance n) b ≤ 2^(quarter n) := by
  have hu := overhead_bound hn
  have hr := reserve_large hn
  have he : (n-b)+b=n := by omega
  have hl := labels hn
  unfold largeN at hn
  unfold reserve at hr hl
  unfold quarter PO.cutCost
  dsimp only
  split_ifs with h
  · let k := PO.scale n
    let a := (n-b)*b
    have hk : n ≤ 16384*k ∧ 4*k ≤ n := by unfold k PO.scale; omega
    have ha : 4*a ≤ n^2 := area he
    have hk' : 4*k ≤ n := hk.2
    have hm : k*k*4 ≤ a := by
      have hm₁ : 2*k ≤ n-b := by unfold k PO.scale; omega
      have hm₂ : 2*k ≤ b := by unfold k PO.scale; omega
      exact le_trans (le_of_eq (by ring : k*k*4 = 2*k*(2*k))) (Nat.mul_le_mul hm₁ hm₂)
    have hq : n^2 ≤ 268435456*(k*k) := by
      exact le_trans (Nat.pow_le_pow_left hk.1 2) (le_of_eq (by ring))
    have hl' : n^(4*k) ≤ 2^(n^2/18014398509481984) :=
      ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) hk')).trans hl
    have h₀ : 2^(2*n) * PO.blankCost n (allowance n) a k ≤ 2^(n^2/4-1) := by
      unfold PO.blankCost
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ hu))).trans ?_
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h₁ : 2^(2*n) * (n^(4*k) * (PO.overhead n (allowance n) *
        (15^(k*k) * 2^(a-k*k*4)))) ≤ 2^(n^2/4-1) := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl'
        (Nat.mul_le_mul hu (quad_saving hm)))).trans ?_
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [mul_add]
    refine (Nat.add_le_add h₀ h₁).trans ?_
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have ha : 16*((n-b)*b) ≤ 3*n^2 := by
      by_cases hb' : n ≤ 4*b
      · exact off_area he (by omega)
      · rw [mul_comm (n-b)]
        exact off_area (by omega) (by omega)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem hc : Tendsto (fun n =>
    ((∑ B : Finset (Fin n), PO.cutCost n (allowance n) B.card : ℕ) : ℝ) / normalizer n)
    atTop (nhds 0) := by
  apply negligible
  intro n hn
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
  rw [← mul_assoc, ← pow_add, ← two_mul, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun B _ => cut_bits hn
    (show B.card ≤ n by simpa using Finset.card_le_univ B))).trans ?_
  simp


/-! ## Containers -/

namespace Box
open scoped symmDiff
open Finset

abbrev E (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := Finset (E n)
variable {n : ℕ}

def pool (n : ℕ) : Graph n := univ.powersetCard 2

@[simp] theorem mem_pool {a : E n} : a ∈ pool n ↔ a.card = 2 := by
  simp [pool]

theorem pair_mem {x y : Fin n} : ({x,y} : E n) ∈ pool n ↔ x ≠ y := by
  rw [mem_pool, card_pair_eq_two_iff]

theorem pool_bound (n : ℕ) : (pool n).card ≤ n^2 := by
  let f : Fin n × Fin n → E n := fun a => {a.1,a.2}
  have hs : pool n ⊆ univ.image f := by
    intro e he
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (mem_pool.mp he)
    exact mem_image.mpr ⟨(x,y), mem_univ _, rfl⟩
  simpa [sq] using (card_le_card hs).trans card_image_le

theorem pair_eq {x y a b : Fin n} (hxy : x ≠ y) (h : ({x,y} : E n) = {a,b}) :
    x = a ∧ y = b ∨ x = b ∧ y = a := by
  have hx : x ∈ ({a,b} : E n) := h ▸ (show x ∈ ({x,y} : E n) by simp)
  have hy : y ∈ ({a,b} : E n) := h ▸ (show y ∈ ({x,y} : E n) by simp)
  simp only [mem_insert, mem_singleton] at hx hy
  grind

theorem pair_inj (x : Fin n) : Function.Injective (fun y : Fin n => ({x,y} : E n)) := by
  intro y z h
  change ({x,y} : E n) = {x,z} at h
  have hy : y ∈ ({x,z} : E n) := h ▸ (show y ∈ ({x,y} : E n) by simp)
  have hz : z ∈ ({x,y} : E n) := h.symm ▸ (show z ∈ ({x,z} : E n) by simp)
  simp only [mem_insert, mem_singleton] at hy hz
  grind

def graph (p : PO n) : Graph n :=
  (pool n).filter fun e => ∃ x y, e = {x,y} ∧ p.adj x y

theorem graph_sub (p : PO n) : graph p ⊆ pool n := filter_subset _ _

@[simp] theorem mem_graph {p : PO n} {x y : Fin n} : ({x,y} : E n) ∈ graph p ↔ p.adj x y := by
  rw [graph, mem_filter, pair_mem]
  constructor
  · rintro ⟨hne, a,b,he,h⟩
    rcases pair_eq hne he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact p.flip h
  · intro h
    exact ⟨h.elim (fun a => a.1.2) (fun a => a.1.2.symm), x,y,rfl,h⟩

theorem recover {p q : PO n} (hg : graph p = graph q) (hr : p.heights = q.heights) : p = q := by
  have hh : ∀ x, p.rank x = q.rank x := fun x => congrArg Fin.val (congrFun hr x)
  apply p.ext_arcs
  intro x y
  rw [p.arc_iff, q.arc_iff, hh, hh, ← mem_graph, ← mem_graph, hg]

def nbr (C : Graph n) (x : Fin n) : E n := univ.filter fun y => ({x,y} : E n) ∈ C

@[simp] theorem mem_nbr {C : Graph n} {x y : Fin n} : y ∈ nbr C x ↔ ({x,y} : E n) ∈ C := by
  simp [nbr]

/-- The closing edge of two incident pairs is their symmetric difference.
We include incompatibility explicitly to state the deletion invariant directly. -/
def clash (S : Graph n) (a b : E n) : Prop :=
  a ∆ b ∈ S ∧ ∀ p : PO n, a ∈ graph p → b ∈ graph p → a ∆ b ∈ graph p → False

theorem clash_comm {S : Graph n} {a b : E n} : clash S a b ↔ clash S b a := by
  unfold clash
  rw [symmDiff_comm a b]
  exact and_congr_right fun _ =>
    ⟨fun h p hb ha => h p ha hb, fun h p ha hb => h p hb ha⟩

def foes (C S : Graph n) (a : E n) := C.filter (clash S a)
def load (C S : Graph n) := ∑ a ∈ C, (foes C S a).card

@[simp] theorem mem_foes {C S : Graph n} {a b : E n} :
    b ∈ foes C S a ↔ b ∈ C ∧ clash S a b := mem_filter

theorem foes_mono {C B : Graph n} (h : B ⊆ C) (S : Graph n) (a : E n) :
    foes B S a ⊆ foes C S a := filter_subset_filter _ h

theorem count_filter {α : Type*} (T : Finset α) (P : α → Prop) [DecidablePred P] :
    (T.filter P).card = ∑ a ∈ T, if P a then 1 else 0 := by
  simpa only [Nat.cast_id] using natCast_card_filter (R := ℕ) P T

theorem load_swap (C B S : Graph n) :
    ∑ a ∈ C, (foes B S a).card = ∑ b ∈ B, (foes C S b).card := by
  simp only [foes, count_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [clash_comm]

def Limit (C S : Graph n) (D : ℕ) : Prop := ∀ a ∈ C, (foes C S a).card ≤ D

theorem Limit.shrink {C B S : Graph n} {D : ℕ} (h : Limit C S D) (hb : B ⊆ C) :
    Limit B S D := fun a ha => (card_le_card (foes_mono hb S a)).trans (h a (hb ha))

theorem load_le {C S : Graph n} {D : ℕ} (h : Limit C S D) : load C S ≤ D*C.card := by
  simpa [load, mul_comm] using sum_le_sum h

theorem load_shrink {C B S : Graph n} {D : ℕ} (h : Limit C S D) (hb : B ⊆ C) :
    load C S ≤ load B S + 2*D*(C.card-B.card) := by
  have split : ∀ X ⊆ C, (∑ a ∈ C, (foes X S a).card) ≤
      (∑ a ∈ B, (foes X S a).card) + D*(C.card-B.card) := by
    intro X hx
    rw [← sum_sdiff hb, add_comm]
    apply Nat.add_le_add_left
    have hh : ∀ a ∈ C \ B, (foes X S a).card ≤ D := fun a ha =>
      (card_le_card (foes_mono hx S a)).trans (h a (mem_sdiff.mp ha).1)
    simpa [card_sdiff_of_subset hb, mul_comm] using sum_le_sum hh
  have h₁ := split C (Subset.refl _)
  rw [load_swap B C] at h₁
  have h₂ := split B hb
  unfold load
  rw [mul_assoc, two_mul]
  omega

theorem insert_foes {C S : Graph n} {e : E n} (he : e ∉ S) (a : E n) :
    (foes C (insert e S) a).card = (foes C S a).card + (foes C {e} a).card := by
  have h : foes C (insert e S) a = foes C S a ∪ foes C {e} a := by
    ext b
    simp only [mem_foes, clash, mem_insert, mem_singleton, mem_union]
    tauto
  rw [h, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro b hb hb'
  have h₁ := (mem_foes.mp hb).2.1
  have h₂ := mem_singleton.mp (mem_foes.mp hb').2.1
  exact he (h₂ ▸ h₁)

theorem single_foe (C : Graph n) (a e : E n) : (foes C {e} a).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  exact (symmDiff_right_injective a) ((mem_singleton.mp (mem_foes.mp hb).2.1).trans
    (mem_singleton.mp (mem_foes.mp hc).2.1).symm)

theorem load_insert {C S : Graph n} {e : E n} (he : e ∉ S) :
    load C (insert e S) = load C S + load C {e} := by
  simp only [load, insert_foes he, sum_add_distrib]

end Box

namespace Box
open scoped symmDiff
open Finset
variable {n D : ℕ} {C B F S : Graph n} {e : E n}

/-- S contains the recorded tests that created conflicts. F also records
positive tests of high conflict degree. Count each conflict in both directions. -/
structure Valid (C F S : Graph n) (D : ℕ) : Prop where
  sub : C ⊆ pool n
  old : S ⊆ F
  sep : ∀ a ∈ C, a ∉ F
  lim : Limit C S D
  budget : D*D*F.card + 4*D*C.card ≤ 4*D*n^2 + load C S

theorem shrink_charge (v : Valid C F S D) (hb : B ⊆ C) :
    D*D*F.card + 4*D*B.card + 2*D*(C.card-B.card) ≤ 4*D*n^2 + load B S := by
  have hl := load_shrink v.lim hb
  have e : C.card-B.card+B.card = C.card := Nat.sub_add_cancel (card_le_card hb)
  have eh := congrArg (fun m : ℕ => 4*D*m) e
  change 4*D*(C.card-B.card+B.card) = 4*D*C.card at eh
  nlinarith only [v.budget, hl, eh]

theorem Valid.shrink (v : Valid C F S D) (hb : B ⊆ C) : Valid B F S D := by
  refine ⟨Subset.trans hb v.sub,v.old,fun a ha => v.sep a (hb ha),v.lim.shrink hb,?_⟩
  exact (Nat.le_add_right _ _).trans (shrink_charge v hb)

def Quiet (C : Graph n) (D : ℕ) : Prop :=
  ∀ e ∈ C, load (C.erase e) {e} < D*D

def Fits (C F : Graph n) (p : PO n) : Prop :=
  F ⊆ graph p ∧ graph p ⊆ F ∪ C

theorem positive (v : Valid C F S D) (h : ¬Quiet C D) :
    ∃ e ∈ C, ∃ B ⊆ C.erase e, ∃ T, Valid B (insert e F) T D ∧
      ∀ p, Fits C F p → e ∈ graph p → Fits B (insert e F) p := by
  by_cases hd : ∃ e ∈ C, D ≤ (foes C S e).card
  · obtain ⟨e,he,hd⟩ := hd
    let B := C.erase e \ foes C S e
    have hb : B ⊆ C.erase e := sdiff_subset
    have hb' := Subset.trans hb (erase_subset e C)
    have hu : D ≤ C.card-B.card := by
      have hb'' : B ⊆ C \ foes C S e := by
        intro a ha
        exact mem_sdiff.mpr ⟨hb' ha, (mem_sdiff.mp ha).2⟩
      have hw := card_le_card hb''
      have hs : foes C S e ⊆ C := filter_subset _ _
      rw [card_sdiff_of_subset hs] at hw
      have := card_le_card hs
      omega
    refine ⟨e,he,B,hb,S,⟨Subset.trans hb' v.sub,Subset.trans v.old (subset_insert _ _),
      ?_, v.lim.shrink hb', ?_⟩, ?_⟩
    · intro a ha
      exact fun hx => (mem_insert.mp hx).elim (mem_erase.mp (hb ha)).1 (v.sep a (hb' ha))
    · rw [card_insert_of_notMem (v.sep e he), Nat.mul_add, mul_one]
      have hx : D*D ≤ 2*D*(C.card-B.card) := Nat.mul_le_mul (by omega) hu
      have hh := shrink_charge v hb'
      omega
    · rintro p ⟨hf,hc⟩ hp
      refine ⟨insert_subset hp hf, ?_⟩
      intro a ha
      by_cases hae : a = e
      · exact mem_union_left _ (mem_insert.mpr (.inl hae))
      rcases mem_union.mp (hc ha) with h₁|h₁
      · exact mem_union_left _ (mem_insert_of_mem h₁)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hae,h₁⟩,?_⟩)
      intro hw
      have hc' := (mem_foes.mp hw).2
      exact hc'.2 p hp ha (hf (v.old hc'.1))
  · unfold Quiet at h
    push Not at h
    obtain ⟨e,he,hl⟩ := h
    have hb := erase_subset e C
    have hs : e ∉ S := fun hh => v.sep e he (v.old hh)
    refine ⟨e,he,C.erase e,Subset.refl _,insert e S,⟨Subset.trans hb v.sub,
      insert_subset_insert e v.old, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha
      exact fun hx => (mem_insert.mp hx).elim (mem_erase.mp ha).1 (v.sep a (hb ha))
    · intro a ha
      rw [insert_foes hs]
      have h₁ := single_foe (C.erase e) a e
      have h₂ : (foes C S a).card < D := lt_of_not_ge fun w => hd ⟨a,hb ha,w⟩
      have h₃ := card_le_card (foes_mono hb S a)
      omega
    · rw [card_insert_of_notMem (v.sep e he), Nat.mul_add, mul_one, load_insert hs]
      have h₁ := (v.shrink hb).budget
      omega
    · rintro p ⟨hf,hc⟩ hp
      refine ⟨insert_subset hp hf, ?_⟩
      intro a ha
      rcases mem_union.mp (hc ha) with h₁|h₁
      · exact mem_union_left _ (mem_insert_of_mem h₁)
      by_cases hae : a = e
      · exact mem_union_left _ (mem_insert.mpr (.inl hae))
      exact mem_union_right _ (mem_erase.mpr ⟨hae,h₁⟩)

end Box

namespace Box
open scoped symmDiff
open Finset
variable {n D : ℕ} {C F S : Graph n}

/-- Existence of a single decoder for all inputs. In a positive branch
the final record still contains the pivot. In a negative branch it cannot. -/
theorem replay (v : Valid C F S D) :
    ∃ decode : Graph n → Graph n, ∀ p, Fits C F p →
      ∃ R, F ⊆ R ∧ Fits (decode R) R p ∧ Quiet (decode R) D ∧
        ∃ T, Valid (decode R) R T D := by
  induction C using Finset.strongInductionOn generalizing F S with
  | _ C ih =>
    by_cases h : Quiet C D
    · exact ⟨fun _ => C, fun _ hp => ⟨F, Subset.refl _, hp, h, S, v⟩⟩
    obtain ⟨e,he,B,hb,T,vp,pos⟩ := positive v h
    obtain ⟨dp,hp⟩ := ih B (Finset.ssubset_of_subset_of_ssubset hb (erase_ssubset he)) vp
    obtain ⟨dn,hn⟩ := ih (C.erase e) (erase_ssubset he) (v.shrink (erase_subset e C))
    refine ⟨fun R => if e ∈ R then dp R else dn R, ?_⟩
    intro p hfit
    by_cases hm : e ∈ graph p
    · obtain ⟨R,hr,hr'⟩ := hp p (pos p hfit hm)
      refine ⟨R,Subset.trans (subset_insert _ _) hr,?_⟩
      simpa only [if_pos (hr (mem_insert_self _ _))] using hr'
    · have hneg : Fits (C.erase e) F p := by
        refine ⟨hfit.1, ?_⟩
        intro a ha
        rcases mem_union.mp (hfit.2 ha) with h₁|h₁
        · exact mem_union_left _ h₁
        exact mem_union_right _ (mem_erase.mpr ⟨fun heq => hm (heq ▸ ha), h₁⟩)
      obtain ⟨R,hr,hr'⟩ := hn p hneg
      have hnot : e ∉ R := fun a => hm (hr'.1.1 a)
      refine ⟨R,hr,?_⟩
      simpa only [if_neg hnot] using hr'

theorem initial (n D : ℕ) : Valid (pool n) ∅ ∅ D := by
  refine ⟨Subset.refl _, Subset.refl _, fun _ _ => notMem_empty _, ?_, ?_⟩
  · intro a _
    have h : foes (pool n) ∅ a = ∅ := by ext b; simp [clash]
    simp [h]
  · simp only [card_empty, mul_zero, zero_add]
    exact (Nat.mul_le_mul_left _ (pool_bound n)).trans (Nat.le_add_right _ _)

theorem record_size (v : Valid C F S D) : D*D*F.card ≤ 4*D*n^2 := by
  have hb := v.budget
  have h₁ := load_le v.lim
  have h₂ : D*C.card ≤ 4*D*C.card := Nat.mul_le_mul_right _ (by omega)
  omega

theorem closure {x y z : Fin n} (h : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    ({x,z} : E n) ∆ {y,z} = {x,y} := by
  ext a
  simp only [mem_symmDiff, mem_insert, mem_singleton]
  grind

theorem new_clash {x y z : Fin n} (h : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    clash {{x,y}} ({x,z} : E n) {y,z} := by
  unfold clash
  rw [closure h hx hy]
  refine ⟨mem_singleton_self _,?_⟩
  intro p ha hb hc
  exact p.no_triangle (mem_graph.mp hc) (mem_graph.mp hb) (p.flip (mem_graph.mp ha))

theorem common {x y : Fin n} (hc : C ⊆ pool n) (h : Quiet C D)
    (he : ({x,y} : E n) ∈ C) : (nbr C x ∩ nbr C y).card ≤ D*D := by
  let e : E n := {x,y}
  let A := C.erase e
  let I := nbr C x ∩ nbr C y
  let f := fun z : Fin n => ({x,z} : E n)
  have hxy := pair_mem.mp (hc he)
  have leg : ∀ z ∈ I, f z ∈ A ∧ ({y,z} : E n) ∈ foes A {e} (f z) := by
    intro z hz
    have hx := mem_nbr.mp (mem_inter.mp hz).1
    have hy := mem_nbr.mp (mem_inter.mp hz).2
    have hx' := pair_mem.mp (hc hx)
    have hy' := pair_mem.mp (hc hy)
    have h₁ : ({x,z} : E n) ≠ e := fun a => hy' (pair_inj x a).symm
    have h₂ : ({y,z} : E n) ≠ e := by
      intro a
      rw [show e = ({y,x} : E n) by exact pair_comm x y] at a
      exact hx' (pair_inj y a).symm
    exact ⟨mem_erase.mpr ⟨h₁,hx⟩, mem_foes.mpr
      ⟨mem_erase.mpr ⟨h₂,hy⟩, new_clash hxy hx' hy'⟩⟩
  have hsub : I.image f ⊆ A := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact (leg z hz).1
  have hpos : ∀ a ∈ I.image f, 1 ≤ (foes A {e} a).card := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact card_pos.mpr ⟨_,(leg z hz).2⟩
  have hi : (I.image f).card = I.card := card_image_of_injective _ (pair_inj x)
  have h₁ : I.card ≤ ∑ a ∈ I.image f, (foes A {e} a).card := by
    simpa only [sum_const, smul_eq_mul, mul_one, hi] using sum_le_sum hpos
  exact h₁.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans
    (h e he).le)

end Box

namespace Box
open Finset
variable {n D : ℕ} {C F : Graph n} {B : E n} {x : Fin n}

/-- Internal edges of one side, and total internal edges of a cut. -/
def inside (C : Graph n) (B : E n) : Graph n := C.filter (· ⊆ B)
def cost (C : Graph n) (B : E n) : ℕ := (inside C B).card + (inside C Bᶜ).card

@[simp] theorem mem_inside {a : E n} : a ∈ inside C B ↔ a ∈ C ∧ a ⊆ B := mem_filter

@[simp] theorem pair_sub {x y : Fin n} : ({x,y} : E n) ⊆ B ↔ x ∈ B ∧ y ∈ B := by
  simp [insert_subset_iff]

theorem edge_at {e : E n} (he : e ∈ pool n) (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_pool.mp he)
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨_,hab,rfl⟩
  · exact ⟨_,hab.symm,pair_comm _ _⟩

theorem incidence (hc : C ⊆ pool n) (x : Fin n) :
    (nbr C x).card = (C.filter fun e => x ∈ e).card := by
  refine card_bij (fun y _ => ({x,y} : E n)) ?_ ?_ ?_
  · exact fun y hy => mem_filter.mpr ⟨mem_nbr.mp hy, by simp⟩
  · exact fun _ _ _ _ h => pair_inj x h
  · intro e he
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    obtain ⟨y,_,rfl⟩ := edge_at (hc ha) hx
    exact ⟨y,mem_nbr.mpr ha,rfl⟩

theorem degree_sum (hc : C ⊆ pool n) (V : E n) :
    ∑ x ∈ V, (nbr C x).card = ∑ e ∈ C, (V ∩ e).card := by
  have h : ∀ e : E n, V ∩ e = V.filter (· ∈ e) := by
    intro e
    ext a
    simp
  simp only [incidence hc, h, count_filter]
  rw [sum_comm]

theorem edge_inequality {e : E n} (he : e ∈ pool n) (U : E n) :
    1 + (if e ⊆ Uᶜ then 1 else 0) ≤
      (if e ⊆ U then 1 else 0) + (Uᶜ ∩ e).card := by
  by_cases h : e ⊆ Uᶜ
  · rw [if_pos h, inter_eq_right.mpr h, mem_pool.mp he]
    omega
  rw [if_neg h]
  by_cases h' : e ⊆ U
  · rw [if_pos h']
    omega
  rw [if_neg h', zero_add, add_zero]
  obtain ⟨a,ha,hu⟩ := not_subset.mp h'
  exact card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_compl.mpr hu,ha⟩⟩

theorem stability_ineq (hc : C ⊆ pool n) (U : E n) :
    C.card + (inside C Uᶜ).card ≤ (inside C U).card + ∑ x ∈ Uᶜ, (nbr C x).card := by
  rw [degree_sum hc]
  unfold inside
  rw [count_filter, count_filter]
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using
    sum_le_sum (s := C) (fun e he => edge_inequality (hc he) U)

theorem inner_le (hc : C ⊆ pool n) (h : Quiet C D) (v : Fin n) :
    (inside C (nbr C v)).card ≤ n*(D*D) := by
  let U := nbr C v
  let A := inside C U
  have hA : A ⊆ pool n := Subset.trans (filter_subset _ _) hc
  have h₁ : A.card ≤ ∑ x ∈ U, (nbr A x).card := by
    rw [degree_sum hA]
    have hw : ∀ e ∈ A, 1 ≤ (U ∩ e).card := by
      intro e he
      rw [inter_eq_right.mpr (mem_inside.mp he).2, mem_pool.mp (hA he)]
      decide
    simpa using sum_le_sum hw
  have h₂ : ∀ x ∈ U, (nbr A x).card ≤ D*D := by
    intro x hx
    refine le_trans (card_le_card ?_) (common hc h (mem_nbr.mp hx))
    intro y hy
    obtain ⟨hh,hs⟩ := mem_inside.mp (mem_nbr.mp hy)
    exact mem_inter.mpr ⟨(pair_sub.mp hs).2,mem_nbr.mpr hh⟩
  refine h₁.trans ((sum_le_sum h₂).trans ?_)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by simpa using card_le_univ U)

theorem stability (hn : 0 < n) (hc : C ⊆ pool n) (hq : Quiet C D) :
    ∃ U, C.card + cost C U ≤ n^2/4 + 2*(n*(D*D)) := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => (nbr C v).card)
    ⟨⟨0,hn⟩,mem_univ _⟩
  let U := nbr C v
  have hd : (∑ x ∈ Uᶜ, (nbr C x).card) ≤ n^2/4 := by
    refine (sum_le_sum (fun x _ => hv x (mem_univ x))).trans ?_
    rw [sum_const, smul_eq_mul]
    have hsum : Uᶜ.card + U.card = n := by
      simp
    have ha := area hsum
    change Uᶜ.card * U.card ≤ n^2/4
    omega
  have h₁ := stability_ineq hc U
  have h₂ : (inside C U).card ≤ n*(D*D) := inner_le hc hq v
  exact ⟨U,by unfold cost; omega⟩

end Box

namespace Box
open Finset
variable {n : ℕ} {C F : Graph n} {B : E n} {x : Fin n}

theorem inside_insert (hc : C ⊆ pool n) (hx : x ∉ B) :
    (inside C (insert x B)).card = (inside C B).card + (nbr C x ∩ B).card := by
  let f := fun y : Fin n => ({x,y} : E n)
  have h : inside C (insert x B) = inside C B ∪ (nbr C x ∩ B).image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,hs⟩ := mem_inside.mp ha
      by_cases he : x ∈ a
      · obtain ⟨y,hy,rfl⟩ := edge_at (hc ha) he
        have hy' := (pair_sub.mp hs).2
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_inter.mpr ⟨mem_nbr.mpr ha,
          (mem_insert.mp hy').resolve_left hy.symm⟩,rfl⟩)
      · exact mem_union_left _ (mem_inside.mpr ⟨ha, fun b hb =>
          (mem_insert.mp (hs hb)).resolve_left (fun e => he (e ▸ hb))⟩)
    · intro ha
      rcases mem_union.mp ha with h₁|h₁
      · obtain ⟨ha,hs⟩ := mem_inside.mp h₁
        exact mem_inside.mpr ⟨ha,Subset.trans hs (subset_insert _ _)⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h₁
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
        exact mem_inside.mpr ⟨mem_nbr.mp h₁,pair_sub.mpr
          ⟨mem_insert_self _ _,mem_insert_of_mem h₂⟩⟩
  have hd : Disjoint (inside C B) ((nbr C x ∩ B).image f) := by
    apply disjoint_left.mpr
    intro a ha hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    exact hx ((mem_inside.mp ha).2 (by simp [f]))
  rw [h, card_union_of_disjoint hd, card_image_of_injective _ (pair_inj x)]

theorem cut_compl (C : Graph n) (B : E n) : cost C Bᶜ = cost C B := by
  rw [cost, compl_compl, cost, add_comm]

theorem min_cut (hc : C ⊆ pool n) (h : ∀ U, cost C B ≤ cost C U) (hx : x ∈ B) :
    (nbr C x ∩ B).card ≤ (nbr C x ∩ Bᶜ).card := by
  have h₁ := inside_insert hc (notMem_erase x B)
  rw [insert_erase hx] at h₁
  have h₂ := inside_insert hc (show x ∉ Bᶜ by simpa using hx)
  have h₃ := h (B.erase x)
  have he : nbr C x ∩ B.erase x = nbr C x ∩ B := by
    ext y
    simp only [mem_inter,mem_erase]
    have hne : y ∈ nbr C x → y ≠ x := fun hy => (pair_mem.mp (hc (mem_nbr.mp hy))).symm
    tauto
  rw [he] at h₁
  rw [cost, cost, compl_erase] at h₃
  omega

theorem internal_le (p : PO n) (B : E n) : (p.internal B).card ≤ cost (graph p) B := by
  refine le_trans ?_ (card_union_le (inside (graph p) B) (inside (graph p) Bᶜ))
  refine card_le_card_of_injOn (fun a : Fin n × Fin n => ({a.1,a.2} : E n)) ?_ ?_
  · rintro ⟨x,y⟩ ha
    obtain ⟨_,hs,har⟩ := mem_filter.mp ha
    change x ∈ B ↔ y ∈ B at hs
    have he : ({x,y} : E n) ∈ graph p := mem_graph.mpr (.inl har)
    by_cases hx : x ∈ B
    · exact mem_union_left _ (mem_inside.mpr ⟨he,pair_sub.mpr ⟨hx,hs.mp hx⟩⟩)
    · exact mem_union_right _ (mem_inside.mpr ⟨he,pair_sub.mpr
        ⟨mem_compl.mpr hx,mem_compl.mpr (mt hs.mpr hx)⟩⟩)
  · rintro ⟨x,y⟩ ha ⟨a,b⟩ hb he
    have hxy : p.arc x y := (mem_filter.mp ha).2.2
    have hab : p.arc a b := (mem_filter.mp hb).2.2
    rcases pair_eq hxy.1.2 he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact (p.asym hxy.1 hab.1.1).elim

theorem nb_nbr (p : PO n) (B : E n) (x : Fin n) : p.nb B x = nbr (graph p) x ∩ B := by
  ext y
  simp [and_comm]

theorem crossing {p : PO n} (hs : ¬p.Sparse (n/32)) (h : ∀ U, cost (graph p) B ≤ cost (graph p) U)
    (hx : x ∈ B) : n < 64*(p.nb Bᶜ x).card := by
  have h₁ := min_cut (graph_sub p) h hx
  have h₂ : n/32 < (p.nb univ x).card := lt_of_not_ge fun a => hs ⟨x,a⟩
  rw [nb_nbr,inter_univ] at h₂
  rw [nb_nbr]
  have h₃ := card_union_le (nbr (graph p) x ∩ B) (nbr (graph p) x ∩ Bᶜ)
  rw [← inter_union_distrib_left, union_compl, inter_univ] at h₃
  omega

theorem near_of_cost {p : PO n} {d : ℕ} (hs : ¬p.Sparse (n/32))
    (h : cost (graph p) B ≤ d) : ∃ U, p.Near U d := by
  obtain ⟨U,_,hu⟩ := exists_min_image univ (cost (graph p)) ⟨B,mem_univ _⟩
  have hm : ∀ A, cost (graph p) U ≤ cost (graph p) A := fun A => hu A (mem_univ _)
  refine ⟨U,(internal_le _ _).trans ((hm B).trans h),?_,fun _ => crossing hs hm⟩
  intro x hx
  have hh := crossing hs (B := Uᶜ) (by rw [cut_compl]; exact hm) hx
  rwa [compl_compl] at hh

theorem transfer {p : PO n} (h : Fits C F p) (U : E n) :
    cost (graph p) U ≤ cost C U + 2*F.card := by
  have aux (A : E n) : (inside (graph p) A).card ≤ F.card + (inside C A).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro a ha
    obtain ⟨hp,hs⟩ := mem_inside.mp ha
    rcases mem_union.mp (h.2 hp) with hf|hc
    · exact mem_union_left _ hf
    · exact mem_union_right _ (mem_inside.mpr ⟨hc,hs⟩)
  unfold cost
  have h₁ := aux U
  have h₂ := aux Uᶜ
  omega

end Box

namespace Box
open Finset
variable {n : ℕ} {C F S : Graph n}

theorem fits_count (C F : Graph n) :
    Nat.card {p // Fits C F p} ≤ (n+1)^n * 2^C.card := by
  let U := (Fin n → Fin (n+1)) × ↥C.powerset
  have hu : Nat.card U = (n+1)^n * 2^C.card := by
    unfold U
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_eq_finsetCard,
      card_powerset]
  rw [← hu]
  refine count_by_codes (fun p (c : U) => p.heights = c.1 ∧ graph p = F ∪ c.2.val) ?_ ?_
  · intro p hp
    refine ⟨⟨p.heights, graph p ∩ C, mem_powerset.mpr inter_subset_right⟩,rfl,?_⟩
    apply Subset.antisymm
    · intro a ha
      rcases mem_union.mp (hp.2 ha) with hf|hc
      · exact mem_union_left _ hf
      · exact mem_union_right _ (mem_inter.mpr ⟨ha,hc⟩)
    · exact union_subset hp.1 inter_subset_left
  · rintro p q c ⟨hp,h⟩ ⟨hq,k⟩
    exact recover (h.trans k.symm) (hp.trans hq.symm)

/-- Conflict threshold 2^66. This leaves room for the two directions
in the charging argument, even with integral rounding. -/
def level : ℕ := 73786976294838206464
def cap (n : ℕ) := n^2 / 18446744073709551616

theorem cap_bound (v : Valid C F S level) : F.card ≤ cap n := by
  have h := record_size v
  unfold level at h
  unfold cap
  omega

theorem level_bound (hn : largeN ≤ n) : n*(level*level) ≤ reserve n := by
  unfold largeN at hn
  have h : 18014398509481984*(level*level) ≤ n := by unfold level; omega
  have hh := Nat.mul_le_mul_left n h
  rw [mul_left_comm] at hh
  unfold reserve
  rw [sq]
  omega

theorem small_of_far {p : PO n} (hn : largeN ≤ n) (hs : ¬p.Sparse (n/32))
    (hfar : ¬∃ B, p.Near B (allowance n)) (v : Valid C F S level)
    (hq : Quiet C level) (hf : Fits C F p) : C.card + 3*reserve n ≤ quarter n := by
  have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < largeN) hn
  obtain ⟨U,hU⟩ := stability hpos v.sub hq
  have ht := transfer hf U
  have hl := level_bound hn
  have hk := cap_bound v
  have hw : allowance n < cost (graph p) U := lt_of_not_ge fun h =>
    hfar (near_of_cost hs h)
  unfold allowance at hw
  rw [show (2:ℕ)^48 = 281474976710656 by decide] at hw
  unfold cap at hk
  unfold reserve quarter at *
  omega

abbrev Tape (n : ℕ) := ↥(thin ↥(pool n) (cap n))

def unpack (R : Tape n) : Graph n :=
  R.val.map (Function.Embedding.subtype (· ∈ pool n))

theorem pack (h : F ⊆ pool n) (hk : F.card ≤ cap n) : ∃ R : Tape n, unpack R = F := by
  have h₁ : (F.subtype (· ∈ pool n)).card ≤ cap n := by
    rw [card_subtype]
    exact (card_filter_le _ _).trans hk
  exact ⟨⟨_,mem_thin.mpr h₁⟩, subtype_map_of_mem (fun _ ha => h ha)⟩

theorem tape_bound (hn : largeN ≤ n) : Fintype.card (Tape n) ≤ 2^(reserve n) := by
  have h := thin_bits ↥(pool n) 64 9223372036854775808 (cap n) (n^2/9223372036854775808+1) (by decide)
    (by rw [Fintype.card_coe]; have := pool_bound n; omega)
  unfold Tape
  rw [Fintype.card_coe]
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  have hh := reserve_large hn
  unfold largeN at hn
  unfold reserve cap at *
  omega

theorem short_count (C F : Graph n) :
    Nat.card {p // Fits C F p ∧ C.card + 3*reserve n ≤ quarter n} ≤
      (n+1)^n * 2^(quarter n - 3*reserve n) := by
  by_cases h : C.card + 3*reserve n ≤ quarter n
  · refine (count_mono (Q := Fits C F) (fun _ hp => hp.1)).trans ((fits_count C F).trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · let _ : IsEmpty {p // Fits C F p ∧ C.card + 3*reserve n ≤ quarter n} :=
      ⟨fun r => h r.property.2⟩
    simp

theorem far_count (n : ℕ) (hn : largeN ≤ n) : 2^n * far n (allowance n) ≤ 2^(quarter n) := by
  obtain ⟨decode,hd⟩ := replay (initial n level)
  let Q := fun (R : Tape n) (p : PO n) =>
    Fits (decode (unpack R)) (unpack R) p ∧
      (decode (unpack R)).card + 3*reserve n ≤ quarter n
  have hc : far n (allowance n) ≤ ∑ R, Nat.card {p // Q R p} := by
    apply count_cover
    rintro p ⟨hs,hfar⟩
    have hf : Fits (pool n) ∅ p := by
      exact ⟨empty_subset _,by rw [empty_union]; exact graph_sub p⟩
    obtain ⟨F,_,hp,hq,S,v⟩ := hd p hf
    obtain ⟨R,hr⟩ := pack (Subset.trans hp.1 (graph_sub p)) (cap_bound v)
    refine ⟨R,?_⟩
    unfold Q
    rw [hr]
    exact ⟨hp,small_of_far hn hs hfar v hq hp⟩
  have hb : far n (allowance n) ≤
      Fintype.card (Tape n) * ((n+1)^n * 2^(quarter n - 3*reserve n)) := by
    refine hc.trans ((sum_le_sum (fun R _ => short_count (decode (unpack R)) (unpack R))).trans ?_)
    rw [sum_const, smul_eq_mul, card_univ]
  refine (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul (tape_bound hn)
    (Nat.mul_le_mul_right _ (labels hn))))).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hr := reserve_large hn
  unfold reserve quarter at *
  omega

end Box

theorem hf : Tendsto (fun n => (far n (allowance n) : ℝ) / normalizer n)
    atTop (nhds 0) := negligible _ Box.far_count

theorem h2_final
    (h1 : Tendsto (fun n => (Nat.card (Im n) : ℝ) / normalizer n) atTop (nhds 1)) :
    Tendsto (fun n => (partialOrderCount n : ℝ) / normalizer n) atTop (nhds 1) :=
  h2_of_containers h1 hf hc

end
end KR

theorem OMA.solution : type_of% @OMA.S_mo_491212.main :=
  OMA.R_mo_491212_R1.main OMA.rigidity491212 (KR.h2_final OMA.rigidity491212)
