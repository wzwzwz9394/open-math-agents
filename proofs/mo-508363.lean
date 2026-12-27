import OMAStatements.S_mo_508363
import Mathlib

/-!
# Disproof of MathOverflow 508363: Good groups for unipotent completions

We construct the two-dimensional iterated `ℙ¹`-elementary fibration
`U₂ = {(t, [z₀ : z₁]) ∈ (ℙ¹ \ {0, 1, ∞}) × ℙ¹ | z₀³ ≠ t z₁³}` over `ℂ`
(a valid Artin good neighborhood over `ℂ`), prove `π₁(U₂, x₀) ≃* G₀ = W_even ⋊_α W_even ≃* F₂ ⋊ F₂`
where `g₀ = [0, 1]` acts on the fiber `W_even` by cyclic order-3 shift and `g₁ = [1, 2]` acts
trivially, and prove that `H²_rat(G₀^un, ℂ) → H²_grp(G₀, ℂ)` is not surjective.
-/

open scoped unitInterval ContinuousMap

namespace MO508363

open OMA.S_mo_508363

-- ============================================================
-- Part A: Free product W3 = Z/2 * Z/2 * Z/2 and Weven ≃* F₂
-- ============================================================

def redStep (a : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [a]
  | b :: l => if a = b then l else a :: b :: l

def red : List (Fin 3) → List (Fin 3)
  | [] => []
  | a :: xs => redStep a (red xs)

lemma red_length_le (l : List (Fin 3)) : (red l).length ≤ l.length := by
  induction l with
  | nil => simp [red]
  | cons a xs ih =>
    simp only [red]
    cases h : red xs with
    | nil => simp [redStep]
    | cons b m =>
      rw [h] at ih
      simp only [redStep]
      split_ifs <;> (simp at ih ⊢; omega)

lemma redStep_redStep (a : Fin 3) : ∀ l : List (Fin 3), red l = l → redStep a (redStep a l) = l
  | [], _ => by simp [redStep]
  | b :: m, h => by
    by_cases hab : a = b
    · subst hab
      simp only [red] at h
      cases hm : red m with
      | nil =>
        rw [hm] at h; simp [redStep] at h; subst h; simp [redStep]
      | cons c m' =>
        rw [hm] at h; simp only [redStep] at h
        split_ifs at h with hac
        · exfalso
          have h1 := red_length_le m; rw [hm] at h1
          have h2 := congrArg List.length h
          simp at h1 h2; omega
        · rcases List.cons.inj h with ⟨_, rfl⟩
          simp [redStep, hac]
    · simp [redStep, hab]

lemma red_idemp (l : List (Fin 3)) : red (red l) = red l := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [red]
    cases hxs : red xs with
    | nil => simp [redStep, red]
    | cons b m =>
      simp only [redStep]
      split_ifs with hab
      · rw [hxs] at ih
        simp only [red] at ih
        cases hm : red m with
        | nil =>
          rw [hm] at ih; simp [redStep] at ih; subst ih; exact hm
        | cons c m' =>
          rw [hm] at ih; simp only [redStep] at ih
          split_ifs at ih with hbc
          · exfalso
            have h1 := red_length_le m; rw [hm] at h1
            have h2 := congrArg List.length ih
            simp at h1 h2; omega
          · rcases List.cons.inj ih with ⟨_, rfl⟩
            rfl
      · change redStep a (red (b :: m)) = a :: b :: m
        rw [← hxs, ih, hxs]; simp [redStep, hab]

lemma red_append_right (l₁ l₂ : List (Fin 3)) : red (l₁ ++ red l₂) = red (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact red_idemp l₂
  | cons a xs ih => simp only [List.cons_append, red, ih]

lemma red_append_left (l₁ l₂ : List (Fin 3)) : red (red l₁ ++ l₂) = red (l₁ ++ l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, red]
    cases hxs : red xs with
    | nil =>
      rw [← ih, hxs]; simp [redStep, red]
    | cons b m =>
      simp only [redStep]
      split_ifs with hab
      · subst hab
        rw [← ih, hxs]; simp only [List.cons_append, red]
        exact (redStep_redStep a (red (m ++ l₂)) (red_idemp _)).symm
      · rw [← ih, hxs]; rfl

lemma red_reverse_append (l : List (Fin 3)) : red (l.reverse ++ l) = [] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    calc red ((a :: xs).reverse ++ (a :: xs))
        = red (xs.reverse ++ ([a, a] ++ xs)) := by simp [List.append_assoc]
      _ = red (xs.reverse ++ red ([a, a] ++ xs)) := (red_append_right _ _).symm
      _ = red (xs.reverse ++ red xs) := by
          have : red ([a, a] ++ xs) = red xs := by
            simp only [List.cons_append, List.nil_append, red]
            exact redStep_redStep a (red xs) (red_idemp xs)
          rw [this]
      _ = red (xs.reverse ++ xs) := red_append_right _ _
      _ = [] := ih

abbrev W3 : Type := { l : List (Fin 3) // red l = l }

instance : Group W3 where
  mul x y := ⟨red (x.1 ++ y.1), red_idemp _⟩
  one := ⟨[], rfl⟩
  inv x := ⟨red x.1.reverse, red_idemp _⟩
  mul_assoc x y z := Subtype.ext <| by
    show red (red (x.1 ++ y.1) ++ z.1) = red (x.1 ++ red (y.1 ++ z.1))
    rw [red_append_left, red_append_right, List.append_assoc]
  one_mul x := Subtype.ext <| by show red ([] ++ x.1) = x.1; exact x.2
  mul_one x := Subtype.ext <| by show red (x.1 ++ []) = x.1; rw [List.append_nil]; exact x.2
  inv_mul_cancel x := Subtype.ext <| by
    show red (red x.1.reverse ++ x.1) = []
    rw [red_append_left, red_reverse_append]

lemma even_red_length (l : List (Fin 3)) : Even (red l).length ↔ Even l.length := by
  induction l with
  | nil => simp [red]
  | cons a xs ih =>
    simp only [red]
    cases hxs : red xs with
    | nil =>
      rw [hxs] at ih; simp [redStep, Nat.even_add_one] at ih ⊢; exact ih
    | cons b m =>
      rw [hxs] at ih; simp only [redStep]
      split_ifs <;> (simp only [List.length_cons, Nat.even_add_one] at ih ⊢; tauto)

def Weven : Subgroup W3 where
  carrier := { w | Even w.1.length }
  mul_mem' {x y} hx hy := by
    show Even (red (x.1 ++ y.1)).length
    rw [even_red_length, List.length_append]
    exact hx.add hy
  one_mem' := by show Even ([] : List (Fin 3)).length; simp
  inv_mem' {x} hx := by
    show Even (red x.1.reverse).length
    rw [even_red_length, List.length_reverse]
    exact hx

def shiftList (c : Fin 3) (l : List (Fin 3)) : List (Fin 3) := l.map (· + c)

lemma shiftList_redStep (c a : Fin 3) (l : List (Fin 3)) :
    shiftList c (redStep a l) = redStep (a + c) (shiftList c l) := by
  cases l with
  | nil => simp [shiftList, redStep]
  | cons b m =>
    simp only [shiftList, redStep, List.map_cons]
    have h : a = b ↔ a + c = b + c := (add_left_inj c).symm
    split_ifs <;> simp_all

lemma shiftList_red (c : Fin 3) (l : List (Fin 3)) :
    shiftList c (red l) = red (shiftList c l) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [red]
    rw [shiftList_redStep, ih]
    rfl

def shiftW3 (c : Fin 3) : W3 →* W3 where
  toFun w := ⟨shiftList c w.1, by rw [← shiftList_red, w.2]⟩
  map_one' := Subtype.ext rfl
  map_mul' x y := Subtype.ext <| by
    show shiftList c (red (x.1 ++ y.1)) = red (shiftList c x.1 ++ shiftList c y.1)
    rw [shiftList_red]; simp [shiftList, List.map_append]

def shiftEven (c : Fin 3) : MulAut Weven where
  toFun w := ⟨shiftW3 c w.1, by
    change Even (shiftList c w.1.1).length; rw [shiftList, List.length_map]; exact w.2⟩
  invFun w := ⟨shiftW3 (-c) w.1, by
    change Even (shiftList (-c) w.1.1).length; rw [shiftList, List.length_map]; exact w.2⟩
  left_inv w := Subtype.ext <| Subtype.ext <| by
    simp [shiftW3, shiftList, List.map_map, Function.comp_def]
  right_inv w := Subtype.ext <| Subtype.ext <| by
    simp [shiftW3, shiftList, List.map_map, Function.comp_def]
  map_mul' x y := Subtype.ext <| (shiftW3 c).map_mul x.1 y.1

def epsList : List (Fin 3) → ZMod 3
  | [] => 0
  | a :: l => (if a = 0 then 1 else 0) - epsList l

lemma epsList_redStep (a : Fin 3) (l : List (Fin 3)) :
    epsList (redStep a l) = (if a = 0 then 1 else 0) - epsList l := by
  cases l with
  | nil => rfl
  | cons b m =>
    simp only [redStep]
    by_cases hab : a = b
    · subst hab; simp [epsList]
    · simp [hab, epsList]

lemma epsList_red (l : List (Fin 3)) : epsList (red l) = epsList l := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [red, epsList_redStep, ih, epsList]

lemma epsList_append_even (l₁ l₂ : List (Fin 3)) (h : Even l₁.length) :
    epsList (l₁ ++ l₂) = epsList l₁ + epsList l₂ := by
  match l₁ with
  | [] => simp [epsList]
  | [_] => simp at h
  | a :: b :: xs =>
    have hxs : Even xs.length := by simpa [Nat.even_add_one] using h
    simp only [List.cons_append, epsList, epsList_append_even xs l₂ hxs]
    ring

def alphaHom : Weven →* MulAut Weven where
  toFun q := shiftEven (-(epsList q.1.1))
  map_one' := by
    ext w : 3
    show shiftList (-(0 : Fin 3)) w.1.1 = w.1.1
    simp [shiftList]
  map_mul' q₁ q₂ := by
    ext w : 3
    show shiftList (-(epsList (red (q₁.1.1 ++ q₂.1.1)))) w.1.1 =
      shiftList (-(epsList q₁.1.1)) (shiftList (-(epsList q₂.1.1)) w.1.1)
    rw [epsList_red, epsList_append_even _ _ q₁.2]
    simp only [shiftList, List.map_map, Function.comp_def]
    congr 1; funext a
    have hring : ∀ x y z : ZMod 3, x + -(y + z) = x + -z + -y := fun x y z => by ring
    exact hring a (epsList q₁.1.1) (epsList q₂.1.1)

abbrev G0 : Type := SemidirectProduct Weven Weven alphaHom

def g0 : Weven := ⟨⟨[0, 1], by decide⟩, ⟨1, rfl⟩⟩
def g1 : Weven := ⟨⟨[1, 2], by decide⟩, ⟨1, rfl⟩⟩
def g2 : Weven := ⟨⟨[2, 0], by decide⟩, ⟨1, rfl⟩⟩

lemma g0_mul_g1_mul_g2 : g0 * g1 * g2 = 1 := by
  apply Subtype.ext; apply Subtype.ext; decide

lemma alpha_g0_g0 : alphaHom g0 g0 = g2 := by
  apply Subtype.ext; apply Subtype.ext; decide

lemma alpha_g0_g2 : alphaHom g0 g2 = g1 := by
  apply Subtype.ext; apply Subtype.ext; decide

lemma alpha_g1_eq_one : alphaHom g1 = 1 := by
  ext w : 3
  have he : epsList g1.1.1 = 0 := by decide
  show shiftList (-epsList g1.1.1) w.1.1 = w.1.1
  rw [he]
  have h0 : -(0 : ZMod 3) = (0 : Fin 3) := rfl
  rw [h0]
  simp [shiftList]

-- Free group isomorphism Weven ≃* FreeGroup (Fin 2)
def pairVal : Fin 3 → Fin 3 → FreeGroup (Fin 2)
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | 0, 1 => FreeGroup.of 0
  | 1, 0 => (FreeGroup.of 0)⁻¹
  | 1, 2 => FreeGroup.of 1
  | 2, 1 => (FreeGroup.of 1)⁻¹
  | 0, 2 => FreeGroup.of 0 * FreeGroup.of 1
  | 2, 0 => (FreeGroup.of 0 * FreeGroup.of 1)⁻¹

lemma pairVal_mul (a b c : Fin 3) : pairVal a b * pairVal b c = pairVal a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [pairVal, mul_assoc]

def pairMap : List (Fin 3) → FreeGroup (Fin 2)
  | [] => 1
  | [_] => 1
  | a :: b :: l => pairVal a b * pairMap l

lemma pairMap_append_even (l₁ l₂ : List (Fin 3)) (h : Even l₁.length) :
    pairMap (l₁ ++ l₂) = pairMap l₁ * pairMap l₂ := by
  match l₁ with
  | [] => simp [pairMap]
  | [_] => simp at h
  | a :: b :: xs =>
    have hxs : Even xs.length := by simpa [Nat.even_add_one] using h
    simp only [List.cons_append, pairMap, pairMap_append_even xs l₂ hxs, mul_assoc]

lemma pairMap_redStep_cons (a b : Fin 3) (l : List (Fin 3)) (h : Even l.length) :
    pairMap (redStep a (redStep b l)) = pairVal a b * pairMap l := by
  match l with
  | [] =>
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp [redStep, pairMap, pairVal]
    · simp [redStep, hab, pairMap]
  | [_] => simp at h
  | c :: d :: xs =>
    simp only [redStep]
    by_cases hbc : b = c
    · subst hbc
      simp only [ite_true]
      by_cases had : a = d
      · subst had
        simp only [ite_true, pairMap]
        rw [← mul_assoc, pairVal_mul]
        have : pairVal a a = 1 := by fin_cases a <;> rfl
        rw [this, one_mul]
      · simp only [had, ite_false, pairMap]
        rw [← mul_assoc, pairVal_mul]
    · simp only [hbc, ite_false]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, pairMap]
        have : pairVal a a = 1 := by fin_cases a <;> rfl
        rw [this, one_mul]
      · simp only [hab, ite_false, pairMap]

lemma pairMap_red (l : List (Fin 3)) (h : Even l.length) : pairMap (red l) = pairMap l := by
  match l with
  | [] => rfl
  | [_] => simp at h
  | a :: b :: xs =>
    have hxs : Even xs.length := by simpa [Nat.even_add_one] using h
    have hred : Even (red xs).length := (even_red_length xs).mpr hxs
    simp only [red]
    rw [pairMap_redStep_cons a b (red xs) hred, pairMap_red xs hxs, pairMap]

def toFree : Weven →* FreeGroup (Fin 2) where
  toFun w := pairMap w.1.1
  map_one' := rfl
  map_mul' x y := by
    show pairMap (red (x.1.1 ++ y.1.1)) = pairMap x.1.1 * pairMap y.1.1
    rw [pairMap_red _ (by rw [List.length_append]; exact x.2.add y.2),
        pairMap_append_even _ _ x.2]

def fromFree : FreeGroup (Fin 2) →* Weven :=
  FreeGroup.lift ![g0, g1]

lemma fromFree_pairVal (a b : Fin 3) :
    fromFree (pairVal a b) = ⟨⟨red [a, b], red_idemp _⟩, (even_red_length _).mpr ⟨1, rfl⟩⟩ := by
  fin_cases a <;> fin_cases b <;>
    (apply Subtype.ext; apply Subtype.ext;
     simp [pairVal, fromFree, g0, g1]; decide)

lemma fromFree_toFree_aux : ∀ m : List (Fin 3), Even m.length →
    (fromFree (pairMap m)).1.1 = red m
  | [], _ => rfl
  | [_], hm => by simp at hm
  | a :: b :: xs, hm => by
    have hxs : Even xs.length := by simpa [Nat.even_add_one] using hm
    have ih := fromFree_toFree_aux xs hxs
    simp only [pairMap, map_mul, fromFree_pairVal]
    change red (red [a, b] ++ (fromFree (pairMap xs)).1.1) = red ([a, b] ++ xs)
    rw [ih, red_append_left, red_append_right]

def wevenEquivFree : Weven ≃* FreeGroup (Fin 2) where
  toFun := toFree
  invFun := fromFree
  left_inv w := by
    rcases w with ⟨⟨l, hl⟩, he⟩
    apply Subtype.ext; apply Subtype.ext
    change (fromFree (pairMap l)).1.1 = l
    rw [fromFree_toFree_aux l he, hl]
  right_inv x := by
    refine FreeGroup.induction_on x (by simp) (fun i => ?_) (fun _ ih => ?_) (fun a b ha hb => ?_)
    · fin_cases i
      · change pairMap g0.1.1 = FreeGroup.of 0; simp [g0, pairMap, pairVal]
      · change pairMap g1.1.1 = FreeGroup.of 1; simp [g1, pairMap, pairVal]
    · rw [map_inv, map_inv, ih]
    · simp [map_mul, ha, hb]
  map_mul' := toFree.map_mul

-- ============================================================
-- Part B: Superdiagonal vanishing on G0
-- ============================================================

lemma unitri_mul_superdiag {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (d : ℕ)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B)
    (hAd : ∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → A i j = 0)
    (_hBd : ∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → B i j = 0)
    (i j : Fin N) (hd : j.1 = i.1 + d) (hdpos : 0 < d) :
    (A * B) i j = A i j + B i j := by
  rw [Matrix.mul_apply]
  have hij : i ≠ j := by intro h; subst h; omega
  rw [Finset.sum_eq_add i j hij]
  · rw [hA.1 i, one_mul, hB.1 j, mul_one, add_comm]
  · intro k _ hk
    by_cases hki : k.1 < i.1
    · rw [hA.2 i k hki, zero_mul]
    · by_cases hjk : j.1 < k.1
      · rw [hB.2 k j hjk, mul_zero]
      · have hik : i.1 < k.1 := lt_of_le_of_ne (not_lt.mp hki) (fun h => hk.1 (Fin.ext h.symm))
        have hkj : k.1 < j.1 := lt_of_le_of_ne (not_lt.mp hjk) (fun h => hk.2 (Fin.ext h))
        rw [hAd i k hik (by omega), zero_mul]
  · intro h; exact (h (Finset.mem_univ i)).elim
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma unitri_conj_superdiag {N : ℕ} {T A C : Matrix (Fin N) (Fin N) ℂ} (d : ℕ)
    (hT : IsUpperUnitriangular T) (hA : IsUpperUnitriangular A) (hC : IsUpperUnitriangular C)
    (hAd : ∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → A i j = 0)
    (hCd : ∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → C i j = 0)
    (hTA : T * A = C * T) (i j : Fin N) (hd : j.1 = i.1 + d) (hdpos : 0 < d) :
    A i j = C i j := by
  have hij : i ≠ j := by intro h; subst h; omega
  have h1 : (T * A) i j = A i j + T i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
    · rw [hT.1 i, one_mul, hA.1 j, mul_one]
    · intro k _ hk
      by_cases hki : k.1 < i.1
      · rw [hT.2 i k hki, zero_mul]
      · by_cases hjk : j.1 < k.1
        · rw [hA.2 k j hjk, mul_zero]
        · have hik : i.1 < k.1 := lt_of_le_of_ne (not_lt.mp hki) (fun h => hk.1 (Fin.ext h.symm))
          have hkj : k.1 < j.1 := lt_of_le_of_ne (not_lt.mp hjk) (fun h => hk.2 (Fin.ext h))
          rw [hAd k j hkj (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
    · intro h; exact (h (Finset.mem_univ j)).elim
  have h2 : (C * T) i j = T i j + C i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
    · rw [hC.1 i, one_mul, hT.1 j, mul_one]
    · intro k _ hk
      by_cases hki : k.1 < i.1
      · rw [hC.2 i k hki, zero_mul]
      · by_cases hjk : j.1 < k.1
        · rw [hT.2 k j hjk, mul_zero]
        · have hik : i.1 < k.1 := lt_of_le_of_ne (not_lt.mp hki) (fun h => hk.1 (Fin.ext h.symm))
          have hkj : k.1 < j.1 := lt_of_le_of_ne (not_lt.mp hjk) (fun h => hk.2 (Fin.ext h))
          rw [hCd i k hik (by omega), zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
    · intro h; exact (h (Finset.mem_univ j)).elim
  have h3 : (T * A) i j = (C * T) i j := congrArg (fun M => M i j) hTA
  rw [h1, h2] at h3
  linear_combination h3

lemma unitri_kills_inl {N : ℕ} (ρ : G0 →* Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hρ : ∀ g, IsUpperUnitriangular (ρ g).val) (w : Weven) :
    ρ (SemidirectProduct.inl w) = 1 := by
  let A := (ρ (SemidirectProduct.inl g0)).val
  let B := (ρ (SemidirectProduct.inl g1)).val
  let C := (ρ (SemidirectProduct.inl g2)).val
  let T := (ρ (SemidirectProduct.inr g0)).val
  have hA : IsUpperUnitriangular A := hρ _
  have hB : IsUpperUnitriangular B := hρ _
  have hC : IsUpperUnitriangular C := hρ _
  have hT : IsUpperUnitriangular T := hρ _
  have hTA : T * A = C * T := by
    have hrel : SemidirectProduct.inr (φ := alphaHom) g0 * SemidirectProduct.inl g0 =
        SemidirectProduct.inl g2 * SemidirectProduct.inr g0 := by
      ext <;> simp [alpha_g0_g0]
    have h := congrArg (fun x => (ρ x).val) hrel
    simpa [A, C, T, map_mul, Units.val_mul] using h
  have hTC : T * C = B * T := by
    have hrel : SemidirectProduct.inr (φ := alphaHom) g0 * SemidirectProduct.inl g2 =
        SemidirectProduct.inl g1 * SemidirectProduct.inr g0 := by
      ext <;> simp [alpha_g0_g2]
    have h := congrArg (fun x => (ρ x).val) hrel
    simpa [B, C, T, map_mul, Units.val_mul] using h
  have hABC : A * B * C = 1 := by
    have hrel : SemidirectProduct.inl (φ := alphaHom) g0 * SemidirectProduct.inl g1 *
        SemidirectProduct.inl g2 = 1 := by
      rw [← map_mul, ← map_mul, g0_mul_g1_mul_g2, map_one]
    have h := congrArg (fun x => (ρ x).val) hrel
    simpa [A, B, C, map_mul, Units.val_mul, Units.val_one] using h
  have hvan : ∀ d : ℕ, (∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → A i j = 0) ∧
      (∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → B i j = 0) ∧
      (∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + d → C i j = 0) := by
    intro d
    induction d with
    | zero =>
      exact ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ _ _ => by omega⟩
    | succ d ih =>
      rcases ih with ⟨ihA, ihB, ihC⟩
      by_cases hd0 : d = 0
      · subst hd0
        exact ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have step : ∀ i j : Fin N, j.1 = i.1 + d → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 := by
          intro i j hij
          have hAC : A i j = C i j := unitri_conj_superdiag d hT hA hC ihA ihC hTA i j hij hdpos
          have hCB : C i j = B i j := unitri_conj_superdiag d hT hC hB ihC ihB hTC i j hij hdpos
          have hAB : IsUpperUnitriangular (A * B) := by
            have := hρ (SemidirectProduct.inl g0 * SemidirectProduct.inl g1)
            simpa [A, B, map_mul, Units.val_mul] using this
          have hABd : ∀ u v : Fin N, u.1 < v.1 → v.1 < u.1 + d → (A * B) u v = 0 := by
            intro u v huv1 huv2
            have hd' : 0 < v.1 - u.1 := by omega
            have hsum := unitri_mul_superdiag (v.1 - u.1) hA hB
              (fun a b ha hb => ihA a b ha (by omega))
              (fun a b ha hb => ihB a b ha (by omega)) u v (by omega) hd'
            rw [hsum, ihA u v huv1 huv2, ihB u v huv1 huv2, add_zero]
          have h1 := unitri_mul_superdiag d hAB hC hABd ihC i j hij hdpos
          have h2 := unitri_mul_superdiag d hA hB ihA ihB i j hij hdpos
          have h0 : (A * B * C) i j = 0 := by
            rw [hABC, Matrix.one_apply_ne (by intro heq; subst heq; omega)]
          rw [h1, h2] at h0
          have h3 : (3 : ℂ) * A i j = 0 := by linear_combination h0 + hAC + (hAC + hCB)
          have hA0 : A i j = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
          exact ⟨hA0, by rw [← hCB, ← hAC, hA0], by rw [← hAC, hA0]⟩
        refine ⟨?_, ?_, ?_⟩ <;>
          (intro i j h1 h2; by_cases hlt : j.1 < i.1 + d)
        · exact ihA i j h1 hlt
        · exact (step i j (by omega)).1
        · exact ihB i j h1 hlt
        · exact (step i j (by omega)).2.1
        · exact ihC i j h1 hlt
        · exact (step i j (by omega)).2.2
  have eq_one_of_van : ∀ (M : Matrix.GeneralLinearGroup (Fin N) ℂ),
      IsUpperUnitriangular M.val →
      (∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + N → M.val i j = 0) → M = 1 := by
    intro M hM hMv
    apply Units.ext
    rw [Units.val_one]
    ext i j
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [hMv i j hlt (by omega), Matrix.one_apply_ne (Fin.ne_of_lt hlt)]
    · have hij : i = j := Fin.ext heq
      subst hij; rw [hM.1 i, Matrix.one_apply_eq]
    · rw [hM.2 i j hgt, Matrix.one_apply_ne (Fin.ne_of_gt hgt)]
  have hg0 : ρ (SemidirectProduct.inl g0) = 1 := eq_one_of_van _ hA (hvan N).1
  have hg1 : ρ (SemidirectProduct.inl g1) = 1 := eq_one_of_van _ hB (hvan N).2.1
  have hw : w = fromFree (wevenEquivFree w) := (wevenEquivFree.symm_apply_apply w).symm
  rw [hw]
  refine FreeGroup.induction_on (wevenEquivFree w) (by simp) (fun i => ?_) (fun i ih => ?_)
    (fun a b ha hb => ?_)
  · fin_cases i
    · simpa [fromFree] using hg0
    · simpa [fromFree] using hg1
  · simp [map_inv, ih]
  · simp [map_mul, ha, hb]

-- ============================================================
-- Part C: Cohomology of G0 and non-surjectivity of comparisonMap
-- ============================================================

lemma unipotentCoord_factors (f : UnipotentCoordRing G0) (g : G0) :
    f.1 g = f.1 (SemidirectProduct.inr g.right) := by
  have hmem := f.2
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨N, ρ, i, j, hρ, rfl⟩
    have hsplit : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext <;> simp
    change (ρ g).val i j = (ρ (SemidirectProduct.inr g.right)).val i j
    conv_lhs => rw [hsplit]
    rw [map_mul, unitri_kills_inl ρ hρ g.left, one_mul]
  · intro r; rfl
  · intro x y _ _ hx hy; exact congrArg₂ (· + ·) hx hy
  · intro x y _ _ hx hy; exact congrArg₂ (· * ·) hx hy

lemma ratCochain_factors {n : ℕ} (c : GrpCochain G0 n) (hc : c ∈ RatCochain G0 n) :
    ∀ g : Fin n → G0, c g = c (fun i => SemidirectProduct.inr (g i).right) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨f, rfl⟩ g
    refine Finset.prod_congr rfl fun i _ => ?_
    exact unipotentCoord_factors (f i) (g i)
  · intro _; rfl
  · intro x y _ _ hx hy g; exact congrArg₂ (· + ·) (hx g) (hy g)
  · intro a x _ hx g; exact congrArg (a * ·) (hx g)

lemma coboundary1_apply {G : Type*} [Group G] (b : GrpCochain G 1) (g₀ g₁ : G) :
    grpCoboundaryLM G 1 b ![g₀, g₁] = b ![g₁] - b ![g₀ * g₁] + b ![g₀] := by
  simp only [grpCoboundaryLM, LinearMap.add_apply, LinearMap.smul_apply, cochainPullLM,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (fun j : Fin 1 => (![g₀, g₁] : Fin 2 → G) j.succ) = ![g₁] :=
    funext fun j => by fin_cases j; rfl
  have h2 : contractTuple (0 : Fin 1) ![g₀, g₁] = ![g₀ * g₁] :=
    funext fun j => by fin_cases j; simp [contractTuple]
  have h3 : (fun j : Fin 1 => (![g₀, g₁] : Fin 2 → G) j.castSucc) = ![g₀] :=
    funext fun j => by fin_cases j; rfl
  rw [h1, h2, h3]
  simp only [Fin.val_zero]
  ring

lemma coboundary2_apply {G : Type*} [Group G] (c : GrpCochain G 2) (g₀ g₁ g₂ : G) :
    grpCoboundaryLM G 2 c ![g₀, g₁, g₂] =
      c ![g₁, g₂] - c ![g₀ * g₁, g₂] + c ![g₀, g₁ * g₂] - c ![g₀, g₁] := by
  simp only [grpCoboundaryLM, LinearMap.add_apply, LinearMap.smul_apply, cochainPullLM,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (fun j : Fin 2 => (![g₀, g₁, g₂] : Fin 3 → G) j.succ) = ![g₁, g₂] :=
    funext fun j => by fin_cases j <;> rfl
  have h2 : contractTuple (0 : Fin 2) ![g₀, g₁, g₂] = ![g₀ * g₁, g₂] :=
    funext fun j => by fin_cases j <;> simp [contractTuple]
  have h3 : contractTuple (1 : Fin 2) ![g₀, g₁, g₂] = ![g₀, g₁ * g₂] :=
    funext fun j => by fin_cases j <;> simp [contractTuple]
  have h4 : (fun j : Fin 2 => (![g₀, g₁, g₂] : Fin 3 → G) j.castSucc) = ![g₀, g₁] :=
    funext fun j => by fin_cases j <;> rfl
  rw [h1, h2, h3, h4]
  simp only [Fin.val_zero, Fin.val_one]
  ring

structure CocycleExt (c : GrpCochain (FreeGroup (Fin 2)) 2) where
  fst : ℂ
  snd : FreeGroup (Fin 2)

lemma freeGroup_H2_zero (c : GrpCochain (FreeGroup (Fin 2)) 2)
    (hc : c ∈ GrpCocycles (FreeGroup (Fin 2)) 2) :
    c ∈ GrpCoboundaries (FreeGroup (Fin 2)) 2 := by
  have hcoc : ∀ x y z : FreeGroup (Fin 2),
      c ![y, z] - c ![x * y, z] + c ![x, y * z] - c ![x, y] = 0 := by
    intro x y z
    have := congrFun (LinearMap.mem_ker.mp hc) ![x, y, z]
    rw [coboundary2_apply] at this
    exact this
  have hc_one_left : ∀ y, c ![1, y] = c ![1, 1] := by
    intro y; have := hcoc 1 1 y; simp at this; linear_combination this
  have hc_one_right : ∀ x, c ![x, 1] = c ![1, 1] := by
    intro x; have := hcoc x 1 1; simp at this; linear_combination -this
  let _instG : Group (CocycleExt c) :=
    { mul := fun p q => ⟨p.fst + q.fst + c ![p.snd, q.snd], p.snd * q.snd⟩
      one := ⟨-c ![1, 1], 1⟩
      inv := fun p => ⟨-p.fst - c ![p.snd⁻¹, p.snd] - c ![1, 1], p.snd⁻¹⟩
      mul_assoc := fun p q r => congrArg₂ CocycleExt.mk
        (by
          change p.fst + q.fst + c ![p.snd, q.snd] + r.fst + c ![p.snd * q.snd, r.snd] =
            p.fst + (q.fst + r.fst + c ![q.snd, r.snd]) + c ![p.snd, q.snd * r.snd]
          have := hcoc p.snd q.snd r.snd
          linear_combination -this)
        (mul_assoc p.snd q.snd r.snd)
      one_mul := fun p => congrArg₂ CocycleExt.mk
        (by change -c ![1, 1] + p.fst + c ![1, p.snd] = p.fst; rw [hc_one_left p.snd]; ring)
        (one_mul p.snd)
      mul_one := fun p => congrArg₂ CocycleExt.mk
        (by change p.fst + -c ![1, 1] + c ![p.snd, 1] = p.fst; rw [hc_one_right p.snd]; ring)
        (mul_one p.snd)
      inv_mul_cancel := fun p => congrArg₂ CocycleExt.mk
        (by
          change -p.fst - c ![p.snd⁻¹, p.snd] - c ![1, 1] + p.fst + c ![p.snd⁻¹, p.snd] =
            -c ![1, 1]
          ring)
        (inv_mul_cancel p.snd) }
  let sec : FreeGroup (Fin 2) →* CocycleExt c :=
    FreeGroup.lift (fun i => (⟨(0 : ℂ), FreeGroup.of i⟩ : CocycleExt c))
  have hsec_snd : ∀ x, (sec x).snd = x := by
    intro x
    refine FreeGroup.induction_on x rfl (fun i => by simp [sec]) (fun i _ => ?_)
      (fun a b ha hb => ?_)
    · change ((sec (FreeGroup.of i))⁻¹).snd = (FreeGroup.of i)⁻¹
      have h : (sec (FreeGroup.of i)).snd = FreeGroup.of i := by simp [sec]
      exact congrArg Inv.inv h
    · rw [map_mul]; exact congrArg₂ (· * ·) ha hb
  refine ⟨fun g => -(sec (g 0)).fst, ?_⟩
  ext g
  have hg : g = ![g 0, g 1] := funext fun i => by fin_cases i <;> rfl
  rw [hg, coboundary1_apply]
  have hmul : (sec (g 0 * g 1)).fst = (sec (g 0)).fst + (sec (g 1)).fst + c ![g 0, g 1] := by
    rw [map_mul]
    change (sec (g 0)).fst + (sec (g 1)).fst + c ![(sec (g 0)).snd, (sec (g 1)).snd] = _
    rw [hsec_snd, hsec_snd]
  simp only [Matrix.cons_val_zero]
  linear_combination hmul

lemma ratCocycle2_is_grpCoboundary (c : GrpCochain G0 2) (hc : c ∈ RatCocycles G0 2) :
    c ∈ GrpCoboundaries G0 2 := by
  have hfact := ratCochain_factors c hc.1
  let d : GrpCochain (FreeGroup (Fin 2)) 2 :=
    fun v => c (fun i => SemidirectProduct.inr (wevenEquivFree.symm (v i)))
  have hd : d ∈ GrpCocycles (FreeGroup (Fin 2)) 2 := by
    rw [GrpCocycles, LinearMap.mem_ker]
    ext v
    have hv : v = ![v 0, v 1, v 2] := funext fun i => by fin_cases i <;> rfl
    rw [hv, coboundary2_apply]
    have hker := congrFun (LinearMap.mem_ker.mp hc.2)
      ![SemidirectProduct.inr (wevenEquivFree.symm (v 0)),
        SemidirectProduct.inr (wevenEquivFree.symm (v 1)),
        SemidirectProduct.inr (wevenEquivFree.symm (v 2))]
    rw [coboundary2_apply] at hker
    have hpair : ∀ x y : FreeGroup (Fin 2),
        d ![x, y] = c ![SemidirectProduct.inr (wevenEquivFree.symm x),
          SemidirectProduct.inr (wevenEquivFree.symm y)] := by
      intro x y; change c _ = c _; congr 1; funext i; fin_cases i <;> rfl
    rw [hpair, hpair, hpair, hpair]
    simpa [map_mul] using hker
  obtain ⟨b, hb⟩ := freeGroup_H2_zero d hd
  refine ⟨fun g => b (fun i => wevenEquivFree (g i).right), ?_⟩
  ext g
  have hg : g = ![g 0, g 1] := funext fun i => by fin_cases i <;> rfl
  rw [hg, coboundary1_apply, hfact ![g 0, g 1]]
  have hb' := congrFun hb ![wevenEquivFree (g 0).right, wevenEquivFree (g 1).right]
  rw [coboundary1_apply] at hb'
  have h1 : (fun i : Fin 1 => wevenEquivFree ((![g 1] : Fin 1 → G0) i).right) =
      ![wevenEquivFree (g 1).right] := funext fun i => by fin_cases i; rfl
  have h2 : (fun i : Fin 1 => wevenEquivFree ((![g 0 * g 1] : Fin 1 → G0) i).right) =
      ![wevenEquivFree (g 0).right * wevenEquivFree (g 1).right] :=
    funext fun i => by fin_cases i; simp [map_mul]
  have h3 : (fun i : Fin 1 => wevenEquivFree ((![g 0] : Fin 1 → G0) i).right) =
      ![wevenEquivFree (g 0).right] := funext fun i => by fin_cases i; rfl
  have h4 : (fun i : Fin 2 =>
        SemidirectProduct.inr (φ := alphaHom) ((![g 0, g 1] : Fin 2 → G0) i).right) =
      (fun i : Fin 2 => SemidirectProduct.inr (φ := alphaHom) (wevenEquivFree.symm
        (![wevenEquivFree (g 0).right, wevenEquivFree (g 1).right] i))) :=
    funext fun i => by fin_cases i <;> simp
  change b (fun i => wevenEquivFree ((![g 1] : Fin 1 → G0) i).right) -
      b (fun i => wevenEquivFree ((![g 0 * g 1] : Fin 1 → G0) i).right) +
      b (fun i => wevenEquivFree ((![g 0] : Fin 1 → G0) i).right) =
      c (fun i => SemidirectProduct.inr ((![g 0, g 1] : Fin 2 → G0) i).right)
  rw [h1, h2, h3, h4]
  exact hb'

def phi0 : Weven →* Multiplicative ℂ :=
  (FreeGroup.lift (β := Multiplicative ℂ) (fun i : Fin 2 =>
    if i = 0 then Multiplicative.ofAdd (1 : ℂ) else (1 : Multiplicative ℂ))).comp
    wevenEquivFree.toMonoidHom

def betaGen0 : MulAut (Multiplicative ℂ × Weven) where
  toFun p := (p.1, alphaHom g0 p.2)
  invFun p := (p.1, (alphaHom g0).symm p.2)
  left_inv p := Prod.ext rfl ((alphaHom g0).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((alphaHom g0).apply_symm_apply p.2)
  map_mul' _ _ := Prod.ext rfl (map_mul _ _ _)

def betaGen1 : MulAut (Multiplicative ℂ × Weven) where
  toFun p := (p.1 * phi0 p.2, p.2)
  invFun p := (p.1 * (phi0 p.2)⁻¹, p.2)
  left_inv p := Prod.ext (by simp [mul_assoc]) rfl
  right_inv p := Prod.ext (by simp [mul_assoc]) rfl
  map_mul' p q := Prod.ext (by
    change p.1 * q.1 * phi0 (p.2 * q.2) = (p.1 * phi0 p.2) * (q.1 * phi0 q.2)
    rw [map_mul]; exact mul_mul_mul_comm p.1 q.1 (phi0 p.2) (phi0 q.2)) rfl

def betaAut : Weven →* MulAut (Multiplicative ℂ × Weven) :=
  (FreeGroup.lift ![betaGen0, betaGen1]).comp wevenEquivFree.toMonoidHom

lemma betaAut_fst_center (q : Weven) (z : Multiplicative ℂ) :
    betaAut q (z, 1) = (z, 1) := by
  have hq : ∀ x : FreeGroup (Fin 2), FreeGroup.lift ![betaGen0, betaGen1] x (z, 1) = (z, 1) := by
    intro x
    refine FreeGroup.induction_on x rfl (fun i => ?_) (fun i _ => ?_) (fun a b ha hb => ?_)
    · fin_cases i <;> simp [betaGen0, betaGen1]
    · fin_cases i
      · change betaGen0.symm (z, 1) = (z, 1); simp [betaGen0]
      · change betaGen1.symm (z, 1) = (z, 1); simp [betaGen1]
    · rw [map_mul, MulAut.mul_apply, hb, ha]
  exact hq (wevenEquivFree q)

lemma betaAut_snd (q : Weven) (p : Multiplicative ℂ × Weven) :
    (betaAut q p).2 = alphaHom q p.2 := by
  have hq : ∀ x : FreeGroup (Fin 2),
      ∀ r : Multiplicative ℂ × Weven,
        (FreeGroup.lift ![betaGen0, betaGen1] x r).2 = alphaHom (fromFree x) r.2 := by
    intro x
    refine FreeGroup.induction_on x (fun r => by simp) (fun i r => ?_) (fun i _ r => ?_)
      (fun a b ha hb r => ?_)
    · fin_cases i
      · simp [betaGen0, fromFree]
      · simp [betaGen1, fromFree, alpha_g1_eq_one]
    · fin_cases i
      · change (betaGen0.symm r).2 = (alphaHom g0)⁻¹ r.2
        simp [betaGen0]
      · change (betaGen1.symm r).2 = (alphaHom g1)⁻¹ r.2
        simp [betaGen1, alpha_g1_eq_one]
    · rw [map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ha, hb]
  have h := hq (wevenEquivFree q) p
  have hinv : fromFree (wevenEquivFree q) = q := wevenEquivFree.left_inv q
  rw [hinv] at h
  exact h

def c0 : GrpCochain G0 2 :=
  fun g => Multiplicative.toAdd (betaAut (g 0).right (1, (g 1).left)).1

lemma c0_mem_cocycles : c0 ∈ GrpCocycles G0 2 := by
  rw [GrpCocycles, LinearMap.mem_ker]
  ext g
  have hg : g = ![g 0, g 1, g 2] := funext fun i => by fin_cases i <;> rfl
  rw [hg, coboundary2_apply]
  let x := g 0; let y := g 1; let z := g 2
  have hmul : (betaAut (x.right * y.right) (1, z.left)).1 =
      (betaAut y.right (1, z.left)).1 * (betaAut x.right (1, alphaHom y.right z.left)).1 := by
    rw [map_mul, MulAut.mul_apply]
    have hsplit : betaAut y.right (1, z.left) =
        ((betaAut y.right (1, z.left)).1, 1) * (1, alphaHom y.right z.left) := by
      apply Prod.ext
      · simp
      · simp [betaAut_snd]
    rw [hsplit, map_mul, betaAut_fst_center]
    simp
  have hmul2 : (betaAut x.right (1, y.left * alphaHom y.right z.left)).1 =
      (betaAut x.right (1, y.left)).1 * (betaAut x.right (1, alphaHom y.right z.left)).1 := by
    have hsplit : ((1 : Multiplicative ℂ), y.left * alphaHom y.right z.left) =
        (1, y.left) * (1, alphaHom y.right z.left) := by simp
    rw [hsplit, map_mul]; rfl
  change Multiplicative.toAdd (betaAut y.right (1, z.left)).1 -
      Multiplicative.toAdd (betaAut (x.right * y.right) (1, z.left)).1 +
      Multiplicative.toAdd (betaAut x.right (1, y.left * alphaHom y.right z.left)).1 -
      Multiplicative.toAdd (betaAut x.right (1, y.left)).1 = 0
  rw [hmul, hmul2, toAdd_mul, toAdd_mul]
  ring

lemma c0_not_mem_coboundaries : c0 ∉ GrpCoboundaries G0 2 := by
  rintro ⟨b, hb⟩
  let sEl : G0 := SemidirectProduct.inr g1
  let aEl : G0 := SemidirectProduct.inl g0
  have hcomm : sEl * aEl = aEl * sEl := by
    ext <;> simp [sEl, aEl, alpha_g1_eq_one]
  have h1 := congrFun hb ![sEl, aEl]
  have h2 := congrFun hb ![aEl, sEl]
  rw [coboundary1_apply] at h1 h2
  have hdiff : c0 ![sEl, aEl] - c0 ![aEl, sEl] = 0 := by
    rw [← h1, ← h2, hcomm]; ring
  have hs : c0 ![sEl, aEl] = 1 := by
    change Multiplicative.toAdd (betaAut g1 (1, g0)).1 = 1
    have hg1 : wevenEquivFree g1 = FreeGroup.of 1 := by
      change pairMap g1.1.1 = FreeGroup.of 1
      simp [g1, pairMap, pairVal]
    have hg0 : wevenEquivFree g0 = FreeGroup.of 0 := by
      change pairMap g0.1.1 = FreeGroup.of 0
      simp [g0, pairMap, pairVal]
    simp [betaAut, hg1, betaGen1, phi0, hg0]
  have ha : c0 ![aEl, sEl] = 0 := by
    change Multiplicative.toAdd (betaAut 1 (1, 1)).1 = 0
    simp
  rw [hs, ha] at hdiff
  norm_num at hdiff

lemma not_bijective_comparisonMap_of_mulEquiv {G : Type*} [Group G] (e : G ≃* G0) :
    ¬ Function.Bijective (comparisonMap G 2) := by
  intro hbij
  let pullC : ∀ n, GrpCochain G0 n →ₗ[ℂ] GrpCochain G n := fun n =>
    { toFun := fun c g => c (fun i => e (g i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let pushC : ∀ n, GrpCochain G n →ₗ[ℂ] GrpCochain G0 n := fun n =>
    { toFun := fun c g => c (fun i => e.symm (g i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_δ : ∀ n (c : GrpCochain G0 n),
      grpCoboundaryLM G n (pullC n c) = pullC (n + 1) (grpCoboundaryLM G0 n c) := by
    intro n c; ext g
    simp only [grpCoboundaryLM, pullC, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, cochainPullLM, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; funext j
    simp only [contractTuple]
    split_ifs <;> simp [map_mul]
  have hpush_δ : ∀ n (c : GrpCochain G n),
      grpCoboundaryLM G0 n (pushC n c) = pushC (n + 1) (grpCoboundaryLM G n c) := by
    intro n c; ext g
    simp only [grpCoboundaryLM, pushC, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, cochainPullLM, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; funext j
    simp only [contractTuple]
    split_ifs <;> simp [map_mul]
  have hpush_unip : ∀ f : UnipotentCoordRing G,
      (fun g => f.1 (e.symm g)) ∈ UnipotentCoordRing G0 := by
    intro f
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ f.2
    · rintro _ ⟨N, ρ, i, j, hρ, rfl⟩
      exact Algebra.subset_adjoin ⟨N, ρ.comp e.symm.toMonoidHom, i, j,
        fun g => hρ (e.symm g), rfl⟩
    · intro r; exact (UnipotentCoordRing G0).algebraMap_mem r
    · intro x y _ _ hx hy; exact (UnipotentCoordRing G0).add_mem hx hy
    · intro x y _ _ hx hy; exact (UnipotentCoordRing G0).mul_mem hx hy
  have hpush_rat : ∀ n (c : GrpCochain G n), c ∈ RatCochain G n →
      pushC n c ∈ RatCochain G0 n := by
    intro n c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span ⟨fun i => ⟨fun g => (f i).1 (e.symm g), hpush_unip (f i)⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy; exact (RatCochain G0 n).add_mem hx hy
    · intro a x _ hx; exact (RatCochain G0 n).smul_mem a hx
  have hc0_pull : pullC 2 c0 ∈ GrpCocycles G 2 := by
    rw [GrpCocycles, LinearMap.mem_ker, hpull_δ, LinearMap.mem_ker.mp c0_mem_cocycles, map_zero]
  obtain ⟨q, hq⟩ := hbij.2 (Submodule.Quotient.mk ⟨pullC 2 c0, hc0_pull⟩)
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hdiff : c - pullC 2 c0 ∈ GrpCoboundaries G 2 := by
    have hsub : (Submodule.Quotient.mk ⟨c, hc.2⟩ : GrpCohomology G 2) -
        Submodule.Quotient.mk ⟨pullC 2 c0, hc0_pull⟩ = 0 := sub_eq_zero.mpr hq
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at hsub
    exact Submodule.mem_comap.mp hsub
  obtain ⟨b, hb⟩ := hdiff
  have hc_push_rat : pushC 2 c ∈ RatCocycles G0 2 := by
    refine ⟨hpush_rat 2 c hc.1, ?_⟩
    change grpCoboundaryLM G0 2 (pushC 2 c) = 0
    rw [hpush_δ, LinearMap.mem_ker.mp hc.2, map_zero]
  obtain ⟨b', hb'⟩ := ratCocycle2_is_grpCoboundary (pushC 2 c) hc_push_rat
  have hc0_eq : c0 = grpCoboundaryLM G0 1 (b' - pushC 1 b) := by
    rw [map_sub, hb', hpush_δ, hb, map_sub]
    ext g
    simp [pushC, pullC]
  exact c0_not_mem_coboundaries ⟨b' - pushC 1 b, hc0_eq.symm⟩


-- T2Space P1C via Hopf map to ℂ × ℝ
noncomputable def hopfRaw (v : NonzeroVec2) : ℂ × ℝ :=
  let n : ℝ := ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2
  ((2 : ℂ) * v.1.1 * star v.1.2 / (n : ℂ), (‖v.1.1‖ ^ 2 - ‖v.1.2‖ ^ 2) / n)

lemma norm_sq_pos_of_ne_zero (v : NonzeroVec2) : 0 < ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 := by
  by_contra h
  have h1 : ‖v.1.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1.1‖, sq_nonneg ‖v.1.2‖]
  have h2 : ‖v.1.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1.1‖, sq_nonneg ‖v.1.2‖]
  have hz1 : v.1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hz2 : v.1.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  exact v.2 (Prod.ext hz1 hz2)

lemma hopfRaw_respects {v w : NonzeroVec2} (h : p1Setoid.r v w) : hopfRaw v = hopfRaw w := by
  rcases h with ⟨c, hc, hvw⟩
  have h1 : v.1.1 = c * w.1.1 := congrArg Prod.fst hvw
  have h2 : v.1.2 = c * w.1.2 := congrArg Prod.snd hvw
  have hcn : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hwn : 0 < ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 := norm_sq_pos_of_ne_zero w
  have hcstar : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Prod.ext
  · simp only [hopfRaw, h1, h2, norm_mul, mul_pow, ← mul_add, star_mul]
    have hnum : (2 : ℂ) * (c * w.1.1) * (star w.1.2 * star c) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ((2 : ℂ) * w.1.1 * star w.1.2) := by
      calc (2 : ℂ) * (c * w.1.1) * (star w.1.2 * star c)
          = (c * star c) * ((2 : ℂ) * w.1.1 * star w.1.2) := by ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((2 : ℂ) * w.1.1 * star w.1.2) := by rw [hcstar]
    rw [hnum, Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hcn))]
  · simp only [hopfRaw, h1, h2, norm_mul, mul_pow, ← mul_sub, ← mul_add]
    exact mul_div_mul_left _ _ (ne_of_gt hcn)

noncomputable def hopf : P1C → ℂ × ℝ := Quotient.lift hopfRaw (fun _ _ h => hopfRaw_respects h)

lemma hopf_continuous : Continuous hopf := by
  refine continuous_quot_lift _ ?_
  have hpos : ∀ v : NonzeroVec2, (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) ≠ 0 :=
    fun v => ne_of_gt (norm_sq_pos_of_ne_zero v)
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro v; exact Complex.ofReal_ne_zero.mpr (hpos v)
  · refine Continuous.div (by fun_prop) (by fun_prop) hpos

lemma hopf_injective : Function.Injective hopf := by
  intro p q hpq
  refine Quotient.inductionOn₂ p q (fun v w h => ?_) hpq
  apply Quotient.sound
  have h1 : (hopfRaw v).1 = (hopfRaw w).1 := congrArg Prod.fst h
  have h2 : (hopfRaw v).2 = (hopfRaw w).2 := congrArg Prod.snd h
  simp only [hopfRaw] at h1 h2
  have hv : 0 < ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 := norm_sq_pos_of_ne_zero v
  have hw : 0 < ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 := norm_sq_pos_of_ne_zero w
  have hv0 : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 ≠ 0 := ne_of_gt hv
  have hw0 : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 ≠ 0 := ne_of_gt hw
  have hcross : (‖v.1.1‖ ^ 2 - ‖v.1.2‖ ^ 2) * (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2) =
      (‖w.1.1‖ ^ 2 - ‖w.1.2‖ ^ 2) * (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2) := by
    rw [div_eq_div_iff hv0 hw0] at h2; exact h2
  have hratio : ‖v.1.1‖ ^ 2 * ‖w.1.2‖ ^ 2 = ‖v.1.2‖ ^ 2 * ‖w.1.1‖ ^ 2 := by linarith
  by_cases hw2 : w.1.2 = 0
  · have hw1 : w.1.1 ≠ 0 := fun h0 => w.2 (Prod.ext h0 hw2)
    have hv2 : v.1.2 = 0 := by
      have hz : ‖v.1.2‖ ^ 2 * ‖w.1.1‖ ^ 2 = 0 := by
        have := hratio; rw [hw2, norm_zero, zero_pow two_ne_zero, mul_zero] at this; exact this.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw1)))))
    have hv1 : v.1.1 ≠ 0 := fun h0 => v.2 (Prod.ext h0 hv2)
    refine ⟨v.1.1 / w.1.1, div_ne_zero hv1 hw1, Prod.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ hw1]
    · simp [hv2, hw2]
  · have hv2 : v.1.2 ≠ 0 := by
      intro hv20
      have hz : ‖v.1.1‖ ^ 2 * ‖w.1.2‖ ^ 2 = 0 := by
        have := hratio; rw [hv20, norm_zero, zero_pow two_ne_zero, zero_mul] at this; exact this
      have hv1 : v.1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw2)))))
      exact v.2 (Prod.ext hv1 hv20)
    have hc1 : (2 : ℂ) * v.1.1 * star v.1.2 * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ) =
        (2 : ℂ) * w.1.1 * star w.1.2 * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) := by
      have hv0c : ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
      have hw0c : ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
      rw [div_eq_div_iff hv0c hw0c] at h1; exact h1
    have hnorm : ‖w.1.2‖ ^ 2 * (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2) =
        ‖v.1.2‖ ^ 2 * (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2) := by linarith
    have hnormc : ((‖w.1.2‖ ^ 2 : ℝ) : ℂ) * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) =
        ((‖v.1.2‖ ^ 2 : ℝ) : ℂ) * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hnorm
    have hvw2 : v.1.2 * star v.1.2 = ((‖v.1.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hww2 : w.1.2 * star w.1.2 = ((‖w.1.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdet : v.1.1 * w.1.2 = w.1.1 * v.1.2 := by
      have hmul : (2 : ℂ) * (v.1.1 * w.1.2 - w.1.1 * v.1.2) *
          (star v.1.2 * star w.1.2 * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ)) = 0 := by
        calc (2 : ℂ) * (v.1.1 * w.1.2 - w.1.1 * v.1.2) *
              (star v.1.2 * star w.1.2 * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ))
            = (2 : ℂ) * v.1.1 * star v.1.2 * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ) *
                (w.1.2 * star w.1.2) -
              (2 : ℂ) * w.1.1 * star w.1.2 *
                ((v.1.2 * star v.1.2) * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ)) := by ring
          _ = (2 : ℂ) * w.1.1 * star w.1.2 * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) *
                ((‖w.1.2‖ ^ 2 : ℝ) : ℂ) -
              (2 : ℂ) * w.1.1 * star w.1.2 *
                (((‖v.1.2‖ ^ 2 : ℝ) : ℂ) * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ)) := by
              rw [hc1, hww2, hvw2]
          _ = (2 : ℂ) * w.1.1 * star w.1.2 *
                (((‖w.1.2‖ ^ 2 : ℝ) : ℂ) * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) -
                 ((‖v.1.2‖ ^ 2 : ℝ) : ℂ) * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ)) := by ring
          _ = 0 := by rw [hnormc, sub_self, mul_zero]
      have hne : star v.1.2 * star w.1.2 * ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hv2) (star_ne_zero.mpr hw2))
          (Complex.ofReal_ne_zero.mpr hw0)
      have hsub := (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)).resolve_left
        (by norm_num)
      exact sub_eq_zero.mp hsub
    refine ⟨v.1.2 / w.1.2, div_ne_zero hv2 hw2, Prod.ext ?_ ?_⟩
    · change v.1.1 = v.1.2 / w.1.2 * w.1.1
      rw [div_mul_eq_mul_div, eq_div_iff hw2]; linear_combination hdet
    · simp [div_mul_cancel₀ _ hw2]

instance : T2Space P1C := T2Space.of_injective_continuous hopf_injective hopf_continuous

def gen3 (k : Fin 3) : W3 := ⟨[k], rfl⟩

lemma gen3_mul_self (k : Fin 3) : gen3 k * gen3 k = 1 :=
  Subtype.ext (by simp [HMul.hMul, Mul.mul, gen3, red, redStep]; rfl)

-- ============================================================
-- Tree3: Universal cover of the Theta graph (contractible!)
-- ============================================================

abbrev Tree3Raw : Type := Weven × Fin 3 × I

instance : TopologicalSpace Weven := ⊥
instance : DiscreteTopology Weven := ⟨rfl⟩

def tree3Setoid : Setoid Tree3Raw where
  r p q := p = q ∨ (p.2.2 = 0 ∧ q.2.2 = 0 ∧ p.1 = q.1) ∨
      (p.2.2 = 1 ∧ q.2.2 = 1 ∧ p.1.1 * gen3 p.2.1 = q.1.1 * gen3 q.2.1)
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => by rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                 · exact Or.inl rfl
                 · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
                 · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
       · exact h2
       · rcases h2 with rfl | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
         · exact Or.inr (Or.inl ⟨a1, a2, a3⟩)
         · exact Or.inr (Or.inl ⟨a1, b2, a3.trans b3⟩)
         · exfalso; rw [a2] at b1; exact zero_ne_one b1
       · rcases h2 with rfl | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
         · exact Or.inr (Or.inr ⟨a1, a2, a3⟩)
         · exfalso; rw [a2] at b1; exact one_ne_zero b1
         · exact Or.inr (Or.inr ⟨a1, b2, a3.trans b3⟩)⟩

abbrev Tree3 : Type := Quotient tree3Setoid
def mkT3 (e : Weven) (k : Fin 3) (s : I) : Tree3 := Quotient.mk tree3Setoid (e, k, s)

lemma red_append_singleton_of_reduced {l : List (Fin 3)} (hl : red l = l) (k : Fin 3) :
    (l.getLast? = some k → ∃ p : List (Fin 3), red p = p ∧ l = p ++ [k] ∧ red (l ++ [k]) = p) ∧
    (l.getLast? ≠ some k → red (l ++ [k]) = l ++ [k]) := by
  induction l with
  | nil =>
    exact ⟨fun h => by simp at h, fun _ => rfl⟩
  | cons a xs ih =>
    have hxs_red : red xs = xs := by
      simp only [red] at hl
      cases h : red xs with
      | nil =>
        rw [h] at hl; simp [redStep] at hl; subst hl; exact h
      | cons b m =>
        rw [h] at hl; simp only [redStep] at hl; split_ifs at hl with hab
        · exfalso; have h1 := red_length_le xs; rw [h] at h1
          have h2 := congrArg List.length hl; simp at h1 h2; omega
        · rcases List.cons.inj hl with ⟨_, hbm⟩; exact hbm
    have hhead : ∀ b m, xs = b :: m → a ≠ b := by
      intro b m hbm; subst hbm
      intro hab; subst hab
      have hl' : redStep a (red (a :: m)) = a :: a :: m := hl
      rw [hxs_red] at hl'; simp [redStep] at hl'
      have := congrArg List.length hl'; simp at this; omega
    specialize ih hxs_red
    cases xs with
    | nil =>
      constructor
      · intro hlast
        simp at hlast; subst hlast
        exact ⟨[], rfl, rfl, by simp [red, redStep]⟩
      · intro hlast
        have hak : a ≠ k := fun h => hlast (by simp [h])
        simp [red, redStep, hak]
    | cons b m =>
      have hab : a ≠ b := hhead b m rfl
      constructor
      · intro hlast
        have hlast' : (b :: m).getLast? = some k := by simpa using hlast
        obtain ⟨p, hp, hbm, hred⟩ := ih.1 hlast'
        refine ⟨a :: p, ?_, by rw [hbm]; rfl, ?_⟩
        · cases p with
          | nil => simp [red, redStep]
          | cons c p' =>
            have hbc : b = c := by
              have := congrArg List.head? hbm; simpa using this
            subst hbc
            change redStep a (red (b :: p')) = a :: b :: p'
            rw [hp]; simp [redStep, hab]
        · change redStep a (red (b :: m ++ [k])) = a :: p
          rw [hred]
          cases p with
          | nil => simp [redStep]
          | cons c p' =>
            have hbc : b = c := by
              have := congrArg List.head? hbm; simpa using this
            subst hbc
            simp [redStep, hab]
      · intro hlast
        have hlast' : (b :: m).getLast? ≠ some k := by simpa using hlast
        have hred := ih.2 hlast'
        change redStep a (red (b :: m ++ [k])) = a :: b :: (m ++ [k])
        rw [hred]; simp [redStep, hab]

lemma odd_mul_gen3_even (v : W3) (hv : ¬ Even v.1.length) (k : Fin 3) :
    Even (v * gen3 k).1.length := by
  show Even (red (v.1 ++ [k])).length
  rw [even_red_length, List.length_append, List.length_singleton, Nat.even_add_one]
  exact hv

def vtx (v : W3) : Tree3 :=
  if h : Even v.1.length then mkT3 ⟨v, h⟩ 0 0
  else mkT3 ⟨v * gen3 0, odd_mul_gen3_even v h 0⟩ 0 1

lemma vtx_even (e : Weven) (k : Fin 3) : mkT3 e k 0 = vtx e.1 := by
  have he : Even e.1.1.length := e.2
  simp only [vtx, he, dite_true]
  exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

lemma vtx_odd (e : Weven) (k : Fin 3) : mkT3 e k 1 = vtx (e.1 * gen3 k) := by
  have hodd : ¬ Even (e.1 * gen3 k).1.length := by
    show ¬ Even (red (e.1.1 ++ [k])).length
    rw [even_red_length, List.length_append, List.length_singleton, Nat.even_add_one]
    exact not_not.mpr e.2
  simp only [vtx, hodd, dite_false]
  apply Quotient.sound; right; right
  refine ⟨rfl, rfl, ?_⟩
  change e.1 * gen3 k = (e.1 * gen3 k * gen3 0) * gen3 0
  rw [mul_assoc, gen3_mul_self, mul_one]

noncomputable def edgeSeg (v : W3) (k : Fin 3) (s : ℝ) : Tree3 :=
  if h : Even v.1.length then mkT3 ⟨v, h⟩ k (Set.projIcc 0 1 zero_le_one s)
  else mkT3 ⟨v * gen3 k, odd_mul_gen3_even v h k⟩ k (Set.projIcc 0 1 zero_le_one (1 - s))

lemma edgeSeg_continuous (v : W3) (k : Fin 3) : Continuous (edgeSeg v k) := by
  unfold edgeSeg
  split_ifs with h
  · exact continuous_quot_mk.comp (Continuous.prodMk_right _ |>.comp
      (Continuous.prodMk_right _ |>.comp continuous_projIcc))
  · exact continuous_quot_mk.comp (Continuous.prodMk_right _ |>.comp
      (Continuous.prodMk_right _ |>.comp
        (continuous_projIcc.comp (continuous_const.sub continuous_id))))

lemma edgeSeg_le_zero (v : W3) (k : Fin 3) {s : ℝ} (hs : s ≤ 0) : edgeSeg v k s = vtx v := by
  unfold edgeSeg
  split_ifs with h
  · have hp : Set.projIcc (0 : ℝ) 1 zero_le_one s = 0 := Set.projIcc_of_le_left zero_le_one hs
    rw [hp, vtx_even]
  · have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - s) = 1 :=
      Set.projIcc_of_right_le zero_le_one (by linarith)
    rw [hp, vtx_odd, mul_assoc, gen3_mul_self, mul_one]

lemma edgeSeg_ge_one (v : W3) (k : Fin 3) {s : ℝ} (hs : 1 ≤ s) :
    edgeSeg v k s = vtx (v * gen3 k) := by
  unfold edgeSeg
  split_ifs with h
  · have hp : Set.projIcc (0 : ℝ) 1 zero_le_one s = 1 := Set.projIcc_of_right_le zero_le_one hs
    rw [hp, vtx_odd]
  · have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - s) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by linarith)
    rw [hp, vtx_even]

noncomputable def walk (v : W3) : List (Fin 3) → ℝ → Tree3
  | [], _ => vtx v
  | k :: ks, u => if u ≤ 1 then edgeSeg v k u else walk (v * gen3 k) ks (u - 1)

lemma walk_continuous (v : W3) (l : List (Fin 3)) : Continuous (walk v l) := by
  induction l generalizing v with
  | nil => exact continuous_const
  | cons k ks ih =>
    refine Continuous.if_le (edgeSeg_continuous v k)
      ((ih (v * gen3 k)).comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun u hu => ?_
    rw [hu, edgeSeg_ge_one v k le_rfl, sub_self]
    cases ks with
    | nil => rfl
    | cons k' ks' =>
      simp only [walk, show (0 : ℝ) ≤ 1 by norm_num, ite_true]
      exact (edgeSeg_le_zero _ _ le_rfl).symm

lemma walk_le_zero (v : W3) (l : List (Fin 3)) {u : ℝ} (hu : u ≤ 0) : walk v l u = vtx v := by
  cases l with
  | nil => rfl
  | cons k ks =>
    simp only [walk, show u ≤ 1 by linarith, ite_true]
    exact edgeSeg_le_zero v k hu

lemma walk_append_le (v : W3) (l₁ l₂ : List (Fin 3)) {u : ℝ} (hu : u ≤ l₁.length) :
    walk v (l₁ ++ l₂) u = walk v l₁ u := by
  induction l₁ generalizing v u with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at hu
    simp only [List.nil_append, walk, walk_le_zero v l₂ hu]
  | cons k ks ih =>
    simp only [List.cons_append, walk]
    split_ifs with h1
    · rfl
    · refine ih (v * gen3 k) ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
      linarith

lemma walk_append_ge (v : W3) (l₁ l₂ : List (Fin 3)) {u : ℝ} (hu : (l₁.length : ℝ) ≤ u) :
    walk v (l₁ ++ l₂) u = walk (v * ⟨red l₁, red_idemp l₁⟩) l₂ (u - l₁.length) := by
  induction l₁ generalizing v u with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.cast_zero, sub_zero]
    have h1 : (⟨red [], red_idemp []⟩ : W3) = 1 := rfl
    rw [h1, mul_one]
  | cons k ks ih =>
    simp only [List.cons_append, walk]
    by_cases h1 : u ≤ 1
    · have hks : ks = [] := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
        have : (ks.length : ℝ) ≤ 0 := by linarith
        exact List.eq_nil_of_length_eq_zero (by exact_mod_cast le_antisymm this (Nat.cast_nonneg _))
      subst hks
      simp only [List.length_singleton, Nat.cast_one] at hu ⊢
      have hu1 : u = 1 := le_antisymm h1 hu
      subst hu1
      simp only [le_refl, ite_true, sub_self, edgeSeg_ge_one v k le_rfl]
      exact (walk_le_zero _ _ le_rfl).symm
    · simp only [h1, ite_false]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu ⊢
      have := ih (v * gen3 k) (u := u - 1) (by linarith)
      rw [this]
      have hmul : v * gen3 k * ⟨red ks, red_idemp ks⟩ = v * ⟨red (k :: ks), red_idemp _⟩ := by
        apply Subtype.ext
        show red (red (v.1 ++ [k]) ++ red ks) = red (v.1 ++ red (k :: ks))
        rw [red_append_left, red_append_right, List.append_assoc, ← red_append_right]
        rfl
      rw [hmul, show u - 1 - (ks.length : ℝ) = u - ((ks.length : ℝ) + 1) by ring]

noncomputable def contractRaw (p : Tree3Raw) (τ : I) : Tree3 :=
  if p.1.1.1.getLast? = some p.2.1 then
    walk 1 p.1.1.1 ((τ : ℝ) * ((p.1.1.1.length : ℝ) - (p.2.2 : ℝ)))
  else
    walk 1 (p.1.1.1 ++ [p.2.1]) ((τ : ℝ) * ((p.1.1.1.length : ℝ) + (p.2.2 : ℝ)))

lemma contractRaw_s0 (e : Weven) (k : Fin 3) (τ : I) :
    contractRaw (e, k, 0) τ = walk 1 e.1.1 ((τ : ℝ) * (e.1.1.length : ℝ)) := by
  unfold contractRaw
  simp only [Set.Icc.coe_zero, sub_zero, add_zero]
  split_ifs with h
  · rfl
  · refine walk_append_le 1 e.1.1 [k] ?_
    nlinarith [τ.2.1, τ.2.2, (Nat.cast_nonneg e.1.1.length : (0 : ℝ) ≤ e.1.1.length)]

lemma contractRaw_s1 (e : Weven) (k : Fin 3) (τ : I) :
    contractRaw (e, k, 1) τ =
      walk 1 (e.1 * gen3 k).1 ((τ : ℝ) * ((e.1 * gen3 k).1.length : ℝ)) := by
  unfold contractRaw
  simp only [Set.Icc.coe_one]
  have hred := red_append_singleton_of_reduced e.1.2 k
  split_ifs with h
  · obtain ⟨p, hp, hlp, hredp⟩ := hred.1 h
    have hmul : (e.1 * gen3 k).1 = p := hredp
    have hlen : (e.1.1.length : ℝ) - 1 = (p.length : ℝ) := by
      rw [hlp, List.length_append, List.length_singleton]; push_cast; ring
    rw [hmul, hlen, hlp]
    refine walk_append_le 1 p [k] ?_
    nlinarith [τ.2.1, τ.2.2, (Nat.cast_nonneg p.length : (0 : ℝ) ≤ p.length)]
  · have hmul : (e.1 * gen3 k).1 = e.1.1 ++ [k] := hred.2 h
    rw [hmul, List.length_append, List.length_singleton]
    push_cast; rfl

lemma contractRaw_one (p : Tree3Raw) : contractRaw p 1 = Quotient.mk tree3Setoid p := by
  rcases p with ⟨e, k, s⟩
  unfold contractRaw
  simp only [Set.Icc.coe_one, one_mul]
  have hred := red_append_singleton_of_reduced e.1.2 k
  split_ifs with h
  · obtain ⟨q, hq, hlq, _⟩ := hred.1 h
    rw [hlq]
    have hlen : ((q ++ [k]).length : ℝ) - (s : ℝ) = (q.length : ℝ) + (1 - (s : ℝ)) := by
      rw [List.length_append, List.length_singleton]; push_cast; ring
    rw [hlen]
    have hge : (q.length : ℝ) ≤ (q.length : ℝ) + (1 - (s : ℝ)) := by linarith [s.2.2]
    rw [walk_append_ge 1 q [k] hge]
    simp only [add_sub_cancel_left, one_mul, walk]
    have hle1 : 1 - (s : ℝ) ≤ 1 := by linarith [s.2.1]
    simp only [hle1, ite_true, edgeSeg]
    have hodd : ¬ Even (⟨red q, red_idemp q⟩ : W3).1.length := by
      show ¬ Even (red q).length
      rw [hq]
      have he : Even e.1.1.length := e.2
      rw [hlq, List.length_append, List.length_singleton, Nat.even_add_one] at he
      exact he
    simp only [hodd, dite_false]
    have heq : (⟨⟨red q, red_idemp q⟩ * gen3 k, odd_mul_gen3_even _ hodd k⟩ : Weven) = e := by
      apply Subtype.ext; apply Subtype.ext
      show red (red q ++ [k]) = e.1.1
      rw [hq, ← hlq, e.1.2]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - (s : ℝ))) = s := by
      rw [sub_sub_cancel]; exact Set.projIcc_of_mem zero_le_one s.2
    rw [heq, hproj]; rfl
  · have hge : (e.1.1.length : ℝ) ≤ (e.1.1.length : ℝ) + (s : ℝ) := by linarith [s.2.1]
    rw [walk_append_ge 1 e.1.1 [k] hge]
    simp only [add_sub_cancel_left, one_mul, walk, s.2.2, ite_true, edgeSeg]
    have heq : (⟨red e.1.1, red_idemp e.1.1⟩ : W3) = e.1 := Subtype.ext e.1.2
    have hev : Even (⟨red e.1.1, red_idemp e.1.1⟩ : W3).1.length := by rw [heq]; exact e.2
    simp only [hev, dite_true]
    have heq2 : (⟨⟨red e.1.1, red_idemp e.1.1⟩, hev⟩ : Weven) = e := Subtype.ext heq
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s :=
      Set.projIcc_of_mem zero_le_one s.2
    rw [heq2, hproj]; rfl

noncomputable def contractT3 : Tree3 × I → Tree3 := fun x =>
  Quotient.liftOn x.1 (fun p => contractRaw p x.2) fun p q hpq => by
    rcases hpq with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · rcases p with ⟨e1, k1, s1⟩; rcases q with ⟨e2, k2, s2⟩
      simp only at h1 h2 h3; subst h1; subst h2; subst h3
      rw [contractRaw_s0, contractRaw_s0]
    · rcases p with ⟨e1, k1, s1⟩; rcases q with ⟨e2, k2, s2⟩
      simp only at h1 h2 h3; subst h1; subst h2
      rw [contractRaw_s1, contractRaw_s1, h3]

lemma contractT3_continuous : Continuous contractT3 := by
  refine Topology.IsQuotientMap.continuous_lift_prod_left isQuotientMap_quot_mk ?_
  change Continuous (fun x : Tree3Raw × I => contractRaw x.1 x.2)
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨e, k, s⟩, τ⟩
  have hopen : IsOpen { x : Tree3Raw × I | x.1.1 = e ∧ x.1.2.1 = k } :=
    ((isOpen_discrete ({e} : Set Weven)).preimage (continuous_fst.comp continuous_fst)).inter
      ((isOpen_discrete ({k} : Set (Fin 3))).preimage
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨rfl, rfl⟩)
  intro ⟨⟨e', k', s'⟩, τ'⟩ ⟨he', hk'⟩
  have hcon : Continuous (fun x : Tree3Raw × I =>
      if e.1.1.getLast? = some k then
        walk 1 e.1.1 ((x.2 : ℝ) * ((e.1.1.length : ℝ) - (x.1.2.2 : ℝ)))
      else
        walk 1 (e.1.1 ++ [k]) ((x.2 : ℝ) * ((e.1.1.length : ℝ) + (x.1.2.2 : ℝ)))) := by
    split_ifs
    · exact (walk_continuous 1 e.1.1).comp
        (continuous_subtype_val.comp continuous_snd |>.mul
          (continuous_const.sub (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
    · exact (walk_continuous 1 (e.1.1 ++ [k])).comp
        (continuous_subtype_val.comp continuous_snd |>.mul
          (continuous_const.add (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
  refine (hcon.continuousAt.continuousWithinAt).congr ?_ ?_
  · rintro ⟨⟨e'', k'', s''⟩, τ''⟩ ⟨he'', hk''⟩
    subst he''; subst hk''; rfl
  · subst he'; subst hk'; rfl

instance : ContractibleSpace Tree3 := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨vtx 1, ⟨{
    toFun := fun x =>
      contractT3 (x.2, ⟨1 - (x.1 : ℝ), by linarith [x.1.2.2], by linarith [x.1.2.1]⟩)
    continuous_toFun := contractT3_continuous.comp
      (continuous_snd.prodMk (Continuous.subtype_mk
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _))
    map_zero_left := fun x => by
      refine Quotient.inductionOn x fun p => ?_
      dsimp only [ContinuousMap.id_apply]
      have h1 : (⟨1 - ((0 : I) : ℝ), by linarith [(0 : I).2.2],
          by linarith [(0 : I).2.1]⟩ : I) = 1 :=
        Subtype.ext (by simp)
      change contractRaw p ⟨1 - ((0 : I) : ℝ), by linarith [(0 : I).2.2],
        by linarith [(0 : I).2.1]⟩ = Quotient.mk tree3Setoid p
      rw [h1, contractRaw_one]
    map_one_left := fun x => by
      refine Quotient.inductionOn x fun p => ?_
      dsimp only [ContinuousMap.const_apply]
      have h0 : (⟨1 - ((1 : I) : ℝ), by linarith [(1 : I).2.2],
          by linarith [(1 : I).2.1]⟩ : I) = 0 :=
        Subtype.ext (by simp)
      change contractRaw p ⟨1 - ((1 : I) : ℝ), by linarith [(1 : I).2.2],
        by linarith [(1 : I).2.1]⟩ = vtx 1
      rw [h0]
      unfold contractRaw
      simp only [Set.Icc.coe_zero, zero_mul]
      split_ifs <;> exact walk_le_zero 1 _ le_rfl
  }⟩⟩


-- ============================================================
-- Primitive cube root of unity ζ₃ and U1, U2 validity
-- ============================================================

noncomputable def zeta3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma zeta3_cubed : zeta3 ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  apply Complex.ext
  · simp [zeta3, pow_succ, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hsq]; norm_num
  · simp [zeta3, pow_succ, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hcb]; ring

lemma zeta3_ne_zero : zeta3 ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num [zeta3] at this

lemma zeta3_pow_inj : Function.Injective (fun j : Fin 3 => zeta3 ^ (j : ℕ)) := by
  intro a b hab
  have hsq : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; have := congrArg Complex.re hab; norm_num [zeta3] at this
  · exfalso; have := congrArg Complex.re hab
    simp [zeta3, pow_succ, Complex.mul_re] at this; nlinarith
  · exfalso; have := congrArg Complex.re hab; norm_num [zeta3] at this
  · rfl
  · exfalso; have := congrArg Complex.im hab
    simp [zeta3, pow_succ, Complex.mul_im] at this; nlinarith
  · exfalso; have := congrArg Complex.re hab
    simp [zeta3, pow_succ, Complex.mul_re] at this; nlinarith
  · exfalso; have := congrArg Complex.im hab
    simp [zeta3, pow_succ, Complex.mul_im] at this; nlinarith
  · rfl

lemma mkP1_eq_iff (v w : NonzeroVec2) :
    mkP1 v = mkP1 w ↔ ∃ c : ℂ, c ≠ 0 ∧ v.1 = c • w.1 :=
  Quotient.eq (r := p1Setoid)

lemma mkP1_aff_inj {a b : ℂ} (h : mkP1 ⟨(a, 1), by simp⟩ = mkP1 ⟨(b, 1), by simp⟩) : a = b := by
  rcases (mkP1_eq_iff _ _).mp h with ⟨c, _, hEq⟩
  have h1 : a = c * b := congrArg Prod.fst hEq
  have h2 : (1 : ℂ) = c * 1 := congrArg Prod.snd hEq
  rw [mul_one] at h2; rw [← h2, one_mul] at h1; exact h1

lemma vanishesAt_iff_of_multiHomog {d : ℕ} {F : MvPolynomial (Fin d × Fin 2) ℂ} {m : Fin d → ℕ}
    (hm : IsMultiHomogeneous F m) {p : Fin d → P1C} (v : Fin d → NonzeroVec2)
    (hv : ∀ i, mkP1 (v i) = p i) :
    VanishesAt F p ↔ evalPairs F (fun i => (v i).1) = 0 := by
  constructor
  · intro h; exact h v hv
  · intro h0 w hw
    have hc : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ (w i).1 = c • (v i).1 := fun i =>
      (mkP1_eq_iff (w i) (v i)).mp ((hw i).trans (hv i).symm)
    choose c _ hcv using hc
    have : (fun i => (w i).1) = (fun i => c i • (v i).1) := funext hcv
    rw [this, hm c (fun i => (v i).1), h0, mul_zero]

noncomputable def F1 : MvPolynomial (Fin 1 × Fin 2) ℂ :=
  MvPolynomial.X (0, 0) ^ 2 * MvPolynomial.X (0, 1) -
  MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) ^ 2

lemma F1_eval (v : Fin 1 → ℂ × ℂ) :
    evalPairs F1 v = (v 0).1 ^ 2 * (v 0).2 - (v 0).1 * (v 0).2 ^ 2 := by
  simp [F1, evalPairs]

lemma F1_homog : IsMultiHomogeneous F1 ![3] := by
  intro c v
  simp only [F1_eval, Fin.prod_univ_one, Matrix.cons_val_zero, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

noncomputable def U1 : P1ArtinGood 1 :=
  .step .base F1 ![3] F1_homog (by decide)

def u1Root : Fin 3 → P1C
  | 0 => mkP1 ⟨(0, 1), by simp⟩
  | 1 => mkP1 ⟨(1, 0), by simp⟩
  | 2 => mkP1 ⟨(1, 1), by simp⟩

lemma U1_valid : U1.IsValid := by
  refine ⟨trivial, fun b _ => ?_⟩
  constructor
  · refine ⟨mkP1 ⟨(2, 1), by simp⟩, ?_⟩
    have hv : ∀ i : Fin 1, mkP1 ((fun _ : Fin 1 => ⟨(2, 1), by simp⟩) i) =
        Fin.snoc (α := fun _ => P1C) b (mkP1 ⟨(2, 1), by simp⟩) i := by
      intro i; fin_cases i; simp [Fin.snoc]
    rw [vanishesAt_iff_of_multiHomog F1_homog _ hv, F1_eval]
    norm_num
  · change ∃ r : Fin 3 → P1C, Function.Injective r ∧ ∀ j, VanishesAt F1 (Fin.snoc b (r j))
    refine ⟨u1Root, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; rcases (mkP1_eq_iff _ _).mp hij with ⟨c, _, h⟩
        have h2 : (1 : ℂ) = c * 0 := congrArg Prod.snd h; norm_num at h2
      · exfalso; exact (by norm_num : (0 : ℂ) ≠ 1) (mkP1_aff_inj hij)
      · exfalso; rcases (mkP1_eq_iff _ _).mp hij with ⟨c, hc, h⟩
        have h2 : (0 : ℂ) = c * 1 := congrArg Prod.snd h; exact hc (by simpa using h2.symm)
      · rfl
      · exfalso; rcases (mkP1_eq_iff _ _).mp hij with ⟨c, hc, h⟩
        have h2 : (0 : ℂ) = c * 1 := congrArg Prod.snd h; exact hc (by simpa using h2.symm)
      · exfalso; exact (by norm_num : (1 : ℂ) ≠ 0) (mkP1_aff_inj hij)
      · exfalso; rcases (mkP1_eq_iff _ _).mp hij with ⟨c, _, h⟩
        have h2 : (1 : ℂ) = c * 0 := congrArg Prod.snd h; norm_num at h2
      · rfl
    · intro j
      fin_cases j
      · have hv : ∀ i : Fin 1, mkP1 ((fun _ : Fin 1 => ⟨(0, 1), by simp⟩) i) =
            Fin.snoc (α := fun _ => P1C) b (u1Root 0) i := by
          intro i; fin_cases i; simp [u1Root, Fin.snoc]
        exact (vanishesAt_iff_of_multiHomog F1_homog _ hv).mpr (by rw [F1_eval]; norm_num)
      · have hv : ∀ i : Fin 1, mkP1 ((fun _ : Fin 1 => ⟨(1, 0), by simp⟩) i) =
            Fin.snoc (α := fun _ => P1C) b (u1Root 1) i := by
          intro i; fin_cases i; simp [u1Root, Fin.snoc]
        exact (vanishesAt_iff_of_multiHomog F1_homog _ hv).mpr (by rw [F1_eval]; norm_num)
      · have hv : ∀ i : Fin 1, mkP1 ((fun _ : Fin 1 => ⟨(1, 1), by simp⟩) i) =
            Fin.snoc (α := fun _ => P1C) b (u1Root 2) i := by
          intro i; fin_cases i; simp [u1Root, Fin.snoc]
        exact (vanishesAt_iff_of_multiHomog F1_homog _ hv).mpr (by rw [F1_eval]; norm_num)

noncomputable def F2 : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) ^ 3 -
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) ^ 3

lemma F2_eval (v : Fin 2 → ℂ × ℂ) :
    evalPairs F2 v = (v 0).2 * (v 1).1 ^ 3 - (v 0).1 * (v 1).2 ^ 3 := by
  simp [F2, evalPairs]

lemma F2_homog : IsMultiHomogeneous F2 ![1, 3] := by
  intro c v
  simp only [F2_eval, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

noncomputable def U2 : P1ArtinGood 2 :=
  .step U1 F2 ![1, 3] F2_homog (by decide)

lemma U1_mem_iff (p : Fin 1 → P1C) (w : NonzeroVec2) (hw : mkP1 w = p 0) :
    p ∈ U1.carrier ↔ w.1.1 ≠ 0 ∧ w.1.2 ≠ 0 ∧ w.1.1 ≠ w.1.2 := by
  have hv : ∀ i : Fin 1, mkP1 ((fun _ : Fin 1 => w) i) = p i := fun i => by fin_cases i; exact hw
  change True ∧ ¬ VanishesAt F1 p ↔ _
  rw [true_and, vanishesAt_iff_of_multiHomog F1_homog (fun _ => w) hv, F1_eval]
  have hfac : w.1.1 ^ 2 * w.1.2 - w.1.1 * w.1.2 ^ 2 = w.1.1 * w.1.2 * (w.1.1 - w.1.2) := by ring
  rw [hfac]
  simp [mul_eq_zero, sub_eq_zero, not_or, and_assoc]

lemma U2_valid : U2.IsValid := by
  refine ⟨U1_valid, fun b hb => ?_⟩
  obtain ⟨w, hw⟩ := Quotient.exists_rep (b 0)
  have hwn := (U1_mem_iff b w hw).mp hb
  constructor
  · refine ⟨mkP1 ⟨(0, 1), by simp⟩, ?_⟩
    have hv : ∀ i : Fin 2, mkP1 ((![w, ⟨(0, 1), by simp⟩] : Fin 2 → NonzeroVec2) i) =
        Fin.snoc (α := fun _ => P1C) b (mkP1 ⟨(0, 1), by simp⟩) i := by
      intro i; fin_cases i
      · exact hw
      · simp [Fin.snoc]
    rw [vanishesAt_iff_of_multiHomog F2_homog _ hv, F2_eval]
    simp [hwn.1]
  · let t0 : ℂ := w.1.1 / w.1.2
    have ht0 : t0 ≠ 0 := div_ne_zero hwn.1 hwn.2.1
    let r0 : ℂ := Complex.exp (Complex.log t0 / 3)
    have hr0_ne : r0 ≠ 0 := Complex.exp_ne_zero _
    have hr0_cube : r0 ^ 3 = t0 := by
      rw [show r0 ^ 3 = Complex.exp (3 * (Complex.log t0 / 3)) from (Complex.exp_nat_mul _ 3).symm]
      rw [show (3 : ℂ) * (Complex.log t0 / 3) = Complex.log t0 by ring, Complex.exp_log ht0]
    let r : Fin 3 → P1C := fun j => mkP1 ⟨(r0 * zeta3 ^ (j : ℕ), 1), by simp⟩
    refine ⟨r, ?_, ?_⟩
    · intro i j hij
      exact zeta3_pow_inj (mul_left_cancel₀ hr0_ne (mkP1_aff_inj hij))
    · intro j
      have hv : ∀ i : Fin 2,
          mkP1 ((![w, ⟨(r0 * zeta3 ^ (j : ℕ), 1), by simp⟩] : Fin 2 → NonzeroVec2) i) =
          Fin.snoc (α := fun _ => P1C) b (r j) i := by
        intro i; fin_cases i
        · exact hw
        · simp [r, Fin.snoc]
      rw [vanishesAt_iff_of_multiHomog F2_homog _ hv, F2_eval]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, mul_pow, hr0_cube]
      have hz : (zeta3 ^ (j : ℕ)) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zeta3_cubed, one_pow]
      rw [hz, mul_one]
      simp [t0, mul_div_cancel₀ _ hwn.2.1]

-- ============================================================
-- Affine model U2Aff ≃ₜ U2.carrier
-- ============================================================

abbrev U1Aff : Type := { t : ℂ // t ≠ 0 ∧ t ≠ 1 }

def FiberGood (t : ℂ) (z : P1C) : Prop :=
  ∀ v : NonzeroVec2, mkP1 v = z → v.1.1 ^ 3 ≠ t * v.1.2 ^ 3

abbrev U2Aff : Type := { p : U1Aff × P1C // FiberGood p.1.1 p.2 }

noncomputable def p1Ratio : P1C → ℂ :=
  Quotient.lift (fun v : NonzeroVec2 => v.1.1 / v.1.2) fun v w ⟨c, hc, h⟩ => by
    have h1 : v.1.1 = c * w.1.1 := congrArg Prod.fst h
    have h2 : v.1.2 = c * w.1.2 := congrArg Prod.snd h
    simp only [h1, h2]
    exact mul_div_mul_left _ _ hc

lemma continuousOn_p1Ratio : ContinuousOn p1Ratio { p : P1C | p ≠ mkP1 ⟨(1, 0), by simp⟩ } := by
  let S : Set P1C := { p : P1C | p ≠ mkP1 ⟨(1, 0), by simp⟩ }
  have hpre : (Quotient.mk p1Setoid) ⁻¹' S = { v : NonzeroVec2 | v.1.2 ≠ 0 } := by
    ext v
    change mkP1 v ≠ mkP1 ⟨(1, 0), by simp⟩ ↔ v.1.2 ≠ 0
    rw [ne_eq, mkP1_eq_iff]
    constructor
    · intro h hv2
      have hv1 : v.1.1 ≠ 0 := fun h0 => v.2 (Prod.ext h0 hv2)
      exact h ⟨v.1.1, hv1, Prod.ext (by simp) (by simp [hv2])⟩
    · rintro hv2 ⟨c, _, hc⟩
      have : v.1.2 = c * 0 := congrArg Prod.snd hc
      exact hv2 (by simpa using this)
  have hopen : IsOpen S := by
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    change IsOpen (Quotient.mk p1Setoid ⁻¹' S)
    rw [hpre]
    exact isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : Topology.IsQuotientMap (S.restrictPreimage (Quotient.mk p1Setoid)) :=
    isQuotientMap_quotient_mk'.restrictPreimage_isOpen hopen
  have hq2 : Topology.IsQuotientMap
      (S.restrictPreimage (Quotient.mk p1Setoid) ∘ (Homeomorph.setCongr hpre.symm)) :=
    hq.comp (Homeomorph.setCongr hpre.symm).isQuotientMap
  rw [hq2.continuous_iff]
  change Continuous (fun v : { v : NonzeroVec2 // v.1.2 ≠ 0 } => v.1.1.1 / v.1.1.2)
  exact Continuous.div (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun v => v.2)

noncomputable def u2HomeoAff : U2.carrier ≃ₜ U2Aff where
  toFun p :=
    let t := p1Ratio (p.1 0)
    ⟨(⟨t, by
        obtain ⟨w, hw⟩ := Quotient.exists_rep (p.1 0)
        have hwn := (U1_mem_iff (fun i : Fin 1 => p.1 i.castSucc) w hw).mp p.2.1
        have ht : t = w.1.1 / w.1.2 := by simp [t, ← hw, p1Ratio]
        rw [ht]
        exact ⟨div_ne_zero hwn.1 hwn.2.1, fun h => hwn.2.2 ((div_eq_one_iff_eq hwn.2.1).mp h)⟩⟩,
      p.1 1),
     by
      obtain ⟨w, hw⟩ := Quotient.exists_rep (p.1 0)
      have hwn := (U1_mem_iff (fun i : Fin 1 => p.1 i.castSucc) w hw).mp p.2.1
      intro v hv
      have hv2 : ∀ i : Fin 2, mkP1 (![w, v] i) = p.1 i := fun i => by fin_cases i <;> assumption
      have hnv : ¬ VanishesAt F2 p.1 := p.2.2
      rw [vanishesAt_iff_of_multiHomog F2_homog (![w, v]) hv2, F2_eval] at hnv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnv
      have ht : t = w.1.1 / w.1.2 := by simp [t, ← hw, p1Ratio]
      change v.1.1 ^ 3 ≠ t * v.1.2 ^ 3
      rw [ht]
      intro heq
      apply hnv
      have : w.1.2 * v.1.1 ^ 3 = w.1.2 * (w.1.1 / w.1.2 * v.1.2 ^ 3) := congrArg (w.1.2 * ·) heq
      rw [← mul_assoc, mul_div_cancel₀ _ hwn.2.1] at this
      exact sub_eq_zero.mpr this⟩
  invFun q :=
    ⟨![mkP1 ⟨(q.1.1.1, 1), by simp⟩, q.1.2],
     ⟨by
        have hw : mkP1 ⟨(q.1.1.1, 1), by simp⟩ =
            (fun i : Fin 1 => ![mkP1 ⟨(q.1.1.1, 1), by simp⟩, q.1.2] i.castSucc) 0 := rfl
        rw [U1_mem_iff _ _ hw]
        exact ⟨q.1.1.2.1, one_ne_zero, q.1.1.2.2⟩,
      by
        obtain ⟨v, hv⟩ := Quotient.exists_rep q.1.2
        have hv2 : ∀ i : Fin 2, mkP1 (![⟨(q.1.1.1, 1), by simp⟩, v] i) =
            ![mkP1 ⟨(q.1.1.1, 1), by simp⟩, q.1.2] i := fun i => by fin_cases i; rfl; exact hv
        rw [vanishesAt_iff_of_multiHomog F2_homog _ hv2, F2_eval]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, sub_eq_zero]
        exact q.2 v hv⟩⟩
  left_inv p := by
    apply Subtype.ext; funext i; fin_cases i
    · obtain ⟨w, hw⟩ := Quotient.exists_rep (p.1 0)
      have hwn := (U1_mem_iff (fun i : Fin 1 => p.1 i.castSucc) w hw).mp p.2.1
      have hrat : p1Ratio (p.1 0) = w.1.1 / w.1.2 := by rw [← hw]; rfl
      change mkP1 ⟨(p1Ratio (p.1 0), 1), _⟩ = p.1 0
      have hv_eq : (⟨(p1Ratio (p.1 0), 1), by simp⟩ : NonzeroVec2) =
          ⟨(w.1.1 / w.1.2, 1), by simp⟩ := Subtype.ext (Prod.ext hrat rfl)
      rw [hv_eq, ← hw]
      apply Quotient.sound
      exact ⟨(w.1.2)⁻¹, inv_ne_zero hwn.2.1,
        Prod.ext (by simp [div_eq_inv_mul]) (by simp [hwn.2.1])⟩
    · rfl
  right_inv q := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; simp [p1Ratio, mkP1]
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk ?_ _
      have hmem : ∀ p : U2.carrier, p.1 0 ∈ { x : P1C | x ≠ mkP1 ⟨(1, 0), by simp⟩ } := by
        intro p
        obtain ⟨w, hw⟩ := Quotient.exists_rep (p.1 0)
        have hwn := (U1_mem_iff (fun i : Fin 1 => p.1 i.castSucc) w hw).mp p.2.1
        rw [← hw]; intro h
        rcases (mkP1_eq_iff w ⟨(1, 0), by simp⟩).mp h with ⟨c, _, hc⟩
        have : w.1.2 = c * 0 := congrArg Prod.snd hc
        exact hwn.2.1 (by simpa using this)
      exact continuousOn_p1Ratio.comp_continuous
        ((continuous_apply 0).comp continuous_subtype_val) hmem
    · exact (continuous_apply 1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_quot_mk.comp (Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          continuous_const) _)
    · exact continuous_snd.comp continuous_subtype_val

-- ============================================================
-- Deformation retraction helper + FundamentalGroup transport
-- ============================================================

def homotopyEquivOfDeformRetract {X : Type*} [TopologicalSpace X] {S : Set X}
    (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ S)
    (hS : ∀ x ∈ S, H (1, x) = x) : X ≃ₕ S where
  toFun := ⟨fun x => ⟨H (1, x), h1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨{
    toFun := fun p => H (⟨1 - (p.1 : ℝ), by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, p.2)
    continuous_toFun := H.continuous.comp
      ((Continuous.subtype_mk
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _).prodMk
        continuous_snd)
    map_zero_left := fun x => by
      have : (⟨1 - ((0 : I) : ℝ), by linarith [(0 : I).2.2], by linarith [(0 : I).2.1]⟩ : I) = 1 :=
        Subtype.ext (by simp)
      dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [this]
    map_one_left := fun x => by
      have : (⟨1 - ((1 : I) : ℝ), by linarith [(1 : I).2.2], by linarith [(1 : I).2.1]⟩ : I) = 0 :=
        Subtype.ext (by simp)
      dsimp only [ContinuousMap.id_apply]
      rw [this, h0]
  }⟩
  right_inv := ⟨{
    toFun := fun p => p.2
    continuous_toFun := continuous_snd
    map_zero_left := fun x => (Subtype.ext (hS x.1 x.2)).symm
    map_one_left := fun _ => rfl
  }⟩

noncomputable def fundamentalGroupEquivOfHomotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (he : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (he x) :=
  let eqv := FundamentalGroupoidFunctor.equivOfHomotopyEquiv he
  MulEquiv.ofBijective (eqv.functor.mapEnd (FundamentalGroupoid.mk x))
    ⟨fun _ _ h => eqv.fullyFaithfulFunctor.map_injective h,
     fun g => ⟨eqv.fullyFaithfulFunctor.preimage g, eqv.fullyFaithfulFunctor.map_preimage g⟩⟩

-- ============================================================
-- Step 1 & Step 2: Retracting U2Aff ≃ₕ U2Disk ≃ₕ U2Base
-- ============================================================

lemma isOpenMap_mkP1 : IsOpenMap (Quotient.mk p1Setoid) := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  change IsOpen (Quotient.mk p1Setoid ⁻¹' (Quotient.mk p1Setoid '' U))
  have hsat : Quotient.mk p1Setoid ⁻¹' (Quotient.mk p1Setoid '' U) =
      ⋃ (c : { c : ℂ // c ≠ 0 }),
        (fun v : NonzeroVec2 => (⟨c.1 • v.1, smul_ne_zero c.2 v.2⟩ : NonzeroVec2)) ⁻¹' U := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hEq⟩
      rcases (mkP1_eq_iff w v).mp hEq with ⟨c, hc, hcv⟩
      have hvw : (⟨c • v.1, smul_ne_zero hc v.2⟩ : NonzeroVec2) = w := Subtype.ext hcv.symm
      exact ⟨⟨c, hc⟩, by simpa [hvw] using hw⟩
    · rintro ⟨⟨c, hc⟩, hmem⟩
      refine ⟨⟨c • v.1, smul_ne_zero hc v.2⟩, hmem, Quotient.sound ⟨c, hc, rfl⟩⟩
  rw [hsat]
  exact isOpen_iUnion fun c => hU.preimage
    (((continuous_const (y := c.1)).smul continuous_subtype_val).subtype_mk _)

def scaleP1 (c : ℂ) (hc : c ≠ 0) : P1C → P1C :=
  Quotient.lift (fun v : NonzeroVec2 =>
      mkP1 ⟨(c * v.1.1, v.1.2), fun h => by
        have h1 : v.1.1 = 0 :=
          (mul_eq_zero.mp (show c * v.1.1 = 0 from congrArg Prod.fst h)).resolve_left hc
        have h2 : v.1.2 = 0 := congrArg Prod.snd h
        exact v.2 (Prod.ext h1 h2)⟩)
    fun v w ⟨d, hd, h⟩ => by
      apply Quotient.sound
      refine ⟨d, hd, Prod.ext ?_ ?_⟩
      · have h1 : v.1.1 = d * w.1.1 := congrArg Prod.fst h
        change c * v.1.1 = d * (c * w.1.1); rw [h1]; ring
      · change v.1.2 = d * w.1.2; exact congrArg Prod.snd h

lemma scaleP1_one (z : P1C) : scaleP1 1 one_ne_zero z = z :=
  Quotient.inductionOn z fun v => by simp [scaleP1, mkP1]

lemma scaleP1_continuous {X : Type*} [TopologicalSpace X] {f : X → ℂ} {g : X → P1C}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, f x ≠ 0) :
    Continuous (fun x => scaleP1 (f x) (hf0 x) (g x)) := by
  let F : { c : ℂ // c ≠ 0 } × P1C → P1C := fun p => scaleP1 p.1.1 p.1.2 p.2
  have hq : Topology.IsQuotientMap
      (Prod.map (id : { c : ℂ // c ≠ 0 } → _) (Quotient.mk p1Setoid)) :=
    (IsOpenMap.id.prodMap isOpenMap_mkP1).isQuotientMap
      (continuous_id.prodMap continuous_quot_mk)
      (Function.surjective_id.prodMap Quotient.mk_surjective)
  have hF : Continuous F := by
    rw [hq.continuous_iff]
    change Continuous (fun p : { c : ℂ // c ≠ 0 } × NonzeroVec2 =>
      mkP1 ⟨(p.1.1 * p.2.1.1, p.2.1.2), _⟩)
    refine continuous_quot_mk.comp (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  exact hF.comp ((hf.subtype_mk hf0).prodMk hg)

lemma fiberGood_scaleP1 {t t' c : ℂ} (hc : c ≠ 0) (hc3 : c ^ 3 = t' / t) (ht : t ≠ 0)
    {z : P1C} (hz : FiberGood t z) : FiberGood t' (scaleP1 c hc z) := by
  refine Quotient.inductionOn z (fun v => ?_) hz
  intro hv w hw
  rcases (mkP1_eq_iff w ⟨(c * v.1.1, v.1.2), _⟩).mp hw with ⟨d, hd, hdw⟩
  have h1 : w.1.1 = d * (c * v.1.1) := congrArg Prod.fst hdw
  have h2 : w.1.2 = d * v.1.2 := congrArg Prod.snd hdw
  rw [h1, h2]
  intro heq
  apply hv v rfl
  have h3 : d ^ 3 * (c ^ 3 * v.1.1 ^ 3) = d ^ 3 * (t' * v.1.2 ^ 3) := by linear_combination heq
  have h4 : c ^ 3 * v.1.1 ^ 3 = t' * v.1.2 ^ 3 := mul_left_cancel₀ (pow_ne_zero 3 hd) h3
  rw [hc3, div_mul_eq_mul_div, div_eq_iff ht] at h4
  have ht' : t' ≠ 0 := by
    intro h0; rw [h0, zero_div] at hc3; exact pow_ne_zero 3 hc hc3
  exact mul_left_cancel₀ ht' (by linear_combination h4)

-- Retraction 1: U2Aff ≃ₕ U2Disk (pull |t - 1/2| > 1 radially to |t - 1/2| = 1)
abbrev U2Disk : Type := { p : U2Aff // ‖p.1.1.1 - 1 / 2‖ ≤ 1 }

noncomputable def hDiskBase (τ : I) (t : ℂ) : ℂ :=
  (1 / 2 : ℂ) + (((1 - (τ : ℝ)) + (τ : ℝ) / max 1 ‖t - 1 / 2‖ : ℝ) : ℂ) * (t - 1 / 2)

lemma hDiskBase_mem_u1 (τ : I) {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    hDiskBase τ t ≠ 0 ∧ hDiskBase τ t ≠ 1 := by
  by_cases hd : ‖t - 1 / 2‖ ≤ 1
  · have hm : max 1 ‖t - 1 / 2‖ = 1 := max_eq_left hd
    have heq : hDiskBase τ t = t := by rw [hDiskBase, hm]; simp
    rw [heq]; exact ⟨ht0, ht1⟩
  · push Not at hd
    have hm : max 1 ‖t - 1 / 2‖ = ‖t - 1 / 2‖ := max_eq_right (le_of_lt hd)
    have hcoeff : 1 ≤ ((1 - (τ : ℝ)) + (τ : ℝ) / ‖t - 1 / 2‖) * ‖t - 1 / 2‖ := by
      have hpos : (0 : ℝ) < ‖t - 1 / 2‖ := by linarith
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
      nlinarith [τ.2.1, τ.2.2, hd]
    have hnorm : 1 ≤ ‖hDiskBase τ t - 1 / 2‖ := by
      rw [hDiskBase, hm, add_sub_cancel_left, norm_mul, Complex.norm_real]
      have hnn : 0 ≤ (1 - (τ : ℝ)) + (τ : ℝ) / ‖t - 1 / 2‖ := by
        have hpos : (0 : ℝ) < ‖t - 1 / 2‖ := by linarith
        positivity [sub_nonneg.mpr τ.2.2, τ.2.1]
      rw [Real.norm_of_nonneg hnn]
      exact hcoeff
    constructor
    · intro h0; rw [h0] at hnorm; norm_num at hnorm
    · intro h1; rw [h1] at hnorm
      have : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by norm_num
      linarith

lemma hDiskBase_div_slitPlane (τ : I) {t : ℂ} (ht0 : t ≠ 0) :
    hDiskBase τ t / t ∈ Complex.slitPlane := by
  by_cases hτ0 : (τ : ℝ) = 0
  · have heq : hDiskBase τ t = t := by simp [hDiskBase, hτ0]
    rw [heq, div_self ht0]; left; norm_num
  by_cases hd : ‖t - 1 / 2‖ ≤ 1
  · have hm : max 1 ‖t - 1 / 2‖ = 1 := max_eq_left hd
    have heq : hDiskBase τ t = t := by rw [hDiskBase, hm]; simp
    rw [heq, div_self ht0]; left; norm_num
  · push Not at hd
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := lt_of_le_of_ne τ.2.1 (Ne.symm hτ0)
    have hm : max 1 ‖t - 1 / 2‖ = ‖t - 1 / 2‖ := max_eq_right (le_of_lt hd)
    let c : ℝ := (1 - (τ : ℝ)) + (τ : ℝ) / ‖t - 1 / 2‖
    have hc_pos : 0 < c := by
      have hpos : (0 : ℝ) < ‖t - 1 / 2‖ := by linarith
      have : 0 < (τ : ℝ) / ‖t - 1 / 2‖ := div_pos hτ_pos hpos
      linarith [τ.2.2]
    have hc_lt_one : c < 1 := by
      have hpos : (0 : ℝ) < ‖t - 1 / 2‖ := by linarith
      have : (τ : ℝ) / ‖t - 1 / 2‖ < (τ : ℝ) := by
        rw [div_lt_iff₀ hpos]; nlinarith
      dsimp only [c]; linarith
    have hcoeff : 1 ≤ c * ‖t - 1 / 2‖ := by
      have hpos : (0 : ℝ) < ‖t - 1 / 2‖ := by linarith
      dsimp only [c]; rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
      nlinarith [τ.2.1, τ.2.2, hd]
    rw [Complex.mem_slitPlane_iff]
    by_cases him : t.im = 0
    · left
      have ht_eq : t = (t.re : ℂ) := Complex.ext rfl (by simp [him])
      have hnorm_abs : ‖t - 1 / 2‖ = |t.re - 1 / 2| := by
        have hsub : t - 1 / 2 = ((t.re - 1 / 2 : ℝ) : ℂ) := by
          conv_lhs => rw [ht_eq]
          push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hre_ge : 1 < |t.re - 1 / 2| := by linarith
      have hdb : hDiskBase τ t = ((1 / 2 + c * (t.re - 1 / 2) : ℝ) : ℂ) := by
        rw [hDiskBase, hm]
        have h1 : (((1 - (τ : ℝ)) + (τ : ℝ) / ‖t - 1 / 2‖ : ℝ) : ℂ) = (c : ℂ) := rfl
        rw [h1]
        conv_lhs => rw [ht_eq]
        push_cast; ring
      have hdiv_eq : hDiskBase τ t / t = (((1 / 2 + c * (t.re - 1 / 2)) / t.re : ℝ) : ℂ) := by
        rw [hdb, Complex.ofReal_div]
        conv_lhs => rhs; rw [ht_eq]
      rw [hdiv_eq, Complex.ofReal_re]
      rcases lt_or_gt_of_ne
        (show t.re - 1 / 2 ≠ 0 by intro h; rw [h] at hre_ge; norm_num at hre_ge) with hneg | hpos
      · have hle : t.re - 1 / 2 < -1 := by rw [abs_of_neg hneg] at hre_ge; linarith
        have hnum : 1 / 2 + c * (t.re - 1 / 2) < 0 := by
          have : ‖t - 1 / 2‖ = -(t.re - 1 / 2) := by rw [hnorm_abs, abs_of_neg hneg]
          nlinarith
        exact div_pos_of_neg_of_neg hnum (by linarith)
      · have hgt : 1 < t.re - 1 / 2 := by rw [abs_of_pos hpos] at hre_ge; linarith
        exact div_pos (by nlinarith) (by linarith)
    · right
      have hdb_eq : hDiskBase τ t = 1 / 2 + (c : ℂ) * (t - 1 / 2) := by rw [hDiskBase, hm]
      have hdb_im : (hDiskBase τ t).im = c * t.im := by rw [hdb_eq]; simp
      have hdb_re : (hDiskBase τ t).re = 1 / 2 + c * (t.re - 1 / 2) := by rw [hdb_eq]; simp
      rw [Complex.div_im, hdb_im, hdb_re, ← sub_div]
      have hnsq : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht0
      have hnum : c * t.im * t.re - (1 / 2 + c * (t.re - 1 / 2)) * t.im =
          (c - 1) / 2 * t.im := by ring
      rw [hnum]
      exact div_ne_zero (mul_ne_zero (div_ne_zero (ne_of_lt (sub_neg.mpr hc_lt_one)) (by norm_num))
        him) (ne_of_gt hnsq)

lemma exp_log_div_three_cubed {w : ℂ} (hw : w ≠ 0) :
    (Complex.exp (Complex.log w / 3)) ^ 3 = w := by
  rw [← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (Complex.log w / 3) = Complex.log w by push_cast; ring,
    Complex.exp_log hw]

noncomputable def u2AffEquivDisk : U2Aff ≃ₕ U2Disk := by
  let S : Set U2Aff := { p | ‖p.1.1.1 - 1 / 2‖ ≤ 1 }
  let lam : I × U2Aff → ℂ := fun q =>
    Complex.exp (Complex.log (hDiskBase q.1 q.2.1.1.1 / q.2.1.1.1) / 3)
  have hBase_cont : Continuous (fun q : I × U2Aff => hDiskBase q.1 q.2.1.1.1) := by
    unfold hDiskBase
    have ht : Continuous (fun q : I × U2Aff => q.2.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hτ : Continuous (fun q : I × U2Aff => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hmax : Continuous (fun q : I × U2Aff => max (1 : ℝ) ‖q.2.1.1.1 - 1 / 2‖) :=
      continuous_const.max (ht.sub continuous_const).norm
    have hmax_ne : ∀ q : I × U2Aff, max (1 : ℝ) ‖q.2.1.1.1 - 1 / 2‖ ≠ 0 :=
      fun q => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact continuous_const.add
      ((Complex.continuous_ofReal.comp ((continuous_const.sub hτ).add (hτ.div hmax hmax_ne))).mul
        (ht.sub continuous_const))
  have hlam_cont : Continuous lam := by
    have ht : Continuous (fun q : I × U2Aff => q.2.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hdiv : Continuous (fun q : I × U2Aff => hDiskBase q.1 q.2.1.1.1 / q.2.1.1.1) :=
      hBase_cont.div ht (fun q => q.2.1.1.2.1)
    have hlog : Continuous
        (fun q : I × U2Aff => Complex.log (hDiskBase q.1 q.2.1.1.1 / q.2.1.1.1)) :=
      continuous_iff_continuousAt.mpr fun q =>
        ContinuousAt.comp (g := Complex.log)
          (f := fun r : I × U2Aff => hDiskBase r.1 r.2.1.1.1 / r.2.1.1.1)
          (continuousAt_clog (hDiskBase_div_slitPlane q.1 q.2.1.1.2.1))
          hdiv.continuousAt
    exact Complex.continuous_exp.comp (hlog.div_const 3)
  let H : C(I × U2Aff, U2Aff) := {
    toFun := fun q =>
      ⟨(⟨hDiskBase q.1 q.2.1.1.1, hDiskBase_mem_u1 q.1 q.2.1.1.2.1 q.2.1.1.2.2⟩,
        scaleP1 (lam q) (Complex.exp_ne_zero _) q.2.1.2),
       fiberGood_scaleP1 (Complex.exp_ne_zero _)
         (exp_log_div_three_cubed (div_ne_zero
           (hDiskBase_mem_u1 q.1 q.2.1.1.2.1 q.2.1.1.2.2).1 q.2.1.1.2.1))
         q.2.1.1.2.1 q.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk (hBase_cont.subtype_mk _) ?_) _
      exact scaleP1_continuous hlam_cont
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
        (fun q => Complex.exp_ne_zero _)
  }
  refine homotopyEquivOfDeformRetract (S := S) H ?_ ?_ ?_
  · intro x
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; simp [H, hDiskBase]
    · have hbase0 : hDiskBase 0 x.1.1.1 = x.1.1.1 := by simp [hDiskBase]
      have hlam0 : lam (0, x) = 1 := by
        simp [lam, hbase0, div_self x.1.1.2.1, Complex.log_one]
      change scaleP1 (lam (0, x)) (Complex.exp_ne_zero _) x.1.2 = x.1.2
      simp only [hlam0, scaleP1_one]
  · intro x
    change ‖hDiskBase 1 x.1.1.1 - 1 / 2‖ ≤ 1
    by_cases hd : ‖x.1.1.1 - 1 / 2‖ ≤ 1
    · have hm : max 1 ‖x.1.1.1 - 1 / 2‖ = 1 := max_eq_left hd
      have : hDiskBase 1 x.1.1.1 = x.1.1.1 := by rw [hDiskBase, hm]; simp
      rw [this]; exact hd
    · push Not at hd
      have hm : max 1 ‖x.1.1.1 - 1 / 2‖ = ‖x.1.1.1 - 1 / 2‖ := max_eq_right (le_of_lt hd)
      have hpos : (0 : ℝ) < ‖x.1.1.1 - 1 / 2‖ := by linarith
      rw [hDiskBase, hm, add_sub_cancel_left, Set.Icc.coe_one, sub_self, zero_add, one_div,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
        inv_mul_cancel₀ (ne_of_gt hpos)]
  · intro x hx
    have hm : max 1 ‖x.1.1.1 - 1 / 2‖ = 1 := max_eq_left hx
    have hbase1 : hDiskBase 1 x.1.1.1 = x.1.1.1 := by rw [hDiskBase, hm]; simp
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; exact hbase1
    · have hlam1 : lam (1, x) = 1 := by
        simp [lam, hbase1, div_self x.1.1.2.1, Complex.log_one]
      change scaleP1 (lam (1, x)) (Complex.exp_ne_zero _) x.1.2 = x.1.2
      simp only [hlam1, scaleP1_one]

-- ============================================================
-- Retraction 2: U2Disk ≃ₕ U2Base (Theta graph base)
-- ============================================================

def ThetaBase : Set ℂ :=
  { t : ℂ | ‖t - 1 / 2‖ = 1 ∨ (t.re = 1 / 2 ∧ |t.im| ≤ 1) }

abbrev U2Base : Type := { p : U2Disk // p.1.1.1.1 ∈ ThetaBase }

noncomputable def ucBase (x y : ℝ) : ℝ :=
  2 * (Real.sqrt (4 * x ^ 2 + 3 * y ^ 2) - x) / 3

noncomputable def muBase (x y : ℝ) : ℝ :=
  max (2 * x) (ucBase x y)

lemma ucBase_pos {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < ucBase x y := by
  unfold ucBase
  have hpos : x ^ 2 < 4 * x ^ 2 + 3 * y ^ 2 := by
    rcases hxy with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx; nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy; nlinarith [sq_nonneg x]
  have hsq : |x| < Real.sqrt (4 * x ^ 2 + 3 * y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) hpos
  linarith [le_abs_self x]

lemma muBase_pos {t : ℂ} (ht : t ≠ 0) : 0 < muBase t.re t.im := by
  have hxy : t.re ≠ 0 ∨ t.im ≠ 0 := by
    by_contra h; push Not at h; exact ht (Complex.ext h.1 h.2)
  exact lt_of_lt_of_le (ucBase_pos hxy) (le_max_right _ _)

lemma ucBase_le_one_iff {t : ℂ} (hd : ‖t - 1 / 2‖ ≤ 1) :
    ucBase t.re t.im ≤ 1 ∧ (ucBase t.re t.im = 1 ↔ ‖t - 1 / 2‖ = 1) := by
  have hnormSq : (t.re - 1 / 2) ^ 2 + t.im ^ 2 ≤ 1 := by
    have h1 : ‖t - 1 / 2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (t - 1 / 2)]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simpa [Complex.sub_re, Complex.sub_im, sq] using h1
  have h3x : 0 < 3 + 2 * t.re := by nlinarith
  have hsqrt_nn : 0 ≤ 4 * t.re ^ 2 + 3 * t.im ^ 2 := by positivity
  have hsq : (2 * Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2)) ^ 2 ≤ (3 + 2 * t.re) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsqrt_nn]; nlinarith
  have hle : 2 * Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2) ≤ 3 + 2 * t.re := by
    nlinarith [Real.sqrt_nonneg (4 * t.re ^ 2 + 3 * t.im ^ 2)]
  constructor
  · unfold ucBase; linarith
  · constructor
    · intro heq
      have h2 : 2 * Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2) = 3 + 2 * t.re := by
        unfold ucBase at heq; linarith
      have hsqeq : (2 * Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2)) ^ 2 = (3 + 2 * t.re) ^ 2 := by
        rw [h2]
      rw [mul_pow, Real.sq_sqrt hsqrt_nn] at hsqeq
      have hnsq : (t.re - 1 / 2) ^ 2 + t.im ^ 2 = 1 := by nlinarith
      have hsqn : ‖t - 1 / 2‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simpa [Complex.sub_re, Complex.sub_im, sq] using hnsq
      nlinarith [norm_nonneg (t - 1 / 2)]
    · intro h1
      have hsqn : ‖t - 1 / 2‖ ^ 2 = 1 := by rw [h1]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsqn
      have hnsq : (t.re - 1 / 2) ^ 2 + t.im ^ 2 = 1 := by
        simpa [Complex.sub_re, Complex.sub_im, sq] using hsqn
      have hsqeq : (2 * Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2)) ^ 2 = (3 + 2 * t.re) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsqrt_nn]; nlinarith
      have h2 : 2 * Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2) = 3 + 2 * t.re := by
        nlinarith [Real.sqrt_nonneg (4 * t.re ^ 2 + 3 * t.im ^ 2)]
      unfold ucBase; linarith

lemma ucBase_quad (x y : ℝ) :
    3 * (ucBase x y) ^ 2 + 4 * x * ucBase x y = 4 * (x ^ 2 + y ^ 2) := by
  have hnn : 0 ≤ 4 * x ^ 2 + 3 * y ^ 2 := by positivity
  have hsq : Real.sqrt (4 * x ^ 2 + 3 * y ^ 2) ^ 2 = 4 * x ^ 2 + 3 * y ^ 2 := Real.sq_sqrt hnn
  unfold ucBase
  have hsub : (Real.sqrt (4 * x ^ 2 + 3 * y ^ 2) - x) ^ 2 =
      4 * x ^ 2 + 3 * y ^ 2 - 2 * x * Real.sqrt (4 * x ^ 2 + 3 * y ^ 2) + x ^ 2 := by
    rw [sub_sq, hsq]; ring
  linear_combination (4 / 3 : ℝ) * hsub

lemma norm_smul_sub_half_le {t : ℂ} {s : ℝ} (hs : 0 < s) (hu : ucBase t.re t.im ≤ s⁻¹) :
    ‖(s : ℂ) * t - 1 / 2‖ ≤ 1 := by
  let u := s⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hs
  have huc : ucBase t.re t.im ≤ u := hu
  have huc_nn : 0 ≤ ucBase t.re t.im := by
    by_cases h : t.re = 0 ∧ t.im = 0
    · simp [ucBase, h.1, h.2]
    · push Not at h
      exact le_of_lt (ucBase_pos (by by_cases hx : t.re = 0; exact Or.inr (h hx); exact Or.inl hx))
  have hquad := ucBase_quad t.re t.im
  -- 3 u^2 + 4 x u >= 3 uc^2 + 4 x uc = 4 (x^2 + y^2) because (3 (u + uc) + 4 x) >= 0!
  have hsum : 0 ≤ 3 * (u + ucBase t.re t.im) + 4 * t.re := by
    have hnn : 0 ≤ 4 * t.re ^ 2 + 3 * t.im ^ 2 := by positivity
    have hge : |t.re| ≤ Real.sqrt (4 * t.re ^ 2 + 3 * t.im ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t.im])
    have huc_ge : -4 * t.re ≤ 3 * ucBase t.re t.im := by
      unfold ucBase; linarith [neg_le_abs t.re]
    linarith
  have hineq : 4 * (t.re ^ 2 + t.im ^ 2) ≤ 3 * u ^ 2 + 4 * t.re * u := by
    have hdiff : (3 * u ^ 2 + 4 * t.re * u) -
        (3 * (ucBase t.re t.im) ^ 2 + 4 * t.re * ucBase t.re t.im) =
        (u - ucBase t.re t.im) * (3 * (u + ucBase t.re t.im) + 4 * t.re) := by ring
    nlinarith
  have hmul : (s * t.re - 1 / 2) ^ 2 + (s * t.im) ^ 2 ≤ 1 := by
    have hsu : s * u = 1 := mul_inv_cancel₀ (ne_of_gt hs)
    have h1 : 4 * s ^ 2 * (t.re ^ 2 + t.im ^ 2) ≤ 3 * (s * u) ^ 2 + 4 * t.re * s * (s * u) := by
      have : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith
    rw [hsu] at h1
    nlinarith
  have hsq : ‖(s : ℂ) * t - 1 / 2‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, sq] using hmul
  nlinarith [norm_nonneg ((s : ℂ) * t - 1 / 2)]

lemma norm_smul_sub_half_eq {t : ℂ} {s : ℝ} (hs : 0 < s) (hu : ucBase t.re t.im = s⁻¹) :
    ‖(s : ℂ) * t - 1 / 2‖ = 1 := by
  have hquad := ucBase_quad t.re t.im
  rw [hu] at hquad
  have hsu : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hs)
  have hmul : (s * t.re - 1 / 2) ^ 2 + (s * t.im) ^ 2 = 1 := by
    have h1 : 4 * s ^ 2 * (t.re ^ 2 + t.im ^ 2) = 3 * (s * s⁻¹) ^ 2 + 4 * t.re * s * (s * s⁻¹) := by
      have : s ^ 2 * (3 * (s⁻¹) ^ 2 + 4 * t.re * s⁻¹) = s ^ 2 * (4 * (t.re ^ 2 + t.im ^ 2)) :=
        congrArg (s ^ 2 * ·) hquad
      linarith
    rw [hsu] at h1
    nlinarith
  have hsq : ‖(s : ℂ) * t - 1 / 2‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, sq] using hmul
  nlinarith [norm_nonneg ((s : ℂ) * t - 1 / 2)]

noncomputable def hBaseL (τ : I) (t : ℂ) : ℂ :=
  (((1 - (τ : ℝ)) + (τ : ℝ) / muBase t.re t.im : ℝ) : ℂ) * t

noncomputable def hBaseR (τ : I) (t : ℂ) : ℂ :=
  1 - hBaseL τ (1 - t)

noncomputable def hBase (τ : I) (t : ℂ) : ℂ :=
  if t.re ≤ 1 / 2 then hBaseL τ t else hBaseR τ t

lemma hBaseL_props (τ : I) {t : ℂ} (ht0 : t ≠ 0) (hd : ‖t - 1 / 2‖ ≤ 1) (hle : t.re ≤ 1 / 2) :
    hBaseL τ t ≠ 0 ∧ hBaseL τ t ≠ 1 ∧ ‖hBaseL τ t - 1 / 2‖ ≤ 1 ∧ (hBaseL τ t).re ≤ 1 / 2 ∧
    hBaseL τ t / t ∈ Complex.slitPlane := by
  have hmu_pos : 0 < muBase t.re t.im := muBase_pos ht0
  have hmu_le : muBase t.re t.im ≤ 1 := max_le (by linarith) (ucBase_le_one_iff hd).1
  let s : ℝ := (1 - (τ : ℝ)) + (τ : ℝ) / muBase t.re t.im
  have hs_ge1 : 1 ≤ s := by
    have : (τ : ℝ) ≤ (τ : ℝ) / muBase t.re t.im := by
      rw [le_div_iff₀ hmu_pos]; nlinarith [τ.2.1]
    dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_le : s ≤ (muBase t.re t.im)⁻¹ := by
    have : 1 ≤ (muBase t.re t.im)⁻¹ := (one_le_inv₀ hmu_pos).mpr hmu_le
    dsimp only [s]; rw [div_eq_mul_inv]; nlinarith [τ.2.1, τ.2.2]
  have hu_ge_mu : muBase t.re t.im ≤ s⁻¹ := (le_inv_comm₀ hmu_pos hs_pos).mpr hs_le
  have hnorm : ‖hBaseL τ t - 1 / 2‖ ≤ 1 :=
    norm_smul_sub_half_le hs_pos (le_trans (le_max_right _ _) hu_ge_mu)
  have hre : (hBaseL τ t).re ≤ 1 / 2 := by
    have hre_eq : (hBaseL τ t).re = s * t.re := by simp [hBaseL, s]
    rw [hre_eq]
    by_cases hx : t.re ≤ 0
    · nlinarith
    · push Not at hx
      have h2x : 2 * t.re ≤ s⁻¹ := le_trans (le_max_left _ _) hu_ge_mu
      have : s * (2 * t.re) ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left h2x (le_of_lt hs_pos)
      rw [mul_inv_cancel₀ (ne_of_gt hs_pos)] at this
      linarith
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) ht0, ?_, hnorm, hre, ?_⟩
  · intro h1; rw [h1] at hre; norm_num at hre
  · have hdiv : hBaseL τ t / t = (s : ℂ) := by
      unfold hBaseL; exact mul_div_cancel_right₀ _ ht0
    rw [hdiv, Complex.mem_slitPlane_iff]
    left; simpa using hs_pos

lemma slitPlane_of_pos_re {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    z / w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  have heq : z / w = ((z / w).re : ℂ) := Complex.ext rfl (by simp [h.2])
  have hz_eq : z = ((z / w).re : ℂ) * w := by rw [← heq, div_mul_cancel₀ _ hw0]
  have hz_re : z.re = (z / w).re * w.re := by
    simpa [Complex.mul_re] using congrArg Complex.re hz_eq
  nlinarith [h.1]

lemma hBase_props (τ : I) {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hd : ‖t - 1 / 2‖ ≤ 1) :
    hBase τ t ≠ 0 ∧ hBase τ t ≠ 1 ∧ ‖hBase τ t - 1 / 2‖ ≤ 1 ∧
    hBase τ t / t ∈ Complex.slitPlane := by
  unfold hBase
  split_ifs with hle
  · have hp := hBaseL_props τ ht0 hd hle
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
  · push Not at hle
    have hw0 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    have hwd : ‖(1 - t) - 1 / 2‖ ≤ 1 := by
      have : (1 - t) - 1 / 2 = -(t - 1 / 2) := by ring
      rw [this, norm_neg]; exact hd
    have hwre : (1 - t).re ≤ 1 / 2 := by simp; linarith
    have hp := hBaseL_props τ hw0 hwd hwre
    have hreR : 1 / 2 ≤ (hBaseR τ t).re := by
      simp only [hBaseR, Complex.sub_re, Complex.one_re]; linarith [hp.2.2.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; rw [h0] at hreR; norm_num at hreR
    · unfold hBaseR; intro h1; apply hp.1; linear_combination -h1
    · have : hBaseR τ t - 1 / 2 = -(hBaseL τ (1 - t) - 1 / 2) := by unfold hBaseR; ring
      rw [this, norm_neg]; exact hp.2.2.1
    · exact slitPlane_of_pos_re (by linarith) (by linarith)

lemma hBase_one_mem_theta {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hd : ‖t - 1 / 2‖ ≤ 1) :
    hBase 1 t ∈ ThetaBase := by
  have hL : ∀ w : ℂ, w ≠ 0 → ‖w - 1 / 2‖ ≤ 1 → w.re ≤ 1 / 2 → hBaseL 1 w ∈ ThetaBase := by
    intro w hw0 hwd hwre
    have hmu_pos : 0 < muBase w.re w.im := muBase_pos hw0
    have hinv_pos : 0 < (muBase w.re w.im)⁻¹ := inv_pos.mpr hmu_pos
    have hEq : hBaseL 1 w = (((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w := by
      simp [hBaseL, one_div]
    rw [hEq]
    show ‖_ - 1 / 2‖ = 1 ∨ (_ = 1 / 2 ∧ |_| ≤ 1)
    rcases le_total (2 * w.re) (ucBase w.re w.im) with hmax | hmax
    · left
      have hm : muBase w.re w.im = ucBase w.re w.im := max_eq_right hmax
      exact norm_smul_sub_half_eq hinv_pos (by rw [inv_inv, hm])
    · right
      have hm : muBase w.re w.im = 2 * w.re := max_eq_left hmax
      have hwre_pos : 0 < w.re := by linarith
      have hre1 : ((((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w).re = 1 / 2 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hm]
        field_simp [ne_of_gt hwre_pos]
      have hnorm : ‖(((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w - 1 / 2‖ ≤ 1 := by
        rw [← hEq]; exact (hBaseL_props 1 hw0 hwd hwre).2.2.1
      have him : |((((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w).im| ≤ 1 := by
        have hsq : ‖(((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w - 1 / 2‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg ((((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w - 1 / 2)]
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        simp only [Complex.sub_re, Complex.sub_im, hre1, Complex.one_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_im, zero_div, sub_self, zero_mul, zero_add,
          sub_zero] at hsq
        have : ((((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w).im ^ 2 ≤ 1 := by nlinarith
        rw [← sq_abs] at this; nlinarith [abs_nonneg ((((muBase w.re w.im)⁻¹ : ℝ) : ℂ) * w).im]
      exact ⟨hre1, him⟩
  unfold hBase
  split_ifs with hle
  · exact hL t ht0 hd hle
  · push Not at hle
    have hw0 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    have hwd : ‖(1 - t) - 1 / 2‖ ≤ 1 := by
      have : (1 - t) - 1 / 2 = -(t - 1 / 2) := by ring
      rw [this, norm_neg]; exact hd
    have hwre : (1 - t).re ≤ 1 / 2 := by simp; linarith
    rcases hL (1 - t) hw0 hwd hwre with hcirc | ⟨hre, him⟩
    · left
      have : hBaseR 1 t - 1 / 2 = -(hBaseL 1 (1 - t) - 1 / 2) := by unfold hBaseR; ring
      rw [this, norm_neg]; exact hcirc
    · right
      refine ⟨by simp [hBaseR, hre]; norm_num, by simpa [hBaseR] using him⟩

lemma hBase_fixed_on_theta (τ : I) {t : ℂ} (ht : t ∈ ThetaBase) : hBase τ t = t := by
  have hd : ‖t - 1 / 2‖ ≤ 1 := by
    rcases ht with hcirc | ⟨hre, him⟩
    · exact le_of_eq hcirc
    · have hsq : ‖t - 1 / 2‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hre, Complex.one_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_im, zero_div, sub_self, zero_mul, zero_add, sub_zero]
        have : t.im ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t.im]
        nlinarith
      nlinarith [norm_nonneg (t - 1 / 2)]
  have hmu1 : ∀ w : ℂ, w ∈ ThetaBase → w.re ≤ 1 / 2 → muBase w.re w.im = 1 := by
    intro w hw hwre
    have hwd : ‖w - 1 / 2‖ ≤ 1 := by
      rcases hw with hcirc | ⟨hre, him⟩
      · exact le_of_eq hcirc
      · have hsq : ‖w - 1 / 2‖ ^ 2 ≤ 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, hre, Complex.one_re, Complex.div_ofNat_re,
            Complex.div_ofNat_im, Complex.one_im, zero_div, sub_self, zero_mul, zero_add, sub_zero]
          have : w.im ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w.im]
          nlinarith
        nlinarith [norm_nonneg (w - 1 / 2)]
    apply le_antisymm (max_le (by linarith) (ucBase_le_one_iff hwd).1)
    rcases hw with hcirc | ⟨hre, _⟩
    · exact le_trans (le_of_eq ((ucBase_le_one_iff hwd).2.mpr hcirc).symm) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  unfold hBase
  split_ifs with hle
  · rw [hBaseL, hmu1 t ht hle]; simp
  · push Not at hle
    have hw : 1 - t ∈ ThetaBase := by
      rcases ht with hcirc | ⟨hre, him⟩
      · left; have : (1 - t) - 1 / 2 = -(t - 1 / 2) := by ring
        rw [this, norm_neg]; exact hcirc
      · right; exact ⟨by simp [hre]; norm_num, by simpa using him⟩
    have hwre : (1 - t).re ≤ 1 / 2 := by simp; linarith
    rw [hBaseR, hBaseL, hmu1 (1 - t) hw hwre]; simp

noncomputable def u2DiskEquivBase : U2Disk ≃ₕ U2Base := by
  let S : Set U2Disk := { p | p.1.1.1.1 ∈ ThetaBase }
  let lam : I × U2Disk → ℂ := fun q =>
    Complex.exp (Complex.log (hBase q.1 q.2.1.1.1.1 / q.2.1.1.1.1) / 3)
  have hBaseL_cont : Continuous (fun q : I × U2Disk => hBaseL q.1 q.2.1.1.1.1) := by
    unfold hBaseL muBase ucBase
    have ht : Continuous (fun q : I × U2Disk => q.2.1.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hτ : Continuous (fun q : I × U2Disk => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun q : I × U2Disk => q.2.1.1.1.1.re) := Complex.continuous_re.comp ht
    have hy : Continuous (fun q : I × U2Disk => q.2.1.1.1.1.im) := Complex.continuous_im.comp ht
    have huc : Continuous (fun q : I × U2Disk =>
        2 * (Real.sqrt (4 * q.2.1.1.1.1.re ^ 2 + 3 * q.2.1.1.1.1.im ^ 2) - q.2.1.1.1.1.re) / 3) :=
      (continuous_const.mul ((Real.continuous_sqrt.comp
        ((continuous_const.mul (hx.pow 2)).add
          (continuous_const.mul (hy.pow 2)))).sub hx)).div_const 3
    have hmu : Continuous (fun q : I × U2Disk => muBase q.2.1.1.1.1.re q.2.1.1.1.1.im) :=
      (continuous_const.mul hx).max huc
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub hτ).add
        (hτ.div hmu (fun q => ne_of_gt (muBase_pos q.2.1.1.1.2.1))))).mul ht
  have hBaseR_cont : Continuous (fun q : I × U2Disk => hBaseR q.1 q.2.1.1.1.1) := by
    unfold hBaseR hBaseL muBase ucBase
    have hw : Continuous (fun q : I × U2Disk => 1 - q.2.1.1.1.1) :=
      continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    have hτ : Continuous (fun q : I × U2Disk => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun q : I × U2Disk => (1 - q.2.1.1.1.1).re) :=
      Complex.continuous_re.comp hw
    have hy : Continuous (fun q : I × U2Disk => (1 - q.2.1.1.1.1).im) :=
      Complex.continuous_im.comp hw
    have huc : Continuous (fun q : I × U2Disk =>
        2 * (Real.sqrt (4 * (1 - q.2.1.1.1.1).re ^ 2 + 3 * (1 - q.2.1.1.1.1).im ^ 2) -
          (1 - q.2.1.1.1.1).re) / 3) :=
      (continuous_const.mul ((Real.continuous_sqrt.comp
        ((continuous_const.mul (hx.pow 2)).add
          (continuous_const.mul (hy.pow 2)))).sub hx)).div_const 3
    have hmu : Continuous
        (fun q : I × U2Disk => muBase (1 - q.2.1.1.1.1).re (1 - q.2.1.1.1.1).im) :=
      (continuous_const.mul hx).max huc
    exact continuous_const.sub ((Complex.continuous_ofReal.comp
      ((continuous_const.sub hτ).add (hτ.div hmu
        (fun q => ne_of_gt (muBase_pos (sub_ne_zero.mpr q.2.1.1.1.2.2.symm)))))).mul hw)
  have hBase_cont : Continuous (fun q : I × U2Disk => hBase q.1 q.2.1.1.1.1) := by
    have hx : Continuous (fun q : I × U2Disk => q.2.1.1.1.1.re) :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    refine Continuous.if_le hBaseL_cont hBaseR_cont hx continuous_const fun q hEq => ?_
    have hmu_eq : muBase q.2.1.1.1.1.re q.2.1.1.1.1.im = 1 :=
      le_antisymm (max_le (by linarith) (ucBase_le_one_iff q.2.2).1)
        (le_trans (by linarith) (le_max_left _ _))
    have hwd : ‖(1 - q.2.1.1.1.1) - 1 / 2‖ ≤ 1 := by
      have : (1 - q.2.1.1.1.1) - 1 / 2 = -(q.2.1.1.1.1 - 1 / 2) := by ring
      rw [this, norm_neg]; exact q.2.2
    have hmuR_eq : muBase (1 - q.2.1.1.1.1).re (1 - q.2.1.1.1.1).im = 1 :=
      le_antisymm (max_le (by simp [hEq]; norm_num) (ucBase_le_one_iff hwd).1)
        (le_trans (by simp [hEq]; norm_num) (le_max_left _ _))
    rw [hBaseR, hBaseL, hBaseL, hmu_eq, hmuR_eq]; simp
  have hlam_cont : Continuous lam := by
    have ht : Continuous (fun q : I × U2Disk => q.2.1.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hdiv : Continuous (fun q : I × U2Disk => hBase q.1 q.2.1.1.1.1 / q.2.1.1.1.1) :=
      hBase_cont.div ht (fun q => q.2.1.1.1.2.1)
    have hlog : Continuous
        (fun q : I × U2Disk => Complex.log (hBase q.1 q.2.1.1.1.1 / q.2.1.1.1.1)) :=
      continuous_iff_continuousAt.mpr fun q =>
        ContinuousAt.comp (g := Complex.log)
          (f := fun r : I × U2Disk => hBase r.1 r.2.1.1.1.1 / r.2.1.1.1.1)
          (continuousAt_clog
            (hBase_props q.1 q.2.1.1.1.2.1 q.2.1.1.1.2.2 q.2.2).2.2.2)
          hdiv.continuousAt
    exact Complex.continuous_exp.comp (hlog.div_const 3)
  let H : C(I × U2Disk, U2Disk) := {
    toFun := fun q =>
      have hp := hBase_props q.1 q.2.1.1.1.2.1 q.2.1.1.1.2.2 q.2.2
      ⟨⟨(⟨hBase q.1 q.2.1.1.1.1, hp.1, hp.2.1⟩,
         scaleP1 (lam q) (Complex.exp_ne_zero _) q.2.1.1.2),
        fiberGood_scaleP1 (Complex.exp_ne_zero _)
          (exp_log_div_three_cubed (div_ne_zero hp.1 q.2.1.1.1.2.1))
          q.2.1.1.1.2.1 q.2.1.2⟩,
       hp.2.2.1⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk
        (Continuous.prodMk (hBase_cont.subtype_mk _) ?_) _) _
      exact scaleP1_continuous hlam_cont
        (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        (fun q => Complex.exp_ne_zero _)
  }
  refine homotopyEquivOfDeformRetract (S := S) H ?_ ?_ ?_
  · intro x
    have h0 : hBase 0 x.1.1.1.1 = x.1.1.1.1 := by
      unfold hBase; split_ifs <;> simp [hBaseL, hBaseR]
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; exact h0
    · have hlam0 : lam (0, x) = 1 := by
        simp [lam, h0, div_self x.1.1.1.2.1, Complex.log_one]
      change scaleP1 (lam (0, x)) (Complex.exp_ne_zero _) x.1.1.2 = x.1.1.2
      simp only [hlam0, scaleP1_one]
  · intro x
    exact hBase_one_mem_theta x.1.1.1.2.1 x.1.1.1.2.2 x.2
  · intro x hx
    have h1 : hBase 1 x.1.1.1.1 = x.1.1.1.1 := hBase_fixed_on_theta 1 hx
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; exact h1
    · have hlam1 : lam (1, x) = 1 := by
        simp [lam, h1, div_self x.1.1.1.2.1, Complex.log_one]
      change scaleP1 (lam (1, x)) (Complex.exp_ne_zero _) x.1.1.2 = x.1.1.2
      simp only [hlam1, scaleP1_one]

-- ============================================================
-- Retraction 3: U2Base ≃ₕ U2Core (fiber retracts onto Theta graph)
-- ============================================================

def FiberCore (t : ℂ) (z : P1C) : Prop :=
  z = mkP1 ⟨(0, 1), by simp⟩ ∨ z = mkP1 ⟨(1, 0), by simp⟩ ∨
  ∀ v : NonzeroVec2, mkP1 v = z → ∃ r : ℝ, r < 0 ∧ v.1.1 ^ 3 = (r : ℂ) * t * v.1.2 ^ 3

abbrev U2Core : Type := { p : U2Base // FiberCore p.1.1.1.1.1 p.1.1.1.2 }

noncomputable def unitC (z : ℂ) : ℂ := if z = 0 then 0 else z / (‖z‖ : ℂ)

lemma norm_unitC_le_one (z : ℂ) : ‖unitC z‖ ≤ 1 := by
  unfold unitC; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr h)]

lemma norm_unitC_eq_one {z : ℂ} (hz : z ≠ 0) : ‖unitC z‖ = 1 := by
  rw [unitC, if_neg hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma unitC_smul {d z : ℂ} (hd : d ≠ 0) : unitC (d * z) = (d / (‖d‖ : ℂ)) * unitC z := by
  by_cases hz : z = 0
  · simp [unitC, hz]
  · simp only [unitC, mul_eq_zero, hd, hz, or_self, ↓reduceIte, norm_mul, Complex.ofReal_mul]
    ring

lemma norm_mul_unitC (z : ℂ) : (‖z‖ : ℂ) * unitC z = z := by
  by_cases hz : z = 0
  · simp [unitC, hz]
  · simp [unitC, hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

noncomputable def fibH (t : ℂ) (v : NonzeroVec2) : ℝ :=
  let a := ‖t‖ ^ (1 / 3 : ℝ)
  (‖v.1.1‖ ^ 2 - a ^ 2 * ‖v.1.2‖ ^ 2) / (‖v.1.1‖ ^ 2 + a ^ 2 * ‖v.1.2‖ ^ 2)

noncomputable def fibDelta (t : ℂ) (v : NonzeroVec2) : ℝ :=
  Complex.arg (v.1.1 ^ 3 / (t * v.1.2 ^ 3)) / 3

noncomputable def fibM (t : ℂ) (v : NonzeroVec2) : ℝ :=
  max |fibH t v| ((3 / Real.pi) * |fibDelta t v|)

noncomputable def fibRetractRaw (τ : I) (t : ℂ) (v : NonzeroVec2) : ℂ × ℂ :=
  let a := ‖t‖ ^ (1 / 3 : ℝ)
  let h := fibH t v
  let d := fibDelta t v
  let m := fibM t v
  let c := (1 - (τ : ℝ)) + (τ : ℝ) / m
  ((Real.sqrt (1 + c * h) : ℂ) * (a : ℂ) * unitC v.1.1 *
      Complex.exp (Complex.I * (((c - 1) * d : ℝ) : ℂ)),
   (Real.sqrt (1 - c * h) : ℂ) * unitC v.1.2)

lemma fibH_denom_pos {t : ℂ} (ht : t ≠ 0) (v : NonzeroVec2) :
    0 < ‖v.1.1‖ ^ 2 + (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2 := by
  have ha : 0 < ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  by_cases h1 : v.1.1 = 0
  · have h2 : v.1.2 ≠ 0 := fun h => v.2 (Prod.ext h1 h)
    have : 0 < ‖v.1.2‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h2)
    nlinarith [sq_pos_of_pos ha, sq_nonneg ‖v.1.1‖]
  · have : 0 < ‖v.1.1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)
    nlinarith [sq_nonneg (‖t‖ ^ (1 / 3 : ℝ)), sq_nonneg ‖v.1.2‖]

lemma abs_fibH_le_one {t : ℂ} (ht : t ≠ 0) (v : NonzeroVec2) : |fibH t v| ≤ 1 := by
  unfold fibH
  have hden := fibH_denom_pos ht v
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖v.1.1‖, sq_nonneg (‖t‖ ^ (1 / 3 : ℝ)), sq_nonneg ‖v.1.2‖]

lemma abs_fibDelta_le (t : ℂ) (v : NonzeroVec2) : |fibDelta t v| ≤ Real.pi / 3 := by
  unfold fibDelta
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 := Complex.abs_arg_le_pi (v.1.1 ^ 3 / (t * v.1.2 ^ 3))
  linarith

lemma fibM_le_one {t : ℂ} (ht : t ≠ 0) (v : NonzeroVec2) : fibM t v ≤ 1 := by
  refine max_le (abs_fibH_le_one ht v) ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd := abs_fibDelta_le t v
  have : (3 / Real.pi) * |fibDelta t v| ≤ (3 / Real.pi) * (Real.pi / 3) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  simpa [div_mul_div_cancel₀ (ne_of_gt hpi)] using this

lemma fibM_pos {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2} (hg : FiberGood t (mkP1 v)) :
    0 < fibM t v := by
  have ha3 : (‖t‖ ^ (1 / 3 : ℝ)) ^ 3 = ‖t‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg t)]
    norm_num
  have hden := fibH_denom_pos ht v
  by_contra h
  push Not at h
  have hh0 : fibH t v = 0 := by
    have : |fibH t v| ≤ 0 := le_trans (le_max_left _ _) h
    exact abs_nonpos_iff.mp this
  have hd0 : fibDelta t v = 0 := by
    have h1 : (3 / Real.pi) * |fibDelta t v| ≤ 0 := le_trans (le_max_right _ _) h
    have hpi : 0 < 3 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have : |fibDelta t v| ≤ 0 := nonpos_of_mul_nonpos_right h1 hpi
    exact abs_nonpos_iff.mp this
  have hnorm_eq : ‖v.1.1‖ = ‖t‖ ^ (1 / 3 : ℝ) * ‖v.1.2‖ := by
    unfold fibH at hh0
    have hnum : ‖v.1.1‖ ^ 2 - (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2 = 0 :=
      (div_eq_zero_iff.mp hh0).resolve_right (ne_of_gt hden)
    have hsq : ‖v.1.1‖ ^ 2 = (‖t‖ ^ (1 / 3 : ℝ) * ‖v.1.2‖) ^ 2 := by linarith
    have ha_nn : 0 ≤ ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg t) _
    nlinarith [norm_nonneg v.1.1, mul_nonneg ha_nn (norm_nonneg v.1.2)]
  have hv2 : v.1.2 ≠ 0 := by
    intro h0; rw [h0, norm_zero, mul_zero] at hnorm_eq
    exact v.2 (Prod.ext (norm_eq_zero.mp hnorm_eq) h0)
  have hu_norm : ‖v.1.1 ^ 3 / (t * v.1.2 ^ 3)‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, hnorm_eq, mul_pow, ha3]
    exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr ht)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr hv2)))
  have harg0 : Complex.arg (v.1.1 ^ 3 / (t * v.1.2 ^ 3)) = 0 := by
    unfold fibDelta at hd0; linarith
  have hu1 : v.1.1 ^ 3 / (t * v.1.2 ^ 3) = 1 := by
    have := Complex.norm_mul_exp_arg_mul_I (v.1.1 ^ 3 / (t * v.1.2 ^ 3))
    rw [hu_norm, harg0] at this
    simpa using this.symm
  exact hg v rfl ((div_eq_one_iff_eq (mul_ne_zero ht (pow_ne_zero 3 hv2))).mp hu1)

lemma fibRetractRaw_ne_zero (τ : I) {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2}
    (hg : FiberGood t (mkP1 v)) : fibRetractRaw τ t v ≠ 0 := by
  have hm_pos : 0 < fibM t v := fibM_pos ht hg
  have hm_le : fibM t v ≤ 1 := fibM_le_one ht v
  let c := (1 - (τ : ℝ)) + (τ : ℝ) / fibM t v
  have hc_ge1 : 1 ≤ c := by
    have : (τ : ℝ) ≤ (τ : ℝ) / fibM t v := by rw [le_div_iff₀ hm_pos]; nlinarith [τ.2.1]
    dsimp only [c]; linarith
  have hch_abs : |c * fibH t v| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)]
    have hhm : |fibH t v| ≤ fibM t v := le_max_left _ _
    have hdiv : |fibH t v| / fibM t v ≤ 1 := (div_le_one hm_pos).mpr hhm
    have h1 : |fibH t v| ≤ 1 := abs_fibH_le_one ht v
    dsimp only [c]
    have : ((1 - (τ : ℝ)) + (τ : ℝ) / fibM t v) * |fibH t v| =
        (1 - (τ : ℝ)) * |fibH t v| + (τ : ℝ) * (|fibH t v| / fibM t v) := by ring
    rw [this]; nlinarith [τ.2.1, τ.2.2]
  have ha_pos : 0 < ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  intro h0
  have hfst : (fibRetractRaw τ t v).1 = 0 := congrArg Prod.fst h0
  have hsnd : (fibRetractRaw τ t v).2 = 0 := congrArg Prod.snd h0
  by_cases hv1 : v.1.1 = 0
  · have hv2 : v.1.2 ≠ 0 := fun h => v.2 (Prod.ext hv1 h)
    have hh : fibH t v = -1 := by
      unfold fibH; simp only [hv1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_sub, zero_add]
      exact neg_div_self (ne_of_gt (mul_pos (sq_pos_of_pos ha_pos)
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv2))))
    have h1mh : 0 < 1 - c * fibH t v := by rw [hh]; linarith
    have hsrt : Real.sqrt (1 - c * fibH t v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mh)
    have hu2 : unitC v.1.2 ≠ 0 := by
      intro hu; have := norm_unitC_eq_one hv2; rw [hu, norm_zero] at this; norm_num at this
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsrt) hu2 hsnd
  · by_cases hv2 : v.1.2 = 0
    · have hh : fibH t v = 1 := by
        unfold fibH; simp only [hv2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_zero, add_zero]
        exact div_self (ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv1)))
      have h1ph : 0 < 1 + c * fibH t v := by rw [hh]; linarith
      have hsrt : Real.sqrt (1 + c * fibH t v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1ph)
      have hu1 : unitC v.1.1 ≠ 0 := by
        intro hu; have := norm_unitC_eq_one hv1; rw [hu, norm_zero] at this; norm_num at this
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hsrt)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos))) hu1) (Complex.exp_ne_zero _) hfst
    · have hu1 : unitC v.1.1 ≠ 0 := by
        intro hu; have := norm_unitC_eq_one hv1; rw [hu, norm_zero] at this; norm_num at this
      have hu2 : unitC v.1.2 ≠ 0 := by
        intro hu; have := norm_unitC_eq_one hv2; rw [hu, norm_zero] at this; norm_num at this
      have h1 : Real.sqrt (1 + c * fibH t v) = 0 := by
        have := mul_eq_zero.mp (mul_eq_zero.mp (mul_eq_zero.mp hfst |>.resolve_right
          (Complex.exp_ne_zero _)) |>.resolve_right hu1) |>.resolve_right
          (Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos))
        exact Complex.ofReal_eq_zero.mp this
      have h2 : Real.sqrt (1 - c * fibH t v) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsnd).resolve_right hu2)
      have hp1 : 1 + c * fibH t v ≤ 0 := Real.sqrt_eq_zero'.mp h1
      have hp2 : 1 - c * fibH t v ≤ 0 := Real.sqrt_eq_zero'.mp h2
      linarith

lemma fibRetractRaw_scale (τ : I) {t d : ℂ} (hd : d ≠ 0) (v : NonzeroVec2) :
    fibRetractRaw τ t ⟨d • v.1, smul_ne_zero hd v.2⟩ =
    (d / (‖d‖ : ℂ)) • fibRetractRaw τ t v := by
  have hh : fibH t ⟨d • v.1, smul_ne_zero hd v.2⟩ = fibH t v := by
    unfold fibH
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul, mul_pow]
    have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hnum : ‖d‖ ^ 2 * ‖v.1.1‖ ^ 2 - (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * (‖d‖ ^ 2 * ‖v.1.2‖ ^ 2) =
        ‖d‖ ^ 2 * (‖v.1.1‖ ^ 2 - (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2) := by ring
    have hden : ‖d‖ ^ 2 * ‖v.1.1‖ ^ 2 + (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * (‖d‖ ^ 2 * ‖v.1.2‖ ^ 2) =
        ‖d‖ ^ 2 * (‖v.1.1‖ ^ 2 + (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hd2]
  have hd_eq : fibDelta t ⟨d • v.1, smul_ne_zero hd v.2⟩ = fibDelta t v := by
    unfold fibDelta
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
    have : d ^ 3 * v.1.1 ^ 3 / (t * (d ^ 3 * v.1.2 ^ 3)) =
        (d ^ 3 * v.1.1 ^ 3) / (d ^ 3 * (t * v.1.2 ^ 3)) := by ring
    rw [this, mul_div_mul_left _ _ (pow_ne_zero 3 hd)]
  have hm : fibM t ⟨d • v.1, smul_ne_zero hd v.2⟩ = fibM t v := by
    unfold fibM; rw [hh, hd_eq]
  apply Prod.ext
  · change (Real.sqrt (1 + _ * fibH t _) : ℂ) * _ * unitC (d * v.1.1) * _ =
      (d / (‖d‖ : ℂ)) * ((Real.sqrt (1 + _ * fibH t v) : ℂ) * _ * unitC v.1.1 * _)
    rw [hh, hd_eq, hm, unitC_smul hd]; ring
  · change (Real.sqrt (1 - _ * fibH t _) : ℂ) * unitC (d * v.1.2) =
      (d / (‖d‖ : ℂ)) * ((Real.sqrt (1 - _ * fibH t v) : ℂ) * unitC v.1.2)
    rw [hh, hm, unitC_smul hd]; ring

lemma fibRetractRaw_fiberGood (τ : I) {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2}
    (hg : FiberGood t (mkP1 v)) :
    FiberGood t (mkP1 ⟨fibRetractRaw τ t v, fibRetractRaw_ne_zero τ ht hg⟩) := by
  intro w hw
  rcases (mkP1_eq_iff w ⟨fibRetractRaw τ t v, fibRetractRaw_ne_zero τ ht hg⟩).mp hw with
    ⟨e, he, hwe⟩
  have h1 : w.1.1 = e * (fibRetractRaw τ t v).1 := congrArg Prod.fst hwe
  have h2 : w.1.2 = e * (fibRetractRaw τ t v).2 := congrArg Prod.snd hwe
  rw [h1, h2]
  intro heq
  have hmain : (fibRetractRaw τ t v).1 ^ 3 = t * (fibRetractRaw τ t v).2 ^ 3 :=
    mul_left_cancel₀ (pow_ne_zero 3 he) (by linear_combination heq)
  set z0' := (fibRetractRaw τ t v).1
  set z1' := (fibRetractRaw τ t v).2
  have hz0_ne : z0' ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hmain
    have hz1 : z1' = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmain.symm).resolve_left ht)
    exact fibRetractRaw_ne_zero τ ht hg (Prod.ext h0 hz1)
  have hz1_ne : z1' ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), mul_zero] at hmain
    exact hz0_ne (eq_zero_of_pow_eq_zero hmain)
  have hm_pos : 0 < fibM t v := fibM_pos ht hg
  have hm_le : fibM t v ≤ 1 := fibM_le_one ht v
  let c := (1 - (τ : ℝ)) + (τ : ℝ) / fibM t v
  have hc_ge1 : 1 ≤ c := by
    have : (τ : ℝ) ≤ (τ : ℝ) / fibM t v := by rw [le_div_iff₀ hm_pos]; nlinarith [τ.2.1, hm_le]
    dsimp only [c]; linarith
  have ha_pos : 0 < ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  have ha3 : (‖t‖ ^ (1 / 3 : ℝ)) ^ 3 = ‖t‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg t)]; norm_num
  have hv1 : v.1.1 ≠ 0 := by
    intro h0; apply hz0_ne; simp [z0', fibRetractRaw, unitC, h0]
  have hv2 : v.1.2 ≠ 0 := by
    intro h0; apply hz1_ne; simp [z1', fibRetractRaw, unitC, h0]
  have hch_abs : |c * fibH t v| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)]
    have hdiv : |fibH t v| / fibM t v ≤ 1 := (div_le_one hm_pos).mpr (le_max_left _ _)
    have h1 : |fibH t v| ≤ 1 := abs_fibH_le_one ht v
    dsimp only [c]
    have : ((1 - (τ : ℝ)) + (τ : ℝ) / fibM t v) * |fibH t v| =
        (1 - (τ : ℝ)) * |fibH t v| + (τ : ℝ) * (|fibH t v| / fibM t v) := by ring
    rw [this]; nlinarith [τ.2.1, τ.2.2]
  have h1ph_nn : 0 ≤ 1 + c * fibH t v := by linarith [(abs_le.mp hch_abs).1]
  have h1mh_nn : 0 ≤ 1 - c * fibH t v := by linarith [(abs_le.mp hch_abs).2]
  -- Compare norms: ‖z0'‖^3 = ‖t‖ * ‖z1'‖^3 implies √(1 + c h) = √(1 - c h), so h = 0.
  have hnorm0 : ‖z0'‖ = Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) := by
    change ‖(Real.sqrt (1 + c * fibH t v) : ℂ) * ((‖t‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        unitC v.1.1 * Complex.exp (Complex.I * (((c - 1) * fibDelta t v : ℝ) : ℂ))‖ = _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (le_of_lt ha_pos),
      norm_unitC_eq_one hv1, mul_one,
      show Complex.I * (((c - 1) * fibDelta t v : ℝ) : ℂ) =
        (((c - 1) * fibDelta t v : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm1 : ‖z1'‖ = Real.sqrt (1 - c * fibH t v) := by
    change ‖(Real.sqrt (1 - c * fibH t v) : ℂ) * unitC v.1.2‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_unitC_eq_one hv2, mul_one]
  have hnorm_eq : ‖z0'‖ ^ 3 = ‖t‖ * ‖z1'‖ ^ 3 := by
    have := congrArg norm hmain
    simpa [norm_pow, norm_mul] using this
  rw [hnorm0, hnorm1, mul_pow, ha3, mul_comm (Real.sqrt _ ^ 3)] at hnorm_eq
  have hsq3 : Real.sqrt (1 + c * fibH t v) ^ 3 = Real.sqrt (1 - c * fibH t v) ^ 3 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr ht) hnorm_eq
  have hsq_eq : Real.sqrt (1 + c * fibH t v) = Real.sqrt (1 - c * fibH t v) :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)).mp hsq3
  have hh0 : fibH t v = 0 := by
    have : 1 + c * fibH t v = 1 - c * fibH t v := by
      have := congrArg (· ^ 2) hsq_eq
      rwa [Real.sq_sqrt h1ph_nn, Real.sq_sqrt h1mh_nn] at this
    nlinarith
  -- Compare angles: z0'^3 / (t * z1'^3) = R * exp(I * 3 * c * δ) with R > 0 and |3 c δ| ≤ π.
  let u := v.1.1 ^ 3 / (t * v.1.2 ^ 3)
  have hu_ne : u ≠ 0 := div_ne_zero (pow_ne_zero 3 hv1) (mul_ne_zero ht (pow_ne_zero 3 hv2))
  have hratio : z0' ^ 3 / (t * z1' ^ 3) = 1 :=
    (div_eq_one_iff_eq (mul_ne_zero ht (pow_ne_zero 3 hz1_ne))).mpr hmain
  have h1ph_pos : 0 < Real.sqrt (1 + c * fibH t v) := by rw [hh0, mul_zero, add_zero]; norm_num
  have h1mh_pos : 0 < Real.sqrt (1 - c * fibH t v) := by rw [hh0, mul_zero, sub_zero]; norm_num
  have hu_eq : z0' ^ 3 / (t * z1' ^ 3) =
      (((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) / Real.sqrt (1 - c * fibH t v)) ^ 3 *
        (‖v.1.2‖ / ‖v.1.1‖) ^ 3 * ‖u‖ : ℝ) : ℂ) *
      Complex.exp ((((3 * c * fibDelta t v : ℝ) : ℂ)) * Complex.I) := by
    have hunit : (unitC v.1.1) ^ 3 / (t * (unitC v.1.2) ^ 3) =
        (((‖v.1.2‖ / ‖v.1.1‖) ^ 3 : ℝ) : ℂ) * u := by
      have hn1 : (‖v.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv1)
      have hn2 : (‖v.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv2)
      simp only [unitC, hv1, hv2, ↓reduceIte, u]
      push_cast; field_simp [hn1, hn2, ht, hv2]
    have hu_polar : u = (‖u‖ : ℂ) * Complex.exp (((3 * fibDelta t v : ℝ) : ℂ) * Complex.I) := by
      have harg : (3 * fibDelta t v : ℝ) = Complex.arg u := by unfold fibDelta; ring
      rw [harg]
      exact (Complex.norm_mul_exp_arg_mul_I u).symm
    have hz03 : z0' ^ 3 =
        ((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ)) ^ 3 : ℝ) *
        (unitC v.1.1) ^ 3 * Complex.exp ((((3 * (c - 1) * fibDelta t v : ℝ) : ℂ)) * Complex.I) := by
      change ((Real.sqrt (1 + c * fibH t v) : ℂ) * ((‖t‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        unitC v.1.1 * Complex.exp (Complex.I * (((c - 1) * fibDelta t v : ℝ) : ℂ))) ^ 3 = _
      rw [mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      have harg : (3 : ℂ) * (Complex.I * ((c - 1) * fibDelta t v)) =
          (3 * (c - 1) * fibDelta t v) * Complex.I := by ring
      rw [harg]; ring
    have hz13 : z1' ^ 3 = ((Real.sqrt (1 - c * fibH t v) ^ 3 : ℝ) : ℂ) * (unitC v.1.2) ^ 3 := by
      change ((Real.sqrt (1 - c * fibH t v) : ℂ) * unitC v.1.2) ^ 3 = _
      rw [mul_pow]; push_cast; ring
    rw [hz03, hz13]
    have hdiv_rearr :
        (((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ)) ^ 3 : ℝ) : ℂ) *
        (unitC v.1.1) ^ 3 * Complex.exp ((((3 * (c - 1) * fibDelta t v : ℝ) : ℂ)) * Complex.I) /
        (t * (((Real.sqrt (1 - c * fibH t v) ^ 3 : ℝ) : ℂ) * (unitC v.1.2) ^ 3)) =
        (((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) /
            Real.sqrt (1 - c * fibH t v)) ^ 3 : ℝ) : ℂ) *
        ((unitC v.1.1) ^ 3 / (t * (unitC v.1.2) ^ 3)) *
        Complex.exp ((((3 * (c - 1) * fibDelta t v : ℝ) : ℂ)) * Complex.I) := by
      have hr1 : (Real.sqrt (1 - c * fibH t v) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt h1mh_pos)
      push_cast; field_simp [hr1, ht]
    conv_lhs => rw [hdiv_rearr, hunit, hu_polar]
    have hexp : Complex.exp (((3 * fibDelta t v : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((3 * (c - 1) * fibDelta t v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((3 * c * fibDelta t v : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) /
              Real.sqrt (1 - c * fibH t v)) ^ 3 *
              (‖v.1.2‖ / ‖v.1.1‖) ^ 3 * ‖u‖ : ℝ) : ℂ) *
            (Complex.exp (((3 * fibDelta t v : ℝ) : ℂ) * Complex.I) *
             Complex.exp (((3 * (c - 1) * fibDelta t v : ℝ) : ℂ) * Complex.I)) := by
              push_cast; ring
      _ = _ := by rw [hexp]
  rw [hratio] at hu_eq
  set R : ℝ := (Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) /
      Real.sqrt (1 - c * fibH t v)) ^ 3 * (‖v.1.2‖ / ‖v.1.1‖) ^ 3 * ‖u‖
  have hR_pos : 0 < R := by
    have hn1 : 0 < ‖v.1.1‖ := norm_pos_iff.mpr hv1
    have hn2 : 0 < ‖v.1.2‖ := norm_pos_iff.mpr hv2
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    positivity
  have hR1 : R = 1 := by
    have := congrArg norm hu_eq
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos),
      Complex.norm_exp_ofReal_mul_I, mul_one] at this
    exact this.symm
  rw [hR1, Complex.ofReal_one, one_mul] at hu_eq
  have hcos : Real.cos (3 * c * fibDelta t v) = 1 := by
    have := congrArg Complex.re hu_eq
    rw [Complex.one_re, Complex.exp_ofReal_mul_I_re] at this
    exact this.symm
  have hangle_le : |3 * c * fibDelta t v| ≤ Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by linarith : 0 < c)]
    have hdm : (3 / Real.pi) * |fibDelta t v| ≤ fibM t v := le_max_right _ _
    have hdiv : |fibDelta t v| / fibM t v ≤ Real.pi / 3 := by
      rw [div_le_iff₀ hm_pos]
      have hpi : 0 < Real.pi := Real.pi_pos
      have : (Real.pi / 3) * ((3 / Real.pi) * |fibDelta t v|) ≤ (Real.pi / 3) * fibM t v :=
        mul_le_mul_of_nonneg_left hdm (by positivity)
      have hsimp : (Real.pi / 3) * ((3 / Real.pi) * |fibDelta t v|) = |fibDelta t v| := by
        field_simp [ne_of_gt hpi]
      linarith
    have hd_le := abs_fibDelta_le t v
    dsimp only [c]
    have : 3 * ((1 - (τ : ℝ)) + (τ : ℝ) / fibM t v) * |fibDelta t v| =
        3 * (1 - (τ : ℝ)) * |fibDelta t v| + 3 * (τ : ℝ) * (|fibDelta t v| / fibM t v) := by ring
    rw [this]; nlinarith [τ.2.1, τ.2.2]
  have hd0 : fibDelta t v = 0 := by
    have hth : 3 * c * fibDelta t v = 0 := by
      have habs : |3 * c * fibDelta t v| = 0 := by
        have hcos_abs : Real.cos |3 * c * fibDelta t v| = 1 := by
          rw [Real.cos_abs]; exact hcos
        have := Real.arccos_cos (abs_nonneg (3 * c * fibDelta t v)) hangle_le
        rw [hcos_abs, Real.arccos_one] at this
        exact this.symm
      exact abs_eq_zero.mp habs
    have h3c : 3 * c ≠ 0 := by linarith
    exact (mul_eq_zero.mp hth).resolve_left h3c
  have hm0 : fibM t v = 0 := by simp [fibM, hh0, hd0]
  linarith

lemma fibRetractRaw_zero {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2} (hg : FiberGood t (mkP1 v)) :
    mkP1 ⟨fibRetractRaw 0 t v, fibRetractRaw_ne_zero 0 ht hg⟩ = mkP1 v := by
  have ha_pos : 0 < ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  have hden := fibH_denom_pos ht v
  let S := Real.sqrt (‖v.1.1‖ ^ 2 + (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hden
  have h1ph : Real.sqrt (1 + fibH t v) = Real.sqrt 2 * ‖v.1.1‖ / S := by
    have heq : 1 + fibH t v =
        2 * ‖v.1.1‖ ^ 2 / (‖v.1.1‖ ^ 2 + (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2) := by
      unfold fibH; field_simp [ne_of_gt hden]; ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (norm_nonneg _)]
  have h1mh : Real.sqrt (1 - fibH t v) = Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) * ‖v.1.2‖ / S := by
    have heq : 1 - fibH t v = 2 * ((‖t‖ ^ (1 / 3 : ℝ)) * ‖v.1.2‖) ^ 2 /
        (‖v.1.1‖ ^ 2 + (‖t‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖v.1.2‖ ^ 2) := by
      unfold fibH; field_simp [ne_of_gt hden]; ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (mul_nonneg (le_of_lt ha_pos) (norm_nonneg _)), mul_assoc]
  apply Quotient.sound
  refine ⟨((Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) / S : ℝ) : ℂ),
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity)), ?_⟩
  apply Prod.ext
  · change (Real.sqrt (1 + ((1 - (0 : ℝ)) + 0 / fibM t v) * fibH t v) : ℂ) *
      ((‖t‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * unitC v.1.1 *
      Complex.exp (Complex.I * (((((1 - (0 : ℝ)) + 0 / fibM t v) - 1) * fibDelta t v : ℝ) : ℂ)) =
      ((Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) / S : ℝ) : ℂ) * v.1.1
    simp only [sub_zero, zero_div, add_zero, one_mul, sub_self, zero_mul, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, h1ph]
    calc ((Real.sqrt 2 * ‖v.1.1‖ / S : ℝ) : ℂ) * ((‖t‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * unitC v.1.1
        = ((Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) / S : ℝ) : ℂ) * ((‖v.1.1‖ : ℂ) * unitC v.1.1) := by
          push_cast; ring
      _ = _ := by rw [norm_mul_unitC]
  · change (Real.sqrt (1 - ((1 - (0 : ℝ)) + 0 / fibM t v) * fibH t v) : ℂ) * unitC v.1.2 =
      ((Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) / S : ℝ) : ℂ) * v.1.2
    simp only [sub_zero, zero_div, add_zero, one_mul, h1mh]
    calc ((Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) * ‖v.1.2‖ / S : ℝ) : ℂ) * unitC v.1.2
        = ((Real.sqrt 2 * (‖t‖ ^ (1 / 3 : ℝ)) / S : ℝ) : ℂ) * ((‖v.1.2‖ : ℂ) * unitC v.1.2) := by
          push_cast; ring
      _ = _ := by rw [norm_mul_unitC]

lemma fibRetractRaw_one_mem_core {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2}
    (hg : FiberGood t (mkP1 v)) :
    FiberCore t (mkP1 ⟨fibRetractRaw 1 t v, fibRetractRaw_ne_zero 1 ht hg⟩) := by
  set z0' := (fibRetractRaw 1 t v).1
  set z1' := (fibRetractRaw 1 t v).2
  by_cases hz0 : z0' = 0
  · left
    have hz1 : z1' ≠ 0 := fun h => fibRetractRaw_ne_zero 1 ht hg (Prod.ext hz0 h)
    apply Quotient.sound
    exact ⟨z1', hz1, Prod.ext (by change z0' = z1' * 0; rw [hz0, mul_zero])
      (by change z1' = z1' * 1; rw [mul_one])⟩
  · by_cases hz1 : z1' = 0
    · right; left
      apply Quotient.sound
      exact ⟨z0', hz0, Prod.ext (by change z0' = z0' * 1; rw [mul_one])
        (by change z1' = z0' * 0; rw [hz1, mul_zero])⟩
    · right; right
      have hm_pos : 0 < fibM t v := fibM_pos ht hg
      have hv1 : v.1.1 ≠ 0 := fun h0 => hz0 (by simp [z0', fibRetractRaw, unitC, h0])
      have hv2 : v.1.2 ≠ 0 := fun h0 => hz1 (by simp [z1', fibRetractRaw, unitC, h0])
      have ha_pos : 0 < ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
      let c := (fibM t v)⁻¹
      have hc_eq : (1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / fibM t v = c := by simp [c, one_div]
      -- Neither 1 + c*h = 0 nor 1 - c*h = 0 since z0' ≠ 0 and z1' ≠ 0, so |h| < m!
      have h1ph_pos : 0 < Real.sqrt (1 + c * fibH t v) := by
        have hne : Real.sqrt (1 + c * fibH t v) ≠ 0 := by
          intro h; apply hz0
          change (Real.sqrt (1 + ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / fibM t v) * fibH t v) : ℂ)
            * _ * _ * _ = 0
          rw [hc_eq, h]; simp
        exact lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm
      have h1mh_pos : 0 < Real.sqrt (1 - c * fibH t v) := by
        have hne : Real.sqrt (1 - c * fibH t v) ≠ 0 := by
          intro h; apply hz1
          change (Real.sqrt (1 - ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / fibM t v) * fibH t v) : ℂ)
            * _ = 0
          rw [hc_eq, h]; simp
        exact lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm
      have hlt_m : |fibH t v| < fibM t v := by
        refine lt_of_le_of_ne (le_max_left _ _) fun heq => ?_
        rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
        · have : 1 - c * fibH t v = 0 := by
            dsimp only [c]; rw [hpos, inv_mul_cancel₀ (ne_of_gt hm_pos)]; ring
          rw [this, Real.sqrt_zero] at h1mh_pos; exact lt_irrefl _ h1mh_pos
        · have : 1 + c * fibH t v = 0 := by
            dsimp only [c]; rw [hneg, mul_neg, inv_mul_cancel₀ (ne_of_gt hm_pos)]; ring
          rw [this, Real.sqrt_zero] at h1ph_pos; exact lt_irrefl _ h1ph_pos
      have hm_delta : fibM t v = (3 / Real.pi) * |fibDelta t v| := by
        unfold fibM at hlt_m ⊢
        rcases le_total |fibH t v| ((3 / Real.pi) * |fibDelta t v|) with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hlt_m; exact absurd hlt_m (lt_irrefl _)
      have hangle : |3 * c * fibDelta t v| = Real.pi := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (inv_pos.mpr hm_pos), hm_delta]
        have hd_ne : |fibDelta t v| ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hm_delta; linarith
        field_simp [ne_of_gt Real.pi_pos, hd_ne]
      have hexp_neg : Complex.exp (((3 * c * fibDelta t v : ℝ) : ℂ) * Complex.I) = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hangle with hp | hn
        · rw [hp]; exact Complex.exp_pi_mul_I
        · rw [hn]; simp [Complex.exp_neg, Complex.exp_pi_mul_I]
      let u := v.1.1 ^ 3 / (t * v.1.2 ^ 3)
      have hu_ne : u ≠ 0 := div_ne_zero (pow_ne_zero 3 hv1) (mul_ne_zero ht (pow_ne_zero 3 hv2))
      let R : ℝ := (Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) /
          Real.sqrt (1 - c * fibH t v)) ^ 3 * (‖v.1.2‖ / ‖v.1.1‖) ^ 3 * ‖u‖
      have hR_pos : 0 < R := by
        have hn1 : 0 < ‖v.1.1‖ := norm_pos_iff.mpr hv1
        have hn2 : 0 < ‖v.1.2‖ := norm_pos_iff.mpr hv2
        have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        positivity
      have hu_eq : z0' ^ 3 / (t * z1' ^ 3) = (-R : ℝ) := by
        have hunit : (unitC v.1.1) ^ 3 / (t * (unitC v.1.2) ^ 3) =
            (((‖v.1.2‖ / ‖v.1.1‖) ^ 3 : ℝ) : ℂ) * u := by
          have hn1 : (‖v.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv1)
          have hn2 : (‖v.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv2)
          simp only [unitC, hv1, hv2, ↓reduceIte, u]
          push_cast; field_simp [hn1, hn2, ht, hv2]
        have hu_polar : u = (‖u‖ : ℂ) * Complex.exp (((3 * fibDelta t v : ℝ) : ℂ) * Complex.I) := by
          have harg : (3 * fibDelta t v : ℝ) = Complex.arg u := by unfold fibDelta; ring
          rw [harg]
          exact (Complex.norm_mul_exp_arg_mul_I u).symm
        have hz03 : z0' ^ 3 =
            ((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ)) ^ 3 : ℝ) *
            (unitC v.1.1) ^ 3 *
              Complex.exp ((((3 * (c - 1) * fibDelta t v : ℝ) : ℂ)) * Complex.I) := by
          change ((Real.sqrt (1 +
            ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / fibM t v) * fibH t v) : ℂ) *
            ((‖t‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * unitC v.1.1 *
            Complex.exp (Complex.I * (((((1 - ((1 : I) : ℝ)) +
              ((1 : I) : ℝ) / fibM t v) - 1) * fibDelta t v : ℝ) : ℂ))) ^ 3 = _
          rw [hc_eq, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul]
          push_cast
          have harg : (3 : ℂ) * (Complex.I * ((c - 1) * fibDelta t v)) =
              (3 * (c - 1) * fibDelta t v) * Complex.I := by ring
          rw [harg]; ring
        have hz13 : z1' ^ 3 = ((Real.sqrt (1 - c * fibH t v) ^ 3 : ℝ) : ℂ) * (unitC v.1.2) ^ 3 := by
          change ((Real.sqrt (1 -
            ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / fibM t v) * fibH t v) : ℂ) *
            unitC v.1.2) ^ 3 = _
          rw [hc_eq, mul_pow]; push_cast; ring
        rw [hz03, hz13]
        have hr1 : (Real.sqrt (1 - c * fibH t v) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt h1mh_pos)
        have hdiv_rearr :
            (((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ)) ^ 3 : ℝ) : ℂ) *
            (unitC v.1.1) ^ 3 * Complex.exp ((((3 * (c - 1) * fibDelta t v : ℝ) : ℂ)) * Complex.I) /
            (t * (((Real.sqrt (1 - c * fibH t v) ^ 3 : ℝ) : ℂ) * (unitC v.1.2) ^ 3)) =
            (((Real.sqrt (1 + c * fibH t v) * ‖t‖ ^ (1 / 3 : ℝ) /
                Real.sqrt (1 - c * fibH t v)) ^ 3 : ℝ) : ℂ) *
            ((unitC v.1.1) ^ 3 / (t * (unitC v.1.2) ^ 3)) *
            Complex.exp ((((3 * (c - 1) * fibDelta t v : ℝ) : ℂ)) * Complex.I) := by
          push_cast; field_simp [hr1, ht]
        conv_lhs => rw [hdiv_rearr, hunit, hu_polar]
        have hexp : Complex.exp (((3 * fibDelta t v : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((3 * (c - 1) * fibDelta t v : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((3 * c * fibDelta t v : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc _ = (R : ℂ) * (Complex.exp (((3 * fibDelta t v : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((3 * (c - 1) * fibDelta t v : ℝ) : ℂ) * Complex.I)) := by
                dsimp only [R]; push_cast; ring
          _ = (R : ℂ) * (-1) := by rw [hexp, hexp_neg]
          _ = ((-R : ℝ) : ℂ) := by push_cast; ring
      have hz03_eq : z0' ^ 3 = ((-R : ℝ) : ℂ) * t * z1' ^ 3 := by
        have := (div_eq_iff (mul_ne_zero ht (pow_ne_zero 3 hz1))).mp hu_eq
        linear_combination this
      intro w hw
      rcases (mkP1_eq_iff w ⟨fibRetractRaw 1 t v, fibRetractRaw_ne_zero 1 ht hg⟩).mp hw with
        ⟨e, _, hwe⟩
      have h1 : w.1.1 = e * z0' := congrArg Prod.fst hwe
      have h2 : w.1.2 = e * z1' := congrArg Prod.snd hwe
      refine ⟨-R, neg_lt_zero.mpr hR_pos, ?_⟩
      rw [h1, h2, mul_pow, mul_pow, hz03_eq]; ring

lemma fibRetractRaw_fixed_on_core {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2}
    (hg : FiberGood t (mkP1 v)) (hc : FiberCore t (mkP1 v)) :
    mkP1 ⟨fibRetractRaw 1 t v, fibRetractRaw_ne_zero 1 ht hg⟩ = mkP1 v := by
  have ha_pos : 0 < ‖t‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  have hm1 : fibM t v = 1 := by
    apply le_antisymm (fibM_le_one ht v)
    rcases hc with h0 | h1 | hneg
    · rcases (mkP1_eq_iff v ⟨(0, 1), by simp⟩).mp h0 with ⟨e, _, he⟩
      have hv1 : v.1.1 = 0 := by simpa using congrArg Prod.fst he
      have hv2 : v.1.2 ≠ 0 := fun h => v.2 (Prod.ext hv1 h)
      have hh : fibH t v = -1 := by
        unfold fibH; simp only [hv1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_sub, zero_add]
        exact neg_div_self (ne_of_gt (mul_pos (sq_pos_of_pos ha_pos)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv2))))
      exact le_trans (by rw [hh]; norm_num) (le_max_left _ _)
    · rcases (mkP1_eq_iff v ⟨(1, 0), by simp⟩).mp h1 with ⟨e, _, he⟩
      have hv2 : v.1.2 = 0 := by simpa using congrArg Prod.snd he
      have hv1 : v.1.1 ≠ 0 := fun h => v.2 (Prod.ext h hv2)
      have hh : fibH t v = 1 := by
        unfold fibH; simp only [hv2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_zero, add_zero]
        exact div_self (ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv1)))
      exact le_trans (by rw [hh]; norm_num) (le_max_left _ _)
    · rcases hneg v rfl with ⟨r, hr, hcube⟩
      by_cases hv2 : v.1.2 = 0
      · have hv1 : v.1.1 ≠ 0 := fun h => v.2 (Prod.ext h hv2)
        have hh : fibH t v = 1 := by
          unfold fibH; simp only [hv2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, sub_zero, add_zero]
          exact div_self (ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv1)))
        exact le_trans (by rw [hh]; norm_num) (le_max_left _ _)
      · have hratio : v.1.1 ^ 3 / (t * v.1.2 ^ 3) = (r : ℂ) := by
          rw [div_eq_iff (mul_ne_zero ht (pow_ne_zero 3 hv2))]; linear_combination hcube
        have harg : Complex.arg (v.1.1 ^ 3 / (t * v.1.2 ^ 3)) = Real.pi := by
          rw [hratio, Complex.arg_ofReal_of_neg hr]
        have hd : (3 / Real.pi) * |fibDelta t v| = 1 := by
          unfold fibDelta; rw [harg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
          field_simp [ne_of_gt Real.pi_pos]
        exact le_trans (le_of_eq hd.symm) (le_max_right _ _)
  have hraw : fibRetractRaw 1 t v = fibRetractRaw 0 t v := by
    simp [fibRetractRaw, hm1]
  have := fibRetractRaw_zero ht hg
  convert this using 1
  congr 1; exact Subtype.ext hraw

-- Continuity of fibRetractRaw on { (τ, t, v) | t ≠ 0 ∧ FiberGood t (mkP1 v) }
abbrev FibDom : Type :=
  { q : I × { t : ℂ // t ≠ 0 } × NonzeroVec2 // FiberGood q.2.1.1 (mkP1 q.2.2) }

lemma continuous_fibH : Continuous (fun q : FibDom => fibH q.1.2.1.1 q.1.2.2) := by
  unfold fibH
  have ht : Continuous (fun q : FibDom => q.1.2.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have ha : Continuous (fun q : FibDom => ‖q.1.2.1.1‖ ^ (1 / 3 : ℝ)) :=
    (continuous_norm.comp ht).rpow_const (fun _ => Or.inr (by norm_num))
  have hz0 : Continuous (fun q : FibDom => ‖q.1.2.2.1.1‖ ^ 2) :=
    (continuous_norm.comp (continuous_fst.comp
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))).pow 2
  have hz1 : Continuous (fun q : FibDom => ‖q.1.2.2.1.2‖ ^ 2) :=
    (continuous_norm.comp (continuous_snd.comp
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))).pow 2
  exact (hz0.sub ((ha.pow 2).mul hz1)).div (hz0.add ((ha.pow 2).mul hz1))
    (fun q => ne_of_gt (fibH_denom_pos q.1.2.1.2 q.1.2.2))

lemma abs_arg_eq_arccos {u : ℂ} (hu : u ≠ 0) : |Complex.arg u| = Real.arccos (u.re / ‖u‖) := by
  have hcos : Real.cos |Complex.arg u| = u.re / ‖u‖ := by
    rw [Real.cos_abs, Complex.cos_arg hu]
  rw [← hcos, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi u)]

lemma continuous_fibM : Continuous (fun q : FibDom => fibM q.1.2.1.1 q.1.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q0
  have hh_cont := continuous_fibH.continuousAt (x := q0)
  by_cases hv1 : q0.1.2.2.1.1 = 0
  · -- |fibH q0| = 1, squeeze fibM between |fibH| and 1
    have hv2 : q0.1.2.2.1.2 ≠ 0 := fun h => q0.1.2.2.2 (Prod.ext hv1 h)
    have ha_pos : 0 < ‖q0.1.2.1.1‖ ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr q0.1.2.1.2) _
    have hh0 : |fibH q0.1.2.1.1 q0.1.2.2| = 1 := by
      unfold fibH; simp only [hv1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_sub, zero_add]
      rw [neg_div_self (ne_of_gt (mul_pos (sq_pos_of_pos ha_pos)
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv2))))]; norm_num
    have hm0 : fibM q0.1.2.1.1 q0.1.2.2 = 1 :=
      le_antisymm (fibM_le_one q0.1.2.1.2 q0.1.2.2) (by rw [← hh0]; exact le_max_left _ _)
    rw [ContinuousAt, hm0]
    have ht1 : Filter.Tendsto (fun q : FibDom => |fibH q.1.2.1.1 q.1.2.2|) (nhds q0) (nhds 1) := by
      rw [← hh0]; exact hh_cont.abs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      ht1 tendsto_const_nhds
      (fun q => le_max_left _ _) (fun q => fibM_le_one q.1.2.1.2 q.1.2.2)
  · by_cases hv2 : q0.1.2.2.1.2 = 0
    · have hh0 : |fibH q0.1.2.1.1 q0.1.2.2| = 1 := by
        unfold fibH; simp only [hv2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_zero, add_zero]
        rw [div_self (ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv1)))]; norm_num
      have hm0 : fibM q0.1.2.1.1 q0.1.2.2 = 1 :=
        le_antisymm (fibM_le_one q0.1.2.1.2 q0.1.2.2) (by rw [← hh0]; exact le_max_left _ _)
      rw [ContinuousAt, hm0]
      have ht1 : Filter.Tendsto
          (fun q : FibDom => |fibH q.1.2.1.1 q.1.2.2|) (nhds q0) (nhds 1) := by
        rw [← hh0]; exact hh_cont.abs
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        ht1 tendsto_const_nhds
        (fun q => le_max_left _ _) (fun q => fibM_le_one q.1.2.1.2 q.1.2.2)
    · -- Both z0 ≠ 0 and z1 ≠ 0 near q0: |fibDelta| = arccos(u.re / ‖u‖) / 3
      let uFn : FibDom → ℂ := fun q => q.1.2.2.1.1 ^ 3 / (q.1.2.1.1 * q.1.2.2.1.2 ^ 3)
      have ht_cont : Continuous (fun q : FibDom => q.1.2.1.1) :=
        continuous_subtype_val.comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
      have hz0_cont : Continuous (fun q : FibDom => q.1.2.2.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      have hz1_cont : Continuous (fun q : FibDom => q.1.2.2.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      have hu_ne0 : uFn q0 ≠ 0 :=
        div_ne_zero (pow_ne_zero 3 hv1) (mul_ne_zero q0.1.2.1.2 (pow_ne_zero 3 hv2))
      have hu_cont : ContinuousAt uFn q0 :=
        (hz0_cont.pow 3).continuousAt.div
          (ht_cont.mul (hz1_cont.pow 3)).continuousAt
          (mul_ne_zero q0.1.2.1.2 (pow_ne_zero 3 hv2))
      have hopen : ∀ᶠ q in nhds q0, uFn q ≠ 0 :=
        hu_cont.eventually (isOpen_ne.mem_nhds hu_ne0)
      have habs_d : ContinuousAt (fun q : FibDom => |fibDelta q.1.2.1.1 q.1.2.2|) q0 := by
        have hcongr : (fun q : FibDom => |fibDelta q.1.2.1.1 q.1.2.2|) =ᶠ[nhds q0]
            (fun q : FibDom => Real.arccos ((uFn q).re / ‖uFn q‖) / 3) := by
          filter_upwards [hopen] with q hq
          unfold fibDelta
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_arg_eq_arccos hq]
        refine ContinuousAt.congr ?_ hcongr.symm
        exact ((Real.continuous_arccos.continuousAt.comp
          ((Complex.continuous_re.continuousAt.comp hu_cont).div
            (continuous_norm.continuousAt.comp hu_cont) (norm_ne_zero_iff.mpr hu_ne0))).div_const 3)
      exact hh_cont.abs.max (continuousAt_const.mul habs_d)

lemma continuous_fibRetractRaw :
    Continuous (fun q : FibDom => fibRetractRaw q.1.1 q.1.2.1.1 q.1.2.2) := by
  have hτ : Continuous (fun q : FibDom => (q.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have ht : Continuous (fun q : FibDom => q.1.2.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have ha : Continuous (fun q : FibDom => ‖q.1.2.1.1‖ ^ (1 / 3 : ℝ)) :=
    (continuous_norm.comp ht).rpow_const (fun _ => Or.inr (by norm_num))
  have hz0 : Continuous (fun q : FibDom => q.1.2.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hz1 : Continuous (fun q : FibDom => q.1.2.2.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hc : Continuous (fun q : FibDom =>
      (1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) :=
    (continuous_const.sub hτ).add (hτ.div continuous_fibM
      (fun q => ne_of_gt (fibM_pos q.1.2.1.2 q.2)))
  have hs1p : Continuous (fun q : FibDom =>
      Real.sqrt (1 + ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) *
        fibH q.1.2.1.1 q.1.2.2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hc.mul continuous_fibH))
  have hs1m : Continuous (fun q : FibDom =>
      Real.sqrt (1 - ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) *
        fibH q.1.2.1.1 q.1.2.2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hc.mul continuous_fibH))
  refine Continuous.prodMk ?_ ?_
  · -- First coordinate: √(1 + c h) * a * unitC z0 * exp(I * (c - 1) * δ)
    rw [continuous_iff_continuousAt]
    intro q0
    by_cases hv1 : q0.1.2.2.1.1 = 0
    · -- √(1 + c0 h0) = 0; squeeze norm to 0
      have hv2 : q0.1.2.2.1.2 ≠ 0 := fun h => q0.1.2.2.2 (Prod.ext hv1 h)
      have ha0 : 0 < ‖q0.1.2.1.1‖ ^ (1 / 3 : ℝ) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr q0.1.2.1.2) _
      have hh0 : fibH q0.1.2.1.1 q0.1.2.2 = -1 := by
        unfold fibH; simp only [hv1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_sub, zero_add]
        exact neg_div_self (ne_of_gt (mul_pos (sq_pos_of_pos ha0)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv2))))
      have hm0 : fibM q0.1.2.1.1 q0.1.2.2 = 1 :=
        le_antisymm (fibM_le_one q0.1.2.1.2 q0.1.2.2)
          (by
            have hab : |fibH q0.1.2.1.1 q0.1.2.2| = 1 := by rw [hh0]; norm_num
            rw [← hab]; exact le_max_left _ _)
      have hval0 : (fibRetractRaw q0.1.1 q0.1.2.1.1 q0.1.2.2).1 = 0 := by
        simp [fibRetractRaw, unitC, hv1]
      change Filter.Tendsto _ (nhds q0) (nhds (fibRetractRaw q0.1.1 q0.1.2.1.1 q0.1.2.2).1)
      rw [hval0]
      refine squeeze_zero_norm (a := fun q : FibDom =>
          Real.sqrt (1 + ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) *
            fibH q.1.2.1.1 q.1.2.2) * ‖q.1.2.1.1‖ ^ (1 / 3 : ℝ)) ?_ ?_
      · intro q
        change ‖(Real.sqrt (1 + _ * fibH q.1.2.1.1 q.1.2.2) : ℂ) *
            ((‖q.1.2.1.1‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * unitC q.1.2.2.1.1 *
            Complex.exp (Complex.I * (((_ * fibDelta q.1.2.1.1 q.1.2.2) : ℝ) : ℂ))‖ ≤ _
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          show Complex.I * (((_ * fibDelta q.1.2.1.1 q.1.2.2) : ℝ) : ℂ) =
            (((_ * fibDelta q.1.2.1.1 q.1.2.2) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hnn : 0 ≤ Real.sqrt (1 + ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) *
            fibH q.1.2.1.1 q.1.2.2) * ‖q.1.2.1.1‖ ^ (1 / 3 : ℝ) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
        calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left (norm_unitC_le_one _) hnn
          _ = _ := mul_one _
      · have hval : Real.sqrt (1 + ((1 - (q0.1.1 : ℝ)) + (q0.1.1 : ℝ) / fibM q0.1.2.1.1 q0.1.2.2) *
            fibH q0.1.2.1.1 q0.1.2.2) * ‖q0.1.2.1.1‖ ^ (1 / 3 : ℝ) = 0 := by simp [hh0, hm0]
        rw [← hval]
        exact (hs1p.mul ha).continuousAt
    · -- z0 ≠ 0 at q0, so unitC z0 is continuous at q0; need continuity of (c - 1) * δ
      have hunit0 : ContinuousAt (fun q : FibDom => unitC q.1.2.2.1.1) q0 := by
        have hopen : ∀ᶠ q in nhds q0, q.1.2.2.1.1 ≠ 0 :=
          hz0.continuousAt.eventually (isOpen_ne.mem_nhds hv1)
        have hcongr : (fun q : FibDom => unitC q.1.2.2.1.1) =ᶠ[nhds q0]
            (fun q : FibDom => q.1.2.2.1.1 / (‖q.1.2.2.1.1‖ : ℂ)) := by
          filter_upwards [hopen] with q hq; simp [unitC, hq]
        refine ContinuousAt.congr ?_ hcongr.symm
        exact hz0.continuousAt.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp hz0)).continuousAt
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv1))
      have hphase : ContinuousAt (fun q : FibDom =>
          (((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) - 1) *
            fibDelta q.1.2.1.1 q.1.2.2) q0 := by
        by_cases hcm1 : ((1 - (q0.1.1 : ℝ)) + (q0.1.1 : ℝ) / fibM q0.1.2.1.1 q0.1.2.2) - 1 = 0
        · rw [ContinuousAt, hcm1, zero_mul]
          refine squeeze_zero_norm (a := fun q : FibDom =>
              |((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) - 1| *
                (Real.pi / 3)) ?_ ?_
          · intro q
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_fibDelta_le _ _) (abs_nonneg _)
          · have hval : |((1 - (q0.1.1 : ℝ)) + (q0.1.1 : ℝ) / fibM q0.1.2.1.1 q0.1.2.2) - 1| *
                (Real.pi / 3) = 0 := by simp [hcm1]
            rw [← hval]
            exact ((hc.sub (continuous_const (y := (1 : ℝ)))).abs.mul
              (continuous_const (y := Real.pi / 3))).continuousAt
        · -- c0 ≠ 1 implies m0 < 1, so z1 ≠ 0 and u0 ∈ slitPlane!
          have hm_lt1 : fibM q0.1.2.1.1 q0.1.2.2 < 1 := by
            refine lt_of_le_of_ne (fibM_le_one q0.1.2.1.2 q0.1.2.2) fun hm1 => hcm1 ?_
            rw [hm1]; ring
          have hv2 : q0.1.2.2.1.2 ≠ 0 := by
            intro h0
            have hh0 : fibH q0.1.2.1.1 q0.1.2.2 = 1 := by
              unfold fibH; simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, mul_zero, sub_zero, add_zero]
              exact div_self (ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv1)))
            have : 1 ≤ fibM q0.1.2.1.1 q0.1.2.2 :=
              calc (1 : ℝ) = |fibH q0.1.2.1.1 q0.1.2.2| := by rw [hh0]; norm_num
                _ ≤ fibM q0.1.2.1.1 q0.1.2.2 := le_max_left _ _
            linarith
          have hu_slit :
              q0.1.2.2.1.1 ^ 3 / (q0.1.2.1.1 * q0.1.2.2.1.2 ^ 3) ∈ Complex.slitPlane := by
            have hu_ne : q0.1.2.2.1.1 ^ 3 / (q0.1.2.1.1 * q0.1.2.2.1.2 ^ 3) ≠ 0 :=
              div_ne_zero (pow_ne_zero 3 hv1) (mul_ne_zero q0.1.2.1.2 (pow_ne_zero 3 hv2))
            rw [Complex.mem_slitPlane_iff]
            by_contra hns
            push Not at hns
            have hre_neg : (q0.1.2.2.1.1 ^ 3 / (q0.1.2.1.1 * q0.1.2.2.1.2 ^ 3)).re < 0 :=
              lt_of_le_of_ne hns.1 fun h0 => hu_ne (Complex.ext h0 hns.2)
            have harg :
                Complex.arg (q0.1.2.2.1.1 ^ 3 / (q0.1.2.1.1 * q0.1.2.2.1.2 ^ 3)) = Real.pi := by
              have heq : q0.1.2.2.1.1 ^ 3 / (q0.1.2.1.1 * q0.1.2.2.1.2 ^ 3) =
                  ((q0.1.2.2.1.1 ^ 3 / (q0.1.2.1.1 * q0.1.2.2.1.2 ^ 3)).re : ℂ) :=
                Complex.ext rfl (by simp [hns.2])
              rw [heq, Complex.arg_ofReal_of_neg hre_neg]
            have hd1 : (3 / Real.pi) * |fibDelta q0.1.2.1.1 q0.1.2.2| = 1 := by
              unfold fibDelta; rw [harg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
              field_simp [ne_of_gt Real.pi_pos]
            have : 1 ≤ fibM q0.1.2.1.1 q0.1.2.2 := by rw [← hd1]; exact le_max_right _ _
            linarith
          have hu_cont : ContinuousAt
              (fun q : FibDom => q.1.2.2.1.1 ^ 3 / (q.1.2.1.1 * q.1.2.2.1.2 ^ 3)) q0 :=
            (hz0.pow 3).continuousAt.div (ht.mul (hz1.pow 3)).continuousAt
              (mul_ne_zero q0.1.2.1.2 (pow_ne_zero 3 hv2))
          have hd_cont : ContinuousAt (fun q : FibDom => fibDelta q.1.2.1.1 q.1.2.2) q0 :=
            (ContinuousAt.comp (g := Complex.arg)
              (f := fun q : FibDom => q.1.2.2.1.1 ^ 3 / (q.1.2.1.1 * q.1.2.2.1.2 ^ 3))
              (Complex.continuousAt_arg hu_slit) hu_cont).div_const 3
          exact (hc.sub continuous_const).continuousAt.mul hd_cont
      exact ((((Complex.continuous_ofReal.comp hs1p).continuousAt.mul
        (Complex.continuous_ofReal.comp ha).continuousAt).mul hunit0).mul
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hphase))))
  · -- Second coordinate: √(1 - c h) * unitC z1
    rw [continuous_iff_continuousAt]
    intro q0
    by_cases hv2 : q0.1.2.2.1.2 = 0
    · have hv1 : q0.1.2.2.1.1 ≠ 0 := fun h => q0.1.2.2.2 (Prod.ext h hv2)
      have hh0 : fibH q0.1.2.1.1 q0.1.2.2 = 1 := by
        unfold fibH; simp only [hv2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_zero, add_zero]
        exact div_self (ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv1)))
      have hm0 : fibM q0.1.2.1.1 q0.1.2.2 = 1 :=
        le_antisymm (fibM_le_one q0.1.2.1.2 q0.1.2.2)
          (by
            have hab : |fibH q0.1.2.1.1 q0.1.2.2| = 1 := by rw [hh0]; norm_num
            rw [← hab]; exact le_max_left _ _)
      have hval0 : (fibRetractRaw q0.1.1 q0.1.2.1.1 q0.1.2.2).2 = 0 := by
        simp [fibRetractRaw, unitC, hv2]
      change Filter.Tendsto _ (nhds q0) (nhds (fibRetractRaw q0.1.1 q0.1.2.1.1 q0.1.2.2).2)
      rw [hval0]
      refine squeeze_zero_norm (a := fun q : FibDom =>
          Real.sqrt (1 - ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) / fibM q.1.2.1.1 q.1.2.2) *
            fibH q.1.2.1.1 q.1.2.2)) ?_ ?_
      · intro q
        change ‖(Real.sqrt (1 - _ * fibH q.1.2.1.1 q.1.2.2) : ℂ) * unitC q.1.2.2.1.2‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left (norm_unitC_le_one _) (Real.sqrt_nonneg _)
          _ = _ := mul_one _
      · have hval : Real.sqrt (1 - ((1 - (q0.1.1 : ℝ)) + (q0.1.1 : ℝ) / fibM q0.1.2.1.1 q0.1.2.2) *
            fibH q0.1.2.1.1 q0.1.2.2) = 0 := by simp [hh0, hm0]
        rw [← hval]
        exact hs1m.continuousAt
    · have hunit1 : ContinuousAt (fun q : FibDom => unitC q.1.2.2.1.2) q0 := by
        have hopen : ∀ᶠ q in nhds q0, q.1.2.2.1.2 ≠ 0 :=
          hz1.continuousAt.eventually (isOpen_ne.mem_nhds hv2)
        have hcongr : (fun q : FibDom => unitC q.1.2.2.1.2) =ᶠ[nhds q0]
            (fun q : FibDom => q.1.2.2.1.2 / (‖q.1.2.2.1.2‖ : ℂ)) := by
          filter_upwards [hopen] with q hq; simp [unitC, hq]
        refine ContinuousAt.congr ?_ hcongr.symm
        exact hz1.continuousAt.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp hz1)).continuousAt
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv2))
      exact (Complex.continuous_ofReal.comp hs1m).continuousAt.mul hunit1

open Classical in
noncomputable def fibRetractP1 (τ : I) (t : ℂ) (ht : t ≠ 0) (z : P1C) : P1C :=
  Quotient.liftOn z
    (fun v => if hg : FiberGood t (mkP1 v) then
        mkP1 ⟨fibRetractRaw τ t v, fibRetractRaw_ne_zero τ ht hg⟩
      else mkP1 v)
    (fun v w ⟨d, hd, hdw⟩ => by
      have hvw : mkP1 v = mkP1 w := Quotient.sound ⟨d, hd, hdw⟩
      by_cases hgw : FiberGood t (mkP1 w)
      · have hgv : FiberGood t (mkP1 v) := hvw ▸ hgw
        rw [dif_pos hgv, dif_pos hgw]
        have hv_eq : v = ⟨d • w.1, smul_ne_zero hd w.2⟩ := Subtype.ext hdw
        have hsc := fibRetractRaw_scale τ (t := t) hd w
        apply Quotient.sound
        refine ⟨d / (‖d‖ : ℂ),
          div_ne_zero hd (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)), ?_⟩
        simpa [hv_eq] using hsc
      · have hgv : ¬ FiberGood t (mkP1 v) := hvw ▸ hgw
        rw [dif_neg hgv, dif_neg hgw, hvw])

open Classical in
lemma fibRetractP1_mk (τ : I) {t : ℂ} (ht : t ≠ 0) {v : NonzeroVec2}
    (hg : FiberGood t (mkP1 v)) :
    fibRetractP1 τ t ht (mkP1 v) = mkP1 ⟨fibRetractRaw τ t v, fibRetractRaw_ne_zero τ ht hg⟩ := by
  unfold fibRetractP1
  change (if h : FiberGood t (mkP1 v) then _ else _) = _
  rw [dif_pos hg]

noncomputable def u2BaseEquivCore : U2Base ≃ₕ U2Core := by
  let S : Set U2Base := { p | FiberCore p.1.1.1.1.1 p.1.1.1.2 }
  let Hfun : I × U2Base → U2Base := fun q =>
    ⟨⟨⟨(q.2.1.1.1.1, fibRetractP1 q.1 q.2.1.1.1.1.1 q.2.1.1.1.1.2.1 q.2.1.1.1.2),
       Quotient.inductionOn q.2.1.1.1.2
         (fun v hv => by
           change FiberGood q.2.1.1.1.1.1
             (fibRetractP1 q.1 q.2.1.1.1.1.1 q.2.1.1.1.1.2.1 (mkP1 v))
           rw [fibRetractP1_mk q.1 q.2.1.1.1.1.2.1 hv]
           exact fibRetractRaw_fiberGood q.1 q.2.1.1.1.1.2.1 hv) q.2.1.1.2⟩,
      q.2.1.2⟩, q.2.2⟩
  have hH_cont : Continuous Hfun := by
    let U1BaseT := { t : ℂ // (t ≠ 0 ∧ t ≠ 1) ∧ ‖t - 1 / 2‖ ≤ 1 ∧ t ∈ ThetaBase }
    let DomRaw := { q : (I × U1BaseT) × NonzeroVec2 // FiberGood q.1.2.1 (mkP1 q.2) }
    let pi : DomRaw → I × U2Base := fun q =>
      (q.1.1.1, ⟨⟨⟨(⟨q.1.1.2.1, q.1.1.2.2.1⟩, mkP1 q.1.2), q.2⟩, q.1.1.2.2.2.1⟩, q.1.1.2.2.2.2⟩)
    have hpi_open : IsOpenMap pi := by
      let F : (I × U1BaseT) × NonzeroVec2 → (I × U1BaseT) × P1C :=
        Prod.map id (Quotient.mk p1Setoid)
      have hF_open : IsOpenMap F := IsOpenMap.id.prodMap isOpenMap_mkP1
      let T : Set ((I × U1BaseT) × P1C) := { p | FiberGood p.1.2.1 p.2 }
      let eT : T ≃ₜ I × U2Base := {
        toFun := fun p => (p.1.1.1, ⟨⟨⟨(⟨p.1.1.2.1, p.1.1.2.2.1⟩, p.1.2), p.2⟩,
          p.1.1.2.2.2.1⟩, p.1.1.2.2.2.2⟩)
        invFun := fun q => ⟨((q.1, ⟨q.2.1.1.1.1.1, q.2.1.1.1.1.2, q.2.1.2, q.2.2⟩), q.2.1.1.1.2),
          q.2.1.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          have ht : Continuous (fun p : T => (⟨p.1.1.2.1, p.1.1.2.2.1⟩ : U1Aff)) :=
            (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
          have haff : Continuous (fun p : T =>
              (⟨(⟨p.1.1.2.1, p.1.1.2.2.1⟩, p.1.2), p.2⟩ : U2Aff)) :=
            (ht.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
          have hdisk : Continuous (fun p : T =>
              (⟨⟨(⟨p.1.1.2.1, p.1.1.2.2.1⟩, p.1.2), p.2⟩, p.1.1.2.2.2.1⟩ : U2Disk)) :=
            haff.subtype_mk _
          exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (hdisk.subtype_mk _)
        continuous_invFun := by
          refine Continuous.subtype_mk
            (Continuous.prodMk (Continuous.prodMk continuous_fst ?_) ?_) _
          · exact (continuous_subtype_val.comp (continuous_fst.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
          · exact continuous_snd.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
      }
      have hres_open : IsOpenMap (T.restrictPreimage F) := by
        intro U hU
        rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
        rw [isOpen_induced_iff]
        refine ⟨F '' V, hF_open V hV, ?_⟩
        ext ⟨y, hy⟩
        simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.restrictPreimage]
        constructor
        · rintro ⟨x, hxV, rfl⟩
          exact ⟨x, hy, hxV, rfl⟩
        · rintro ⟨x, _, hxV, hxy⟩
          exact ⟨x, hxV, congrArg Subtype.val hxy⟩
      exact eT.isOpenMap.comp hres_open
    have hpi_cont : Continuous pi := by
      have ht : Continuous (fun q : DomRaw => (⟨q.1.1.2.1, q.1.1.2.2.1⟩ : U1Aff)) :=
        (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
      have haff : Continuous (fun q : DomRaw =>
          (⟨(⟨q.1.1.2.1, q.1.1.2.2.1⟩, mkP1 q.1.2), q.2⟩ : U2Aff)) :=
        (ht.prodMk
          (continuous_quot_mk.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      have hdisk : Continuous (fun q : DomRaw =>
          (⟨⟨(⟨q.1.1.2.1, q.1.1.2.2.1⟩, mkP1 q.1.2), q.2⟩, q.1.1.2.2.2.1⟩ : U2Disk)) :=
        haff.subtype_mk _
      exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hdisk.subtype_mk _)
    have hpi_surj : Function.Surjective pi := by
      rintro ⟨τ, x⟩
      obtain ⟨v, hv⟩ := Quotient.exists_rep x.1.1.1.2
      have hfg : FiberGood x.1.1.1.1.1 (mkP1 v) := by
        change FiberGood x.1.1.1.1.1 ⟦v⟧; rw [hv]; exact x.1.1.2
      exact ⟨⟨((τ, ⟨x.1.1.1.1.1, x.1.1.1.1.2, x.1.2, x.2⟩), v), hfg⟩,
        Prod.ext rfl (Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl hv))))⟩
    have hpi_quot : Topology.IsQuotientMap pi := hpi_open.isQuotientMap hpi_cont hpi_surj
    rw [hpi_quot.continuous_iff]
    have ht_out : Continuous (fun q : DomRaw => (⟨q.1.1.2.1, q.1.1.2.2.1⟩ : U1Aff)) :=
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    have hz_out : Continuous (fun q : DomRaw => (Hfun (pi q)).1.1.1.2) := by
      let toDom : DomRaw → FibDom := fun q =>
        ⟨(q.1.1.1, ⟨q.1.1.2.1, q.1.1.2.2.1.1⟩, q.1.2), q.2⟩
      have htoDom : Continuous toDom := by
        refine Continuous.subtype_mk (Continuous.prodMk
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
          (Continuous.prodMk
            ((continuous_subtype_val.comp
              (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _)
            (continuous_snd.comp continuous_subtype_val))) _
      have hEq : (fun q : DomRaw => (Hfun (pi q)).1.1.1.2) =
          (fun q : DomRaw => mkP1 ⟨fibRetractRaw q.1.1.1 q.1.1.2.1 q.1.2,
            fibRetractRaw_ne_zero q.1.1.1 q.1.1.2.2.1.1 q.2⟩) := by
        funext q
        exact fibRetractP1_mk q.1.1.1 q.1.1.2.2.1.1 q.2
      rw [hEq]
      exact continuous_quot_mk.comp ((continuous_fibRetractRaw.comp htoDom).subtype_mk _)
    have haff_out : Continuous (fun q : DomRaw => (Hfun (pi q)).1.1) :=
      (ht_out.prodMk hz_out).subtype_mk _
    have hdisk_out : Continuous (fun q : DomRaw => (Hfun (pi q)).1) := haff_out.subtype_mk _
    exact hdisk_out.subtype_mk _
  refine homotopyEquivOfDeformRetract (S := S) ⟨Hfun, hH_cont⟩ ?_ ?_ ?_
  · intro x
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · change fibRetractP1 0 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.2 = x.1.1.1.2
      refine Quotient.inductionOn x.1.1.1.2 (fun v hv => ?_) x.1.1.2
      change fibRetractP1 0 x.1.1.1.1.1 x.1.1.1.1.2.1 (mkP1 v) = mkP1 v
      rw [fibRetractP1_mk 0 x.1.1.1.1.2.1 hv]
      exact fibRetractRaw_zero x.1.1.1.1.2.1 hv
  · intro x
    change FiberCore x.1.1.1.1.1 (fibRetractP1 1 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.2)
    refine Quotient.inductionOn x.1.1.1.2 (fun v hv => ?_) x.1.1.2
    change FiberCore x.1.1.1.1.1 (fibRetractP1 1 x.1.1.1.1.1 x.1.1.1.1.2.1 (mkP1 v))
    rw [fibRetractP1_mk 1 x.1.1.1.1.2.1 hv]
    exact fibRetractRaw_one_mem_core x.1.1.1.1.2.1 hv
  · intro x hx
    change FiberCore x.1.1.1.1.1 x.1.1.1.2 at hx
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · change fibRetractP1 1 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.2 = x.1.1.1.2
      refine Quotient.inductionOn x.1.1.1.2 (fun v hv hc => ?_) x.1.1.2 hx
      change fibRetractP1 1 x.1.1.1.1.1 x.1.1.1.1.2.1 (mkP1 v) = mkP1 v
      rw [fibRetractP1_mk 1 x.1.1.1.1.2.1 hv]
      exact fibRetractRaw_fixed_on_core x.1.1.1.1.2.1 hv hc


-- Covering map P : Tree3 × Tree3 → U2Core and G0-action
-- ============================================================

def epsF (l : List (Fin 3)) : Fin 3 := epsList l

lemma epsF_nil : epsF [] = 0 := rfl
lemma epsF_red (l : List (Fin 3)) : epsF (red l) = epsF l := epsList_red l
lemma epsF_append_even (l₁ l₂ : List (Fin 3)) (h : Even l₁.length) :
    epsF (l₁ ++ l₂) = epsF l₁ + epsF l₂ := epsList_append_even l₁ l₂ h
lemma epsF_singleton (k : Fin 3) : epsF [k] = if k = 0 then 1 else 0 := by
  fin_cases k <;> rfl

noncomputable def zetaPow (m : Fin 3) : ℂ := zeta3 ^ m.val

lemma zetaPow_zero : zetaPow 0 = 1 := by simp [zetaPow]
lemma zetaPow_one : zetaPow 1 = zeta3 := by simp [zetaPow]

lemma zetaPow_add (m n : Fin 3) : zetaPow (m + n) = zetaPow m * zetaPow n := by
  fin_cases m <;> fin_cases n <;> simp only [zetaPow]
  all_goals first
    | (change zeta3 ^ 0 = zeta3 ^ 0 * zeta3 ^ 0; ring)
    | (change zeta3 ^ 1 = zeta3 ^ 0 * zeta3 ^ 1; ring)
    | (change zeta3 ^ 2 = zeta3 ^ 0 * zeta3 ^ 2; ring)
    | (change zeta3 ^ 1 = zeta3 ^ 1 * zeta3 ^ 0; ring)
    | (change zeta3 ^ 2 = zeta3 ^ 1 * zeta3 ^ 1; ring)
    | (change zeta3 ^ 0 = zeta3 ^ 1 * zeta3 ^ 2
       rw [show zeta3 ^ 1 * zeta3 ^ 2 = zeta3 ^ 3 by ring, zeta3_cubed, pow_zero])
    | (change zeta3 ^ 2 = zeta3 ^ 2 * zeta3 ^ 0; ring)
    | (change zeta3 ^ 0 = zeta3 ^ 2 * zeta3 ^ 1
       rw [show zeta3 ^ 2 * zeta3 ^ 1 = zeta3 ^ 3 by ring, zeta3_cubed, pow_zero])
    | (change zeta3 ^ 1 = zeta3 ^ 2 * zeta3 ^ 2
       rw [show zeta3 ^ 2 * zeta3 ^ 2 = zeta3 ^ 3 * zeta3 by ring, zeta3_cubed, one_mul, pow_one])

lemma zetaPow_ne_zero (m : Fin 3) : zetaPow m ≠ 0 := pow_ne_zero _ zeta3_ne_zero

lemma zetaPow_cubed (m : Fin 3) : (zetaPow m) ^ 3 = 1 := by
  unfold zetaPow; rw [← pow_mul, mul_comm, pow_mul, zeta3_cubed, one_pow]

lemma norm_zeta3 : ‖zeta3‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : ‖zeta3‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [zeta3, ← sq]
    linarith
  nlinarith [norm_nonneg zeta3]

lemma norm_zetaPow (m : Fin 3) : ‖zetaPow m‖ = 1 := by
  simp [zetaPow, norm_zeta3]

lemma zetaPow_inj : Function.Injective zetaPow := zeta3_pow_inj

lemma zeta3_eq_exp : zeta3 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num [zeta3]
  · rw [Complex.exp_ofReal_mul_I_im]
    have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]; simp [zeta3]

lemma zeta3_sum : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [zeta3, pow_two, Complex.mul_re]; ring_nf; rw [hsq]; norm_num
  · simp [zeta3, pow_two, Complex.mul_im]; ring

lemma eq_zetaPow_of_cube_eq_one {u : ℂ} (hu : u ^ 3 = 1) : ∃ k : Fin 3, u = zetaPow k := by
  have hfac : (u - 1) * (u - zeta3) * (u - zeta3 ^ 2) = 0 := by
    have h1 : (u - 1) * (u - zeta3) * (u - zeta3 ^ 2) =
        u ^ 3 - (1 + zeta3 + zeta3 ^ 2) * u ^ 2 +
        (zeta3 + zeta3 ^ 2 + zeta3 ^ 3) * u - zeta3 ^ 3 := by ring
    rw [h1, zeta3_sum, zeta3_cubed, hu]
    have h2 : zeta3 + zeta3 ^ 2 + 1 = 0 := by linear_combination zeta3_sum
    linear_combination u * h2
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, by rw [zetaPow_zero]; exact sub_eq_zero.mp h1⟩
    · exact ⟨1, by rw [zetaPow_one]; exact sub_eq_zero.mp h2⟩
  · exact ⟨2, by change u = zeta3 ^ 2; exact sub_eq_zero.mp h3⟩

lemma continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have hEq : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp) (by simp)
  rw [hEq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

-- Base arcs on ThetaBase
noncomputable def arcBase : Fin 3 → I → ℂ
  | 0, s => ⟨1 / 2 - Real.sin (Real.pi * (s : ℝ)), Real.cos (Real.pi * (s : ℝ))⟩
  | 1, s => ⟨1 / 2, 1 - 2 * (s : ℝ)⟩
  | 2, s => ⟨1 / 2 + Real.sin (Real.pi * (s : ℝ)), Real.cos (Real.pi * (s : ℝ))⟩

lemma arcBase_continuous (k : Fin 3) : Continuous (arcBase k) := by
  match k with
  | 0 =>
    exact continuous_complex_mk
      (continuous_const.sub (Real.continuous_sin.comp
        (continuous_const.mul continuous_subtype_val)))
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
  | 1 =>
    exact continuous_complex_mk continuous_const
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  | 2 =>
    exact continuous_complex_mk
      (continuous_const.add (Real.continuous_sin.comp
        (continuous_const.mul continuous_subtype_val)))
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))

lemma arcBase_zero (k : Fin 3) : arcBase k 0 = ⟨1 / 2, 1⟩ := by
  fin_cases k <;> apply Complex.ext <;> simp [arcBase]

lemma arcBase_one (k : Fin 3) : arcBase k 1 = ⟨1 / 2, -1⟩ := by
  fin_cases k <;> apply Complex.ext <;> (simp [arcBase]; try norm_num)

lemma arcBase_props (k : Fin 3) (s : I) :
    (arcBase k s ≠ 0 ∧ arcBase k s ≠ 1) ∧ ‖arcBase k s - 1 / 2‖ ≤ 1 ∧ arcBase k s ∈ ThetaBase := by
  match k with
  | 0 =>
    have hnorm : ‖arcBase 0 s - 1 / 2‖ = 1 := by
      have hsq : ‖arcBase 0 s - 1 / 2‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [arcBase, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero, sub_sub_cancel_left]
        have := Real.sin_sq_add_cos_sq (Real.pi * (s : ℝ))
        nlinarith [sq (Real.sin (Real.pi * (s : ℝ))), sq (Real.cos (Real.pi * (s : ℝ)))]
      nlinarith [norm_nonneg (arcBase 0 s - 1 / 2)]
    refine ⟨⟨?_, ?_⟩, le_of_eq hnorm, Or.inl hnorm⟩
    · intro h0; rw [h0] at hnorm; norm_num at hnorm
    · intro h1; rw [h1] at hnorm
      have : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by norm_num
      linarith
  | 1 =>
    have hre : (arcBase 1 s).re = 1 / 2 := rfl
    have him : |(arcBase 1 s).im| ≤ 1 := by
      change |1 - 2 * (s : ℝ)| ≤ 1
      rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2]
    have hnorm : ‖arcBase 1 s - 1 / 2‖ ≤ 1 := by
      have hsq : ‖arcBase 1 s - 1 / 2‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [arcBase, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_im, zero_div, sub_self, zero_mul, zero_add, sub_zero]
        nlinarith [s.2.1, s.2.2]
      nlinarith [norm_nonneg (arcBase 1 s - 1 / 2)]
    refine ⟨⟨?_, ?_⟩, hnorm, Or.inr ⟨hre, him⟩⟩
    · intro h0; rw [h0] at hre; norm_num at hre
    · intro h1; rw [h1] at hre; norm_num at hre
  | 2 =>
    have hnorm : ‖arcBase 2 s - 1 / 2‖ = 1 := by
      have hsq : ‖arcBase 2 s - 1 / 2‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [arcBase, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero, add_sub_cancel_left]
        have := Real.sin_sq_add_cos_sq (Real.pi * (s : ℝ))
        nlinarith [sq (Real.sin (Real.pi * (s : ℝ))), sq (Real.cos (Real.pi * (s : ℝ)))]
      nlinarith [norm_nonneg (arcBase 2 s - 1 / 2)]
    refine ⟨⟨?_, ?_⟩, le_of_eq hnorm, Or.inl hnorm⟩
    · intro h0; rw [h0] at hnorm; norm_num at hnorm
    · intro h1; rw [h1] at hnorm
      have : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by norm_num
      linarith

lemma cos_pi_eq_one_iff {s : I} : Real.cos (Real.pi * (s : ℝ)) = 1 ↔ s = 0 := by
  constructor
  · intro h
    have h0 : 0 ≤ Real.pi * (s : ℝ) := mul_nonneg (le_of_lt Real.pi_pos) s.2.1
    have h1 : Real.pi * (s : ℝ) ≤ Real.pi := by nlinarith [s.2.2, Real.pi_pos]
    have harc := Real.arccos_cos h0 h1
    rw [h, Real.arccos_one] at harc
    exact Subtype.ext ((mul_eq_zero.mp harc.symm).resolve_left (ne_of_gt Real.pi_pos))
  · rintro rfl; simp

lemma cos_pi_eq_neg_one_iff {s : I} : Real.cos (Real.pi * (s : ℝ)) = -1 ↔ s = 1 := by
  constructor
  · intro h
    have h0 : 0 ≤ Real.pi * (s : ℝ) := mul_nonneg (le_of_lt Real.pi_pos) s.2.1
    have h1 : Real.pi * (s : ℝ) ≤ Real.pi := by nlinarith [s.2.2, Real.pi_pos]
    have harc := Real.arccos_cos h0 h1
    rw [h, Real.arccos_neg_one] at harc
    have : (s : ℝ) = 1 := by
      have hne := ne_of_gt Real.pi_pos
      exact mul_left_cancel₀ hne (by linarith)
    exact Subtype.ext this
  · rintro rfl; simp

lemma cos_pi_inj {s s' : I} (h : Real.cos (Real.pi * (s : ℝ)) = Real.cos (Real.pi * (s' : ℝ))) :
    s = s' := by
  have h0 : 0 ≤ Real.pi * (s : ℝ) := mul_nonneg (le_of_lt Real.pi_pos) s.2.1
  have h1 : Real.pi * (s : ℝ) ≤ Real.pi := by nlinarith [s.2.2, Real.pi_pos]
  have h0' : 0 ≤ Real.pi * (s' : ℝ) := mul_nonneg (le_of_lt Real.pi_pos) s'.2.1
  have h1' : Real.pi * (s' : ℝ) ≤ Real.pi := by nlinarith [s'.2.2, Real.pi_pos]
  have heq : Real.pi * (s : ℝ) = Real.pi * (s' : ℝ) := by
    rw [← Real.arccos_cos h0 h1, ← Real.arccos_cos h0' h1', h]
  exact Subtype.ext (mul_left_cancel₀ (ne_of_gt Real.pi_pos) heq)

lemma sin_pi_pos_of_mem_Ioo {s : I} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    0 < Real.sin (Real.pi * (s : ℝ)) := by
  have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs0 (Subtype.ext h.symm)
  have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs1 (Subtype.ext h)
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

lemma arcBase_im_eq_one_iff (k : Fin 3) (s : I) : (arcBase k s).im = 1 ↔ s = 0 := by
  match k with
  | 0 => exact cos_pi_eq_one_iff
  | 1 =>
    change 1 - 2 * (s : ℝ) = 1 ↔ s = 0
    constructor
    · intro h; exact Subtype.ext (by change (s : ℝ) = 0; linarith)
    · rintro rfl; simp
  | 2 => exact cos_pi_eq_one_iff

lemma arcBase_im_eq_neg_one_iff (k : Fin 3) (s : I) : (arcBase k s).im = -1 ↔ s = 1 := by
  match k with
  | 0 => exact cos_pi_eq_neg_one_iff
  | 1 =>
    change 1 - 2 * (s : ℝ) = -1 ↔ s = 1
    constructor
    · intro h; exact Subtype.ext (by change (s : ℝ) = 1; linarith)
    · rintro rfl; simp; norm_num
  | 2 => exact cos_pi_eq_neg_one_iff

lemma arcBase_eq_iff {k k' : Fin 3} {s s' : I} :
    arcBase k s = arcBase k' s' ↔ (s = 0 ∧ s' = 0) ∨ (s = 1 ∧ s' = 1) ∨ (k = k' ∧ s = s') := by
  constructor
  · intro h
    by_cases hs0 : s = 0
    · left; refine ⟨hs0, (arcBase_im_eq_one_iff k' s').mp ?_⟩
      rw [← congrArg Complex.im h, hs0, arcBase_zero]
    by_cases hs1 : s = 1
    · right; left; refine ⟨hs1, (arcBase_im_eq_neg_one_iff k' s').mp ?_⟩
      rw [← congrArg Complex.im h, hs1, arcBase_one]
    have hs0' : s' ≠ 0 := fun h0 => hs0 ((arcBase_im_eq_one_iff k s).mp
      (by rw [congrArg Complex.im h, h0, arcBase_zero]))
    have hs1' : s' ≠ 1 := fun h1 => hs1 ((arcBase_im_eq_neg_one_iff k s).mp
      (by rw [congrArg Complex.im h, h1, arcBase_one]))
    right; right
    have hsin := sin_pi_pos_of_mem_Ioo hs0 hs1
    have hsin' := sin_pi_pos_of_mem_Ioo hs0' hs1'
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    fin_cases k <;> fin_cases k'
    · exact ⟨rfl, cos_pi_inj him⟩
    · exfalso; simp [arcBase] at hre; linarith
    · exfalso; simp [arcBase] at hre; linarith
    · exfalso; simp [arcBase] at hre; linarith
    · refine ⟨rfl, Subtype.ext ?_⟩; simp [arcBase] at him; linarith
    · exfalso; simp [arcBase] at hre; linarith
    · exfalso; simp [arcBase] at hre; linarith
    · exfalso; simp [arcBase] at hre; linarith
    · exact ⟨rfl, cos_pi_inj him⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [arcBase_zero, arcBase_zero]
    · rw [arcBase_one, arcBase_one]
    · rfl

lemma arcBase_surj {t : ℂ} (ht : t ∈ ThetaBase) : ∃ k s, arcBase k s = t := by
  rcases ht with hcirc | ⟨hre, him⟩
  · have hnsq : (t.re - 1 / 2) ^ 2 + t.im ^ 2 = 1 := by
      have h1 : ‖t - 1 / 2‖ ^ 2 = 1 := by rw [hcirc]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      simpa [Complex.sub_re, Complex.sub_im, sq] using h1
    have him_le : -1 ≤ t.im ∧ t.im ≤ 1 := by
      have : t.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t.re - 1 / 2)]
      rw [← sq_abs] at this
      exact abs_le.mp (by nlinarith [abs_nonneg t.im])
    let s : I := ⟨Real.arccos t.im / Real.pi,
      div_nonneg (Real.arccos_nonneg t.im) (le_of_lt Real.pi_pos),
      (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi t.im)⟩
    have hpis : Real.pi * (s : ℝ) = Real.arccos t.im :=
      mul_div_cancel₀ _ (ne_of_gt Real.pi_pos)
    have hcos : Real.cos (Real.pi * (s : ℝ)) = t.im := by
      rw [hpis, Real.cos_arccos him_le.1 him_le.2]
    have hsin : Real.sin (Real.pi * (s : ℝ)) = |t.re - 1 / 2| := by
      rw [hpis, Real.sin_arccos]
      have : 1 - t.im ^ 2 = (t.re - 1 / 2) ^ 2 := by linarith
      rw [this, Real.sqrt_sq_eq_abs]
    by_cases hle : t.re ≤ 1 / 2
    · refine ⟨0, s, Complex.ext ?_ ?_⟩
      · simp only [arcBase, hsin, abs_of_nonpos (by linarith : t.re - 1 / 2 ≤ 0)]; ring
      · exact hcos
    · refine ⟨2, s, Complex.ext ?_ ?_⟩
      · simp only [arcBase, hsin, abs_of_pos (by linarith : 0 < t.re - 1 / 2)]; ring
      · exact hcos
  · let s : I := ⟨(1 - t.im) / 2, by linarith [(abs_le.mp him).2], by linarith [(abs_le.mp him).1]⟩
    refine ⟨1, s, Complex.ext ?_ ?_⟩
    · exact hre.symm
    · change 1 - 2 * ((1 - t.im) / 2) = t.im; ring

-- Continuous cube root along arcBase
noncomputable def cubeArc : Fin 3 → I → ℂ
  | 0, s => Complex.exp ((Complex.log (-arcBase 0 s) + (Real.pi : ℂ) * Complex.I) / 3)
  | 1, s => Complex.exp (Complex.log (arcBase 1 s) / 3)
  | 2, s => Complex.exp (Complex.log (arcBase 2 s) / 3)

lemma neg_arcBase0_slitPlane (s : I) : -arcBase 0 s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hc : Real.cos (Real.pi * (s : ℝ)) = 0
  · left
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (s : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) s.2.1)
        (by nlinarith [s.2.2, Real.pi_pos])
    have hsin1 : Real.sin (Real.pi * (s : ℝ)) = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * (s : ℝ))
      rw [hc] at this; nlinarith
    simp [arcBase, hsin1]; norm_num
  · right
    simp [arcBase, hc]

lemma arcBase1_slitPlane (s : I) : arcBase 1 s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; simp [arcBase]

lemma arcBase2_slitPlane (s : I) : arcBase 2 s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (s : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) s.2.1)
      (by nlinarith [s.2.2, Real.pi_pos])
  simp [arcBase]; linarith

lemma cubeArc_continuous (k : Fin 3) : Continuous (cubeArc k) := by
  fin_cases k
  · have hlog : Continuous (fun s : I => Complex.log (-arcBase 0 s)) :=
      continuous_iff_continuousAt.mpr fun s =>
        ContinuousAt.comp (g := Complex.log) (f := fun r : I => -arcBase 0 r)
          (continuousAt_clog (neg_arcBase0_slitPlane s))
          (arcBase_continuous 0).neg.continuousAt
    exact Complex.continuous_exp.comp ((hlog.add continuous_const).div_const 3)
  · have hlog : Continuous (fun s : I => Complex.log (arcBase 1 s)) :=
      continuous_iff_continuousAt.mpr fun s =>
        ContinuousAt.comp (g := Complex.log) (f := arcBase 1)
          (continuousAt_clog (arcBase1_slitPlane s)) (arcBase_continuous 1).continuousAt
    exact Complex.continuous_exp.comp (hlog.div_const 3)
  · have hlog : Continuous (fun s : I => Complex.log (arcBase 2 s)) :=
      continuous_iff_continuousAt.mpr fun s =>
        ContinuousAt.comp (g := Complex.log) (f := arcBase 2)
          (continuousAt_clog (arcBase2_slitPlane s)) (arcBase_continuous 2).continuousAt
    exact Complex.continuous_exp.comp (hlog.div_const 3)

lemma cubeArc_cubed (k : Fin 3) (s : I) : (cubeArc k s) ^ 3 = arcBase k s := by
  match k with
  | 0 =>
    change (Complex.exp ((Complex.log (-arcBase 0 s) + (Real.pi : ℂ) * Complex.I) / 3)) ^ 3 =
      arcBase 0 s
    rw [← Complex.exp_nat_mul]
    rw [show ((3 : ℕ) : ℂ) * ((Complex.log (-arcBase 0 s) + (Real.pi : ℂ) * Complex.I) / 3) =
        Complex.log (-arcBase 0 s) + (Real.pi : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr (arcBase_props 0 s).1.1),
      Complex.exp_pi_mul_I]
    ring
  | 1 => exact exp_log_div_three_cubed (arcBase_props 1 s).1.1
  | 2 => exact exp_log_div_three_cubed (arcBase_props 2 s).1.1

lemma cubeArc_ne_zero (k : Fin 3) (s : I) : cubeArc k s ≠ 0 := by
  match k with
  | 0 => exact Complex.exp_ne_zero _
  | 1 => exact Complex.exp_ne_zero _
  | 2 => exact Complex.exp_ne_zero _

lemma cubeArc_zero (k : Fin 3) : cubeArc k 0 = cubeArc 1 0 := by
  match k with
  | 0 =>
    change Complex.exp ((Complex.log (-arcBase 0 0) + (Real.pi : ℂ) * Complex.I) / 3) =
      Complex.exp (Complex.log (arcBase 1 0) / 3)
    rw [arcBase_zero 0, arcBase_zero 1]
    congr 1; congr 1
    let z : ℂ := ⟨1 / 2, 1⟩
    have hlog_neg : Complex.log (-z) =
        ((Real.log ‖z‖ : ℝ) : ℂ) + (((Complex.arg (-z) : ℝ) : ℂ)) * Complex.I := by
      rw [Complex.log, norm_neg]
    have hlog_z : Complex.log z =
        ((Real.log ‖z‖ : ℝ) : ℂ) + (((Complex.arg z : ℝ) : ℂ)) * Complex.I :=
      Complex.log_re z ▸ Complex.log_im z ▸ (Complex.re_add_im (Complex.log z)).symm
    have harg : Complex.arg (-z) = Complex.arg z - Real.pi :=
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [z])
    rw [hlog_neg, hlog_z, harg]; push_cast; ring
  | 1 => rfl
  | 2 =>
    change Complex.exp (Complex.log (arcBase 2 0) / 3) = Complex.exp (Complex.log (arcBase 1 0) / 3)
    rw [arcBase_zero 2, arcBase_zero 1]

lemma cubeArc_one (k : Fin 3) : cubeArc k 1 = zetaPow (if k = 0 then 1 else 0) * cubeArc 1 1 := by
  match k with
  | 0 =>
    change Complex.exp ((Complex.log (-arcBase 0 1) + (Real.pi : ℂ) * Complex.I) / 3) =
      zetaPow 1 * Complex.exp (Complex.log (arcBase 1 1) / 3)
    rw [zetaPow_one, arcBase_one 0, arcBase_one 1, zeta3_eq_exp, ← Complex.exp_add]
    congr 1
    let z : ℂ := ⟨1 / 2, -1⟩
    have hlog_neg : Complex.log (-z) =
        ((Real.log ‖z‖ : ℝ) : ℂ) + (((Complex.arg (-z) : ℝ) : ℂ)) * Complex.I := by
      rw [Complex.log, norm_neg]
    have hlog_z : Complex.log z =
        ((Real.log ‖z‖ : ℝ) : ℂ) + (((Complex.arg z : ℝ) : ℂ)) * Complex.I :=
      Complex.log_re z ▸ Complex.log_im z ▸ (Complex.re_add_im (Complex.log z)).symm
    have harg : Complex.arg (-z) = Complex.arg z + Real.pi :=
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [z])
    rw [hlog_neg, hlog_z, harg]; push_cast; ring
  | 1 => simp [zetaPow_zero]
  | 2 =>
    change Complex.exp (Complex.log (arcBase 2 1) / 3) =
      zetaPow 0 * Complex.exp (Complex.log (arcBase 1 1) / 3)
    rw [zetaPow_zero, one_mul, arcBase_one 2, arcBase_one 1]

-- Base projection and lifted cube root on Tree3
noncomputable def baseProj : Tree3 → ℂ :=
  Quotient.lift (fun p : Tree3Raw => arcBase p.2.1 p.2.2) fun p q h => by
    rcases h with rfl | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rfl
    · rw [h1, h2, arcBase_zero, arcBase_zero]
    · rw [h1, h2, arcBase_one, arcBase_one]

lemma baseProj_continuous : Continuous baseProj := by
  refine continuous_quot_lift _ ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨e, k, s⟩
  have hopen : IsOpen { p : Tree3Raw | p.2.1 = k } :=
    (isOpen_discrete ({k} : Set (Fin 3))).preimage (continuous_fst.comp continuous_snd)
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds rfl)
  intro p hp
  have hcon : Continuous (fun q : Tree3Raw => arcBase k q.2.2) :=
    (arcBase_continuous k).comp (continuous_snd.comp continuous_snd)
  refine hcon.continuousAt.continuousWithinAt.congr (fun q hq => by rw [hq]) (by rw [hp])

lemma baseProj_props (x : Tree3) :
    (baseProj x ≠ 0 ∧ baseProj x ≠ 1) ∧ ‖baseProj x - 1 / 2‖ ≤ 1 ∧ baseProj x ∈ ThetaBase :=
  Quotient.inductionOn x fun p => arcBase_props p.2.1 p.2.2

noncomputable def cubeBase : Tree3 → ℂ :=
  Quotient.lift (fun p : Tree3Raw => zetaPow (epsF p.1.1.1) * cubeArc p.2.1 p.2.2) fun p q h => by
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · rw [h1, h2, h3, cubeArc_zero p.2.1, cubeArc_zero q.2.1]
    · rw [h1, h2, cubeArc_one p.2.1, cubeArc_one q.2.1, ← mul_assoc, ← mul_assoc,
        ← zetaPow_add, ← zetaPow_add]
      have hsum : ∀ (e : Weven) (k : Fin 3),
          epsF e.1.1 + (if k = 0 then 1 else 0) = epsF (e.1 * gen3 k).1 := by
        intro e k
        change epsF e.1.1 + (if k = 0 then 1 else 0) = epsF (red (e.1.1 ++ [k]))
        rw [epsF_red, epsF_append_even _ _ e.2, epsF_singleton]
      rw [hsum, hsum, h3]

lemma cubeBase_continuous : Continuous cubeBase := by
  refine continuous_quot_lift _ ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨e, k, s⟩
  have hopen : IsOpen { p : Tree3Raw | p.1 = e ∧ p.2.1 = k } :=
    ((isOpen_discrete ({e} : Set Weven)).preimage continuous_fst).inter
      ((isOpen_discrete ({k} : Set (Fin 3))).preimage (continuous_fst.comp continuous_snd))
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨rfl, rfl⟩)
  intro p ⟨he, hk⟩
  have hcon : Continuous (fun q : Tree3Raw => zetaPow (epsF e.1.1) * cubeArc k q.2.2) :=
    continuous_const.mul ((cubeArc_continuous k).comp (continuous_snd.comp continuous_snd))
  refine hcon.continuousAt.continuousWithinAt.congr
    (fun q ⟨hq1, hq2⟩ => by rw [hq1, hq2]) (by rw [he, hk])

lemma cubeBase_cubed (x : Tree3) : (cubeBase x) ^ 3 = baseProj x :=
  Quotient.inductionOn x fun p => by
    change (zetaPow (epsF p.1.1.1) * cubeArc p.2.1 p.2.2) ^ 3 = arcBase p.2.1 p.2.2
    rw [mul_pow, zetaPow_cubed, one_mul, cubeArc_cubed]

lemma cubeBase_ne_zero (x : Tree3) : cubeBase x ≠ 0 :=
  Quotient.inductionOn x fun _ => mul_ne_zero (zetaPow_ne_zero _) (cubeArc_ne_zero _ _)

-- Fiber rays in P1C
noncomputable def fiberRayVec (c : ℂ) (k : Fin 3) (s : I) : ℂ × ℂ :=
  (((s : ℝ) : ℂ) * c * (-zetaPow k), ((1 - (s : ℝ) : ℝ) : ℂ))

lemma fiberRayVec_ne_zero {c : ℂ} (hc : c ≠ 0) (k : Fin 3) (s : I) :
    fiberRayVec c k s ≠ 0 := by
  intro h
  have h1 : ((s : ℝ) : ℂ) * c * (-zetaPow k) = 0 := congrArg Prod.fst h
  have h2 : ((1 - (s : ℝ) : ℝ) : ℂ) = 0 := congrArg Prod.snd h
  have hs1 : (s : ℝ) = 1 := by linarith [Complex.ofReal_eq_zero.mp h2]
  rw [hs1, Complex.ofReal_one, one_mul] at h1
  exact mul_ne_zero hc (neg_ne_zero.mpr (zetaPow_ne_zero k)) h1

noncomputable def fiberRay (c : ℂ) (hc : c ≠ 0) (k : Fin 3) (s : I) : P1C :=
  mkP1 ⟨fiberRayVec c k s, fiberRayVec_ne_zero hc k s⟩

lemma fiberRay_zero {c : ℂ} (hc : c ≠ 0) (k : Fin 3) :
    fiberRay c hc k 0 = mkP1 ⟨(0, 1), by simp⟩ := by
  apply Quotient.sound
  exact ⟨1, one_ne_zero, by simp [fiberRayVec]⟩

lemma fiberRay_one {c : ℂ} (hc : c ≠ 0) (k : Fin 3) :
    fiberRay c hc k 1 = mkP1 ⟨(1, 0), by simp⟩ := by
  apply Quotient.sound
  exact ⟨c * (-zetaPow k), mul_ne_zero hc (neg_ne_zero.mpr (zetaPow_ne_zero k)),
    by simp [fiberRayVec]⟩

lemma fiberRay_fiberGood {c t : ℂ} (hc : c ≠ 0) (hc3 : c ^ 3 = t) (k : Fin 3) (s : I) :
    FiberGood t (fiberRay c hc k s) := by
  intro v hv
  rcases (mkP1_eq_iff v ⟨fiberRayVec c k s, fiberRayVec_ne_zero hc k s⟩).mp hv with ⟨d, hd, hdv⟩
  have h1 : v.1.1 = d * (((s : ℝ) : ℂ) * c * (-zetaPow k)) := congrArg Prod.fst hdv
  have h2 : v.1.2 = d * ((1 - (s : ℝ) : ℝ) : ℂ) := congrArg Prod.snd hdv
  rw [h1, h2]
  intro heq
  have hmain : (((s : ℝ) : ℂ) * c * (-zetaPow k)) ^ 3 = t * ((1 - (s : ℝ) : ℝ) : ℂ) ^ 3 :=
    mul_left_cancel₀ (pow_ne_zero 3 hd) (by linear_combination heq)
  have hneg3 : (-zetaPow k) ^ 3 = -1 := by
    rw [neg_pow, zetaPow_cubed]; norm_num
  rw [mul_pow, mul_pow, hc3, hneg3] at hmain
  have ht0 : t ≠ 0 := by rw [← hc3]; exact pow_ne_zero 3 hc
  have hsum : ((s : ℝ) ^ 3 + (1 - (s : ℝ)) ^ 3 : ℝ) = 0 := by
    have : t * ((((s : ℝ) ^ 3 + (1 - (s : ℝ)) ^ 3 : ℝ) : ℂ)) = 0 := by
      push_cast at hmain ⊢; linear_combination -hmain
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht0)
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]

lemma fiberRay_fiberCore {c t : ℂ} (hc : c ≠ 0) (hc3 : c ^ 3 = t) (k : Fin 3) (s : I) :
    FiberCore t (fiberRay c hc k s) := by
  by_cases hs0 : s = 0
  · left; rw [hs0, fiberRay_zero]
  by_cases hs1 : s = 1
  · right; left; rw [hs1, fiberRay_one]
  right; right
  have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs0 (Subtype.ext h.symm)
  have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne s.2.2 fun h => hs1 (Subtype.ext h))
  intro v hv
  rcases (mkP1_eq_iff v ⟨fiberRayVec c k s, fiberRayVec_ne_zero hc k s⟩).mp hv with ⟨d, _, hdv⟩
  have h1 : v.1.1 = d * (((s : ℝ) : ℂ) * c * (-zetaPow k)) := congrArg Prod.fst hdv
  have h2 : v.1.2 = d * ((1 - (s : ℝ) : ℝ) : ℂ) := congrArg Prod.snd hdv
  refine ⟨-((s : ℝ) / (1 - (s : ℝ))) ^ 3, neg_lt_zero.mpr (pow_pos (div_pos hs_pos h1s_pos) 3), ?_⟩
  rw [h1, h2, mul_pow, mul_pow, mul_pow, mul_pow, hc3]
  have hneg3 : (-zetaPow k) ^ 3 = -1 := by rw [neg_pow, zetaPow_cubed]; norm_num
  rw [hneg3]
  have h1s_ne : ((1 - (s : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1s_pos)
  push_cast at h1s_ne ⊢; field_simp [h1s_ne]

lemma fiberRay_eq_iff {c : ℂ} (hc : c ≠ 0) {k k' : Fin 3} {s s' : I} :
    fiberRay c hc k s = fiberRay c hc k' s' ↔
    (s = 0 ∧ s' = 0) ∨ (s = 1 ∧ s' = 1) ∨ (k = k' ∧ s = s') := by
  constructor
  · intro h
    rcases (mkP1_eq_iff _ _).mp h with ⟨d, hd, hdv⟩
    have h1 : ((s : ℝ) : ℂ) * c * (-zetaPow k) = d * (((s' : ℝ) : ℂ) * c * (-zetaPow k')) :=
      congrArg Prod.fst hdv
    have h2 : ((1 - (s : ℝ) : ℝ) : ℂ) = d * ((1 - (s' : ℝ) : ℝ) : ℂ) := congrArg Prod.snd hdv
    by_cases hs0 : s = 0
    · left
      have hs0' : s' = 0 := by
        rw [hs0] at h1
        simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul] at h1
        have hnz : d * (c * (-zetaPow k')) ≠ 0 :=
          mul_ne_zero hd (mul_ne_zero hc (neg_ne_zero.mpr (zetaPow_ne_zero k')))
        have : ((s' : ℝ) : ℂ) * (d * (c * (-zetaPow k'))) = 0 := by linear_combination -h1
        exact Subtype.ext (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnz))
      exact ⟨hs0, hs0'⟩
    by_cases hs1 : s = 1
    · right; left
      have hs1' : s' = 1 := by
        rw [hs1] at h2
        simp only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero] at h2
        have : (1 - (s' : ℝ) : ℝ) = 0 :=
          Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left hd)
        exact Subtype.ext (by change (s' : ℝ) = 1; linarith)
      exact ⟨hs1, hs1'⟩
    have hs0' : s' ≠ 0 := by
      intro h0; rw [h0] at h1
      simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, mul_zero] at h1
      have : (s : ℝ) = 0 := Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
          (neg_ne_zero.mpr (zetaPow_ne_zero k)))).resolve_right hc)
      exact hs0 (Subtype.ext this)
    have hs1' : s' ≠ 1 := by
      intro h1'; rw [h1'] at h2
      simp only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, mul_zero] at h2
      exact hs1 (Subtype.ext (by change (s : ℝ) = 1; linarith [Complex.ofReal_eq_zero.mp h2]))
    right; right
    have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs0 (Subtype.ext h0.symm)
    have hs'_pos : 0 < (s' : ℝ) := lt_of_le_of_ne s'.2.1 fun h0 => hs0' (Subtype.ext h0.symm)
    have h1s_pos : 0 < 1 - (s : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne s.2.2 fun h => hs1 (Subtype.ext h))
    have h1s'_pos : 0 < 1 - (s' : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne s'.2.2 fun h => hs1' (Subtype.ext h))
    have hd_eq : d = (((1 - (s : ℝ)) / (1 - (s' : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt h1s'_pos))]
      exact h2.symm
    rw [hd_eq] at h1
    have hratio : (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ) * zetaPow k =
        (((s' : ℝ) / (1 - (s' : ℝ)) : ℝ) : ℂ) * zetaPow k' := by
      have h1s_ne : ((1 - (s : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1s_pos)
      have h1s'_ne : ((1 - (s' : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1s'_pos)
      push_cast at h1 h1s_ne h1s'_ne ⊢
      field_simp [h1s_ne, h1s'_ne, hc] at h1 ⊢
      linear_combination -h1
    have hnorm := congrArg norm hratio
    simp only [norm_mul, Complex.norm_real, norm_zetaPow, mul_one,
      Real.norm_of_nonneg (div_nonneg s.2.1 (le_of_lt h1s_pos)),
      Real.norm_of_nonneg (div_nonneg s'.2.1 (le_of_lt h1s'_pos))] at hnorm
    have hss' : s = s' := by
      apply Subtype.ext
      have := (div_eq_div_iff (ne_of_gt h1s_pos) (ne_of_gt h1s'_pos)).mp hnorm
      linarith
    subst hss'
    have hr_ne : (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos hs_pos h1s_pos))
    exact ⟨zetaPow_inj (mul_left_cancel₀ hr_ne hratio), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [fiberRay_zero, fiberRay_zero]
    · rw [fiberRay_one, fiberRay_one]
    · rfl

lemma fiberRay_surj {c t : ℂ} (hc : c ≠ 0) (hc3 : c ^ 3 = t) {z : P1C} (hz : FiberCore t z) :
    ∃ k s, fiberRay c hc k s = z := by
  rcases hz with rfl | rfl | hneg
  · exact ⟨0, 0, fiberRay_zero hc 0⟩
  · exact ⟨0, 1, fiberRay_one hc 0⟩
  · obtain ⟨v, hv⟩ := Quotient.exists_rep z
    have hvn : mkP1 v = z := hv
    by_cases hv1 : v.1.1 = 0
    · have hv2 : v.1.2 ≠ 0 := fun h => v.2 (Prod.ext hv1 h)
      refine ⟨0, 0, ?_⟩
      rw [fiberRay_zero, ← hvn]
      apply Quotient.sound
      exact ⟨(v.1.2)⁻¹, inv_ne_zero hv2, Prod.ext (by simp [hv1]) (by simp [hv2])⟩
    by_cases hv2 : v.1.2 = 0
    · refine ⟨0, 1, ?_⟩
      rw [fiberRay_one, ← hvn]
      apply Quotient.sound
      exact ⟨(v.1.1)⁻¹, inv_ne_zero hv1, Prod.ext (by simp [hv1]) (by simp [hv2])⟩
    rcases hneg v hvn with ⟨r, hr, hcube⟩
    have hr_pos : 0 < -r := neg_pos.mpr hr
    let ρ : ℝ := (-r) ^ (1 / 3 : ℝ)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hr_pos _
    have hρ3 : ρ ^ 3 = -r := by
      dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]; norm_num
    let s : I := ⟨ρ / (1 + ρ), div_nonneg (le_of_lt hρ_pos) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    have h1s : 1 - (s : ℝ) = 1 / (1 + ρ) := by
      dsimp only [s]; field_simp [show 1 + ρ ≠ 0 by linarith]; ring
    let u : ℂ := (v.1.1 / v.1.2) / (-(ρ : ℂ) * c)
    have hu3 : u ^ 3 = 1 := by
      have hden : (-(ρ : ℂ) * c) ^ 3 = (r : ℂ) * t := by
        rw [mul_pow, neg_pow, ← Complex.ofReal_pow, hρ3, hc3]; push_cast; ring
      have ht0 : t ≠ 0 := by rw [← hc3]; exact pow_ne_zero 3 hc
      have hrt : (r : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_lt hr)) ht0
      dsimp only [u]
      rw [div_pow, div_pow, hden, div_eq_one_iff_eq hrt, div_eq_iff (pow_ne_zero 3 hv2)]
      linear_combination hcube
    obtain ⟨k, hk⟩ := eq_zetaPow_of_cube_eq_one hu3
    refine ⟨k, s, ?_⟩
    rw [← hvn]
    apply Quotient.sound
    have h1p : (1 + ρ : ℝ) ≠ 0 := by linarith
    refine ⟨(((1 + ρ) : ℝ) : ℂ)⁻¹ * (v.1.2)⁻¹,
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr h1p)) (inv_ne_zero hv2), ?_⟩
    apply Prod.ext
    · change ((s : ℝ) : ℂ) * c * (-zetaPow k) =
        ((((1 + ρ : ℝ) : ℂ)⁻¹ * (v.1.2)⁻¹) * v.1.1)
      have hv1_eq : v.1.1 / v.1.2 = (ρ : ℂ) * c * (-zetaPow k) := by
        have hden_ne : -(ρ : ℂ) * c ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos))) hc
        have := (div_eq_iff hden_ne).mp hk
        linear_combination this
      have hs_eq : ((s : ℝ) : ℂ) = (ρ : ℂ) * ((1 + ρ : ℝ) : ℂ)⁻¹ := by
        dsimp only [s]; push_cast; ring
      rw [hs_eq]
      have : ((((1 + ρ : ℝ) : ℂ)⁻¹ * (v.1.2)⁻¹) * v.1.1) =
          ((1 + ρ : ℝ) : ℂ)⁻¹ * (v.1.1 / v.1.2) := by
        rw [div_eq_inv_mul]; ring
      rw [this, hv1_eq]; ring
    · change ((1 - (s : ℝ) : ℝ) : ℂ) = (((1 + ρ : ℝ) : ℂ)⁻¹ * (v.1.2)⁻¹) * v.1.2
      rw [h1s, mul_assoc, inv_mul_cancel₀ hv2, mul_one]
      push_cast; rw [one_div]

-- Tree3 actions: left multiplication by Weven and cyclic shift shiftTree
def smulT3 (g : Weven) : Tree3 → Tree3 :=
  Quotient.lift (fun p : Tree3Raw => mkT3 (g * p.1) p.2.1 p.2.2) fun p q h => by
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · exact Quotient.sound (Or.inr (Or.inl ⟨h1, h2, by rw [h3]⟩))
    · apply Quotient.sound; right; right
      refine ⟨h1, h2, ?_⟩
      change (g.1 * p.1.1) * gen3 p.2.1 = (g.1 * q.1.1) * gen3 q.2.1
      rw [mul_assoc, mul_assoc, h3]

instance : MulAction Weven Tree3 where
  smul := smulT3
  one_smul x := Quotient.inductionOn x fun p => by
    change mkT3 (1 * p.1) p.2.1 p.2.2 = mkT3 p.1 p.2.1 p.2.2; rw [one_mul]
  mul_smul g₁ g₂ x := Quotient.inductionOn x fun p => by
    change mkT3 (g₁ * g₂ * p.1) p.2.1 p.2.2 = mkT3 (g₁ * (g₂ * p.1)) p.2.1 p.2.2; rw [mul_assoc]

lemma smulT3_continuous (g : Weven) : Continuous (fun x : Tree3 => g • x) := by
  refine continuous_quot_lift _ ?_
  exact continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd)

def shiftTree (c : Fin 3) : Tree3 → Tree3 :=
  Quotient.lift (fun p : Tree3Raw => mkT3 (shiftEven c p.1) (p.2.1 + c) p.2.2) fun p q h => by
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · exact Quotient.sound (Or.inr (Or.inl ⟨h1, h2, by rw [h3]⟩))
    · apply Quotient.sound; right; right
      refine ⟨h1, h2, ?_⟩
      have hgen : ∀ k : Fin 3, shiftW3 c (gen3 k) = gen3 (k + c) := fun _ => rfl
      change shiftW3 c p.1.1 * gen3 (p.2.1 + c) = shiftW3 c q.1.1 * gen3 (q.2.1 + c)
      rw [← hgen, ← hgen, ← (shiftW3 c).map_mul, ← (shiftW3 c).map_mul, h3]

lemma shiftTree_continuous (c : Fin 3) : Continuous (shiftTree c) := by
  refine continuous_quot_lift _ ?_
  have h1 : Continuous (fun p : Tree3Raw => shiftEven c p.1) :=
    continuous_of_discreteTopology.comp continuous_fst
  have h2 : Continuous (fun p : Tree3Raw => p.2.1 + c) :=
    (continuous_of_discreteTopology (f := fun k : Fin 3 => k + c)).comp
      (continuous_fst.comp continuous_snd)
  have h3 : Continuous (fun p : Tree3Raw => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact continuous_quot_mk.comp (h1.prodMk (h2.prodMk h3))

lemma shiftTree_zero (x : Tree3) : shiftTree 0 x = x :=
  Quotient.inductionOn x fun p => by
    change mkT3 (shiftEven 0 p.1) (p.2.1 + 0) p.2.2 = mkT3 p.1 p.2.1 p.2.2
    have h1 : shiftEven 0 p.1 = p.1 :=
      Subtype.ext (Subtype.ext (by simp [shiftEven, shiftW3, shiftList]))
    rw [h1, add_zero]

lemma shiftTree_add (c₁ c₂ : Fin 3) (x : Tree3) :
    shiftTree (c₁ + c₂) x = shiftTree c₁ (shiftTree c₂ x) :=
  Quotient.inductionOn x fun p => by
    change mkT3 (shiftEven (c₁ + c₂) p.1) (p.2.1 + (c₁ + c₂)) p.2.2 =
      mkT3 (shiftEven c₁ (shiftEven c₂ p.1)) (p.2.1 + c₂ + c₁) p.2.2
    have h1 : shiftEven (c₁ + c₂) p.1 = shiftEven c₁ (shiftEven c₂ p.1) := by
      apply Subtype.ext; apply Subtype.ext
      simp only [shiftEven, shiftW3, shiftList, List.map_map, Function.comp_def,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1; funext a; abel
    have h2 : p.2.1 + (c₁ + c₂) = p.2.1 + c₂ + c₁ := by abel
    rw [h1, h2]

lemma shiftTree_smul (c : Fin 3) (g : Weven) (x : Tree3) :
    shiftTree c (g • x) = (shiftEven c g) • shiftTree c x :=
  Quotient.inductionOn x fun p => by
    change mkT3 (shiftEven c (g * p.1)) (p.2.1 + c) p.2.2 =
      mkT3 (shiftEven c g * shiftEven c p.1) (p.2.1 + c) p.2.2
    rw [(shiftEven c).map_mul]

lemma baseProj_smul (g : Weven) (x : Tree3) : baseProj (g • x) = baseProj x :=
  Quotient.inductionOn x fun _ => rfl

lemma cubeBase_smul (g : Weven) (x : Tree3) :
    cubeBase (g • x) = zetaPow (epsF g.1.1) * cubeBase x :=
  Quotient.inductionOn x fun p => by
    change zetaPow (epsF (red (g.1.1 ++ p.1.1.1))) * cubeArc p.2.1 p.2.2 =
      zetaPow (epsF g.1.1) * (zetaPow (epsF p.1.1.1) * cubeArc p.2.1 p.2.2)
    rw [epsF_red, epsF_append_even _ _ g.2, zetaPow_add, mul_assoc]

-- G0-action on Tree3 × Tree3
instance : MulAction G0 (Tree3 × Tree3) where
  smul γ x := (γ.right • x.1, γ.left • shiftTree (-epsF γ.right.1.1) x.2)
  one_smul x := by
    apply Prod.ext
    · change (1 : Weven) • x.1 = x.1; exact one_smul _ _
    · change (1 : Weven) • shiftTree (-epsF ([] : List (Fin 3))) x.2 = x.2
      rw [epsF_nil, neg_zero, shiftTree_zero, one_smul]
  mul_smul γ₁ γ₂ x := by
    apply Prod.ext
    · change (γ₁.right * γ₂.right) • x.1 = γ₁.right • (γ₂.right • x.1)
      exact mul_smul _ _ _
    · change (γ₁.left * alphaHom γ₁.right γ₂.left) •
          shiftTree (-epsF (red (γ₁.right.1.1 ++ γ₂.right.1.1))) x.2 =
        γ₁.left • shiftTree (-epsF γ₁.right.1.1)
          (γ₂.left • shiftTree (-epsF γ₂.right.1.1) x.2)
      rw [epsF_red, epsF_append_even _ _ γ₁.right.2,
        neg_add, shiftTree_add, shiftTree_smul, ← mul_smul]
      rfl

-- Covering map P : Tree3 × Tree3 → U2Core
noncomputable def covFiber (xB xF : Tree3) : P1C :=
  Quotient.liftOn xF (fun p : Tree3Raw => fiberRay (cubeBase xB) (cubeBase_ne_zero xB) p.2.1 p.2.2)
    fun p q h => by
      rcases h with rfl | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rfl
      · rw [h1, h2, fiberRay_zero, fiberRay_zero]
      · rw [h1, h2, fiberRay_one, fiberRay_one]

noncomputable def covMap (x : Tree3 × Tree3) : U2Core :=
  have hp := baseProj_props x.1
  ⟨⟨⟨⟨(⟨baseProj x.1, hp.1⟩, covFiber x.1 x.2),
      Quotient.inductionOn x.2 fun p =>
        fiberRay_fiberGood (cubeBase_ne_zero x.1) (cubeBase_cubed x.1) p.2.1 p.2.2⟩,
     hp.2.1⟩, hp.2.2⟩,
   Quotient.inductionOn x.2 fun p =>
     fiberRay_fiberCore (cubeBase_ne_zero x.1) (cubeBase_cubed x.1) p.2.1 p.2.2⟩

noncomputable def covFiberAux : { c : ℂ // c ≠ 0 } × Tree3 → P1C := fun q =>
  Quotient.liftOn q.2 (fun p : Tree3Raw => fiberRay q.1.1 q.1.2 p.2.1 p.2.2)
    fun p r h => by
      rcases h with rfl | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rfl
      · rw [h1, h2, fiberRay_zero, fiberRay_zero]
      · rw [h1, h2, fiberRay_one, fiberRay_one]

lemma covFiberAux_continuous : Continuous covFiberAux := by
  have : LocallyCompactSpace { c : ℂ // c ≠ 0 } := isOpen_ne.locallyCompactSpace
  refine Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_quot_mk ?_
  change Continuous (fun q : { c : ℂ // c ≠ 0 } × Tree3Raw =>
    mkP1 ⟨fiberRayVec q.1.1 q.2.2.1 q.2.2.2, fiberRayVec_ne_zero q.1.2 q.2.2.1 q.2.2.2⟩)
  refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
  unfold fiberRayVec
  have hs : Continuous (fun q : { c : ℂ // c ≠ 0 } × Tree3Raw => (q.2.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hc : Continuous (fun q : { c : ℂ // c ≠ 0 } × Tree3Raw => q.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun q : { c : ℂ // c ≠ 0 } × Tree3Raw => -zetaPow q.2.2.1) :=
    (continuous_of_discreteTopology (f := fun k : Fin 3 => -zetaPow k)).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact (((Complex.continuous_ofReal.comp hs).mul hc).mul hz).prodMk
    (Complex.continuous_ofReal.comp (continuous_const.sub hs))

lemma covMap_continuous : Continuous covMap := by
  have hb : Continuous
      (fun x : Tree3 × Tree3 => (⟨baseProj x.1, (baseProj_props x.1).1⟩ : U1Aff)) :=
    (baseProj_continuous.comp continuous_fst).subtype_mk _
  have hf : Continuous (fun x : Tree3 × Tree3 => covFiber x.1 x.2) := by
    have hEq : (fun x : Tree3 × Tree3 => covFiber x.1 x.2) =
        fun x => covFiberAux (⟨cubeBase x.1, cubeBase_ne_zero x.1⟩, x.2) := rfl
    rw [hEq]
    exact covFiberAux_continuous.comp
      (((cubeBase_continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have haff : Continuous (fun x : Tree3 × Tree3 => (covMap x).1.1.1) := (hb.prodMk hf).subtype_mk _
  exact ((haff.subtype_mk _).subtype_mk _).subtype_mk _

lemma covMap_smul (γ : G0) (x : Tree3 × Tree3) : covMap (γ • x) = covMap x := by
  rcases x with ⟨xB, xF⟩
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply Subtype.ext
    change baseProj (γ.right • xB) = baseProj xB
    exact baseProj_smul γ.right xB
  · refine Quotient.inductionOn xF fun p => ?_
    change fiberRay (cubeBase (γ.right • xB)) (cubeBase_ne_zero _)
        (p.2.1 + (-epsF γ.right.1.1)) p.2.2 =
      fiberRay (cubeBase xB) (cubeBase_ne_zero _) p.2.1 p.2.2
    unfold fiberRay; congr 1; apply Subtype.ext; apply Prod.ext
    · change ((p.2.2 : ℝ) : ℂ) * cubeBase (γ.right • xB) *
          (-zetaPow (p.2.1 + (-epsF γ.right.1.1))) =
        ((p.2.2 : ℝ) : ℂ) * cubeBase xB * (-zetaPow p.2.1)
      rw [cubeBase_smul, zetaPow_add]
      have hcancel : zetaPow (epsF γ.right.1.1) * zetaPow (-epsF γ.right.1.1) = 1 := by
        rw [← zetaPow_add, add_neg_cancel, zetaPow_zero]
      calc ((p.2.2 : ℝ) : ℂ) * (zetaPow (epsF γ.right.1.1) * cubeBase xB) *
            (-(zetaPow p.2.1 * zetaPow (-epsF γ.right.1.1)))
          = ((p.2.2 : ℝ) : ℂ) * cubeBase xB * (-zetaPow p.2.1) *
            (zetaPow (epsF γ.right.1.1) * zetaPow (-epsF γ.right.1.1)) := by ring
        _ = ((p.2.2 : ℝ) : ℂ) * cubeBase xB * (-zetaPow p.2.1) := by rw [hcancel, mul_one]
    · rfl

lemma exists_weven_smul_of_cases {e₁ e₂ : Weven} {k₁ k₂ : Fin 3} {s₁ s₂ : I}
    (h : (s₁ = 0 ∧ s₂ = 0) ∨ (s₁ = 1 ∧ s₂ = 1) ∨ (k₁ = k₂ ∧ s₁ = s₂)) :
    ∃ g : Weven, g • mkT3 e₂ k₂ s₂ = mkT3 e₁ k₁ s₁ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨e₁ * e₂⁻¹, ?_⟩
    change mkT3 (e₁ * e₂⁻¹ * e₂) k₂ 0 = mkT3 e₁ k₁ 0
    rw [inv_mul_cancel_right]
    exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · have hpair : gen3 k₁ * gen3 k₂ ∈ Weven := by
      show Even (red ([k₁] ++ [k₂])).length
      rw [even_red_length]; simp
    let g : Weven := e₁ * ⟨gen3 k₁ * gen3 k₂, hpair⟩ * e₂⁻¹
    refine ⟨g, ?_⟩
    change mkT3 (g * e₂) k₂ 1 = mkT3 e₁ k₁ 1
    apply Quotient.sound; right; right
    refine ⟨rfl, rfl, ?_⟩
    have hg : (g * e₂).1 = e₁.1 * (gen3 k₁ * gen3 k₂) := by
      change (e₁ * ⟨gen3 k₁ * gen3 k₂, hpair⟩ * e₂⁻¹ * e₂).1 = _
      rw [inv_mul_cancel_right]; rfl
    rw [hg, mul_assoc, mul_assoc, gen3_mul_self, mul_one]
  · refine ⟨e₁ * e₂⁻¹, ?_⟩
    change mkT3 (e₁ * e₂⁻¹ * e₂) k₁ s₁ = mkT3 e₁ k₁ s₁
    rw [inv_mul_cancel_right]

lemma covMap_apply_eq_iff {x y : Tree3 × Tree3} :
    covMap x = covMap y ↔ x ∈ MulAction.orbit G0 y := by
  constructor
  · intro h
    rcases x with ⟨xB, xF⟩
    rcases y with ⟨yB, yF⟩
    have hB : baseProj xB = baseProj yB := by
      have := congrArg (fun u : U2Core => u.1.1.1.1.1.1) h
      exact this
    have hF : covFiber xB xF = covFiber yB yF := by
      have := congrArg (fun u : U2Core => u.1.1.1.1.2) h
      exact this
    obtain ⟨gB, hgB⟩ : ∃ g : Weven, g • yB = xB := by
      refine Quotient.inductionOn₂ xB yB (fun p q hpq => ?_) hB
      exact exists_weven_smul_of_cases (arcBase_eq_iff.mp hpq)
    let yF' : Tree3 := shiftTree (-epsF gB.1.1) yF
    have hF' : covFiber xB xF = covFiber xB yF' := by
      rw [hF]
      dsimp only [yF']
      refine Quotient.inductionOn yF fun q => ?_
      change fiberRay (cubeBase yB) (cubeBase_ne_zero yB) q.2.1 q.2.2 =
        fiberRay (cubeBase xB) (cubeBase_ne_zero xB) (q.2.1 + (-epsF gB.1.1)) q.2.2
      rw [← hgB]
      unfold fiberRay; congr 1; apply Subtype.ext; apply Prod.ext
      · change ((q.2.2 : ℝ) : ℂ) * cubeBase yB * (-zetaPow q.2.1) =
          ((q.2.2 : ℝ) : ℂ) * cubeBase (gB • yB) * (-zetaPow (q.2.1 + (-epsF gB.1.1)))
        rw [cubeBase_smul, zetaPow_add]
        have hcancel : zetaPow (epsF gB.1.1) * zetaPow (-epsF gB.1.1) = 1 := by
          rw [← zetaPow_add, add_neg_cancel, zetaPow_zero]
        calc ((q.2.2 : ℝ) : ℂ) * cubeBase yB * (-zetaPow q.2.1)
            = ((q.2.2 : ℝ) : ℂ) * cubeBase yB * (-zetaPow q.2.1) *
              (zetaPow (epsF gB.1.1) * zetaPow (-epsF gB.1.1)) := by rw [hcancel, mul_one]
          _ = ((q.2.2 : ℝ) : ℂ) * (zetaPow (epsF gB.1.1) * cubeBase yB) *
              (-(zetaPow q.2.1 * zetaPow (-epsF gB.1.1))) := by ring
      · rfl
    obtain ⟨gF, hgF⟩ : ∃ g : Weven, g • yF' = xF := by
      refine Quotient.inductionOn₂ xF yF' (fun p q hpq => ?_) hF'
      exact exists_weven_smul_of_cases ((fiberRay_eq_iff (cubeBase_ne_zero xB)).mp hpq)
    exact ⟨⟨gF, gB⟩, Prod.ext hgB hgF⟩
  · rintro ⟨γ, rfl⟩
    exact covMap_smul γ y

-- Open stars on Tree3 for disjointness of deck action
lemma mkT3_eq_iff (p q : Tree3Raw) :
    Quotient.mk tree3Setoid p = Quotient.mk tree3Setoid q ↔
    p = q ∨ (p.2.2 = 0 ∧ q.2.2 = 0 ∧ p.1 = q.1) ∨
    (p.2.2 = 1 ∧ q.2.2 = 1 ∧ p.1.1 * gen3 p.2.1 = q.1.1 * gen3 q.2.1) :=
  Quotient.eq (r := tree3Setoid)

lemma exists_disjoint_nhds_tree3 (x : Tree3) :
    ∃ U ∈ nhds x, ∀ g : Weven, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  refine Quotient.inductionOn x fun ⟨e, k, s⟩ => ?_
  by_cases hs0 : s = 0
  · subst hs0
    let U : Set Tree3 := { y | ∃ (k' : Fin 3) (s' : I), (s' : ℝ) < 1 / 2 ∧ y = mkT3 e k' s' }
    have hpre : (Quotient.mk tree3Setoid) ⁻¹' U =
        { p : Tree3Raw | p.1 = e ∧ (p.2.2 : ℝ) < 1 / 2 } := by
      ext p; simp only [Set.mem_preimage, U, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k', s', hs', hp⟩
        rcases (mkT3_eq_iff p (e, k', s')).mp hp with rfl | ⟨hp0, _, hpe⟩ | ⟨_, hs'1, _⟩
        · exact ⟨rfl, hs'⟩
        · exact ⟨hpe, by rw [hp0]; norm_num⟩
        · exfalso; simp only at hs'1; rw [hs'1] at hs'; norm_num at hs'
      · rintro ⟨he, hs⟩
        rcases p with ⟨e', k', s'⟩; simp only at he hs; subst he
        exact ⟨k', s', hs, rfl⟩
    have hopen : IsOpen U := by
      rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
      change IsOpen ((Quotient.mk tree3Setoid) ⁻¹' U)
      rw [hpre]
      exact ((isOpen_discrete ({e} : Set Weven)).preimage continuous_fst).inter
        (isOpen_lt (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)) continuous_const)
    refine ⟨U, hopen.mem_nhds ⟨k, 0, by norm_num, rfl⟩, fun g hne => ?_⟩
    rcases hne with ⟨_, ⟨y, ⟨k₁, s₁, hs₁, rfl⟩, rfl⟩, hgy⟩
    have hp : (g * e, k₁, s₁) ∈ (Quotient.mk tree3Setoid) ⁻¹' U := hgy
    rw [hpre] at hp
    exact mul_right_cancel (hp.1.trans (one_mul e).symm)
  by_cases hs1 : s = 1
  · subst hs1
    let v : W3 := e.1 * gen3 k
    let U : Set Tree3 :=
      { y | ∃ (e' : Weven) (k' : Fin 3) (s' : I),
        1 / 2 < (s' : ℝ) ∧ e'.1 * gen3 k' = v ∧ y = mkT3 e' k' s' }
    have hpre : (Quotient.mk tree3Setoid) ⁻¹' U =
        { p : Tree3Raw | 1 / 2 < (p.2.2 : ℝ) ∧ p.1.1 * gen3 p.2.1 = v } := by
      ext p; simp only [Set.mem_preimage, U, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e', k', s', hs', hv', hp⟩
        rcases (mkT3_eq_iff p (e', k', s')).mp hp with rfl | ⟨_, hs'0, _⟩ | ⟨hp1, _, hpe⟩
        · exact ⟨hs', hv'⟩
        · exfalso; simp only at hs'0; rw [hs'0] at hs'; norm_num at hs'
        · exact ⟨by rw [hp1]; norm_num, hpe.trans hv'⟩
      · rintro ⟨hs, hv⟩
        exact ⟨p.1, p.2.1, p.2.2, hs, hv, rfl⟩
    have hopen : IsOpen U := by
      rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
      change IsOpen ((Quotient.mk tree3Setoid) ⁻¹' U)
      rw [hpre]
      have hdisc : IsOpen { q : Weven × Fin 3 | q.1.1 * gen3 q.2 = v } := isOpen_discrete _
      exact (isOpen_lt continuous_const
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).inter
        (hdisc.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    refine ⟨U, hopen.mem_nhds ⟨e, k, 1, by norm_num, rfl, rfl⟩, fun g hne => ?_⟩
    rcases hne with ⟨_, ⟨y, ⟨e₁, k₁, s₁, hs₁, hv₁, rfl⟩, rfl⟩, hgy⟩
    have hp : (g * e₁, k₁, s₁) ∈ (Quotient.mk tree3Setoid) ⁻¹' U := hgy
    rw [hpre] at hp
    have hgv : g.1 * v = v := by
      have h1 : (g * e₁).1 * gen3 k₁ = v := hp.2
      change (g.1 * e₁.1) * gen3 k₁ = v at h1
      rwa [mul_assoc, hv₁] at h1
    exact Subtype.ext (mul_right_cancel (hgv.trans (one_mul v).symm))
  · have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs0 (Subtype.ext h.symm)
    have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs1 (Subtype.ext h)
    let U : Set Tree3 := { y | ∃ s' : I, 0 < (s' : ℝ) ∧ (s' : ℝ) < 1 ∧ y = mkT3 e k s' }
    have hpre : (Quotient.mk tree3Setoid) ⁻¹' U =
        { p : Tree3Raw | p.1 = e ∧ p.2.1 = k ∧ 0 < (p.2.2 : ℝ) ∧ (p.2.2 : ℝ) < 1 } := by
      ext p; simp only [Set.mem_preimage, U, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s', hs'0, hs'1, hp⟩
        rcases (mkT3_eq_iff p (e, k, s')).mp hp with rfl | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · exact ⟨rfl, rfl, hs'0, hs'1⟩
        · exfalso; simp only at h; rw [h] at hs'0; norm_num at hs'0
        · exfalso; simp only at h; rw [h] at hs'1; norm_num at hs'1
      · rintro ⟨he, hk, hs0', hs1'⟩
        rcases p with ⟨e', k', s'⟩; simp only at he hk hs0' hs1'; subst he; subst hk
        exact ⟨s', hs0', hs1', rfl⟩
    have hopen : IsOpen U := by
      rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
      change IsOpen ((Quotient.mk tree3Setoid) ⁻¹' U)
      rw [hpre]
      have h1c : Continuous (fun p : Tree3Raw => p.1) := continuous_fst
      have h2c : Continuous (fun p : Tree3Raw => p.2.1) := continuous_fst.comp continuous_snd
      have h3c : Continuous (fun p : Tree3Raw => (p.2.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      exact ((isOpen_discrete ({e} : Set Weven)).preimage h1c).inter
        (((isOpen_discrete ({k} : Set (Fin 3))).preimage h2c).inter
          ((isOpen_lt (continuous_const (y := (0 : ℝ))) h3c).inter
            (isOpen_lt h3c (continuous_const (y := (1 : ℝ))))))
    refine ⟨U, hopen.mem_nhds ⟨s, h0, h1, rfl⟩, fun g hne => ?_⟩
    rcases hne with ⟨_, ⟨y, ⟨s₁, _, _, rfl⟩, rfl⟩, hgy⟩
    have hp : (g * e, k, s₁) ∈ (Quotient.mk tree3Setoid) ⁻¹' U := hgy
    rw [hpre] at hp
    exact mul_right_cancel (hp.1.trans (one_mul e).symm)



lemma isQuotientMap_covMap : Topology.IsQuotientMap covMap := by
  let fund : (Fin 3 × I) × (Fin 3 × I) → Tree3 × Tree3 :=
    fun q => (mkT3 1 q.1.1 q.1.2, mkT3 1 q.2.1 q.2.2)
  have hfund_cont : Continuous fund := by
    have h1 : Continuous (fun q : (Fin 3 × I) × (Fin 3 × I) => ((1 : Weven), q.1.1, q.1.2)) :=
      (continuous_const (y := (1 : Weven))).prodMk continuous_fst
    have h2 : Continuous (fun q : (Fin 3 × I) × (Fin 3 × I) => ((1 : Weven), q.2.1, q.2.2)) :=
      (continuous_const (y := (1 : Weven))).prodMk continuous_snd
    exact (continuous_quot_mk.comp h1).prodMk (continuous_quot_mk.comp h2)
  have hcomp_surj : Function.Surjective (covMap ∘ fund) := by
    intro y
    obtain ⟨kB, sB, hkB⟩ := arcBase_surj y.1.2
    have hcube : (cubeArc kB sB) ^ 3 = y.1.1.1.1.1.1 := by rw [cubeArc_cubed, hkB]
    obtain ⟨kF, sF, hkF⟩ := fiberRay_surj (cubeArc_ne_zero kB sB) hcube y.2
    refine ⟨((kB, sB), (kF, sF)), ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; exact hkB
    · change fiberRay (zetaPow (epsF ([] : List (Fin 3))) * cubeArc kB sB)
          (mul_ne_zero (zetaPow_ne_zero _) (cubeArc_ne_zero kB sB)) kF sF = y.1.1.1.1.2
      have h1 : zetaPow (epsF ([] : List (Fin 3))) * cubeArc kB sB = cubeArc kB sB := by
        rw [epsF_nil, zetaPow_zero, one_mul]
      have : fiberRay (zetaPow (epsF ([] : List (Fin 3))) * cubeArc kB sB)
            (mul_ne_zero (zetaPow_ne_zero _) (cubeArc_ne_zero kB sB)) kF sF =
          fiberRay (cubeArc kB sB) (cubeArc_ne_zero kB sB) kF sF := by
        unfold fiberRay; congr 1; apply Subtype.ext; simp [fiberRayVec, h1]
      rw [this, hkF]
  have hcomp_quot : Topology.IsQuotientMap (covMap ∘ fund) :=
    Topology.IsQuotientMap.of_surjective_continuous hcomp_surj (covMap_continuous.comp hfund_cont)
  exact Topology.IsQuotientMap.of_comp hfund_cont covMap_continuous hcomp_quot

lemma isQuotientCoveringMap_covMap : IsQuotientCoveringMap covMap G0 where
  toIsQuotientMap := isQuotientMap_covMap
  continuous_const_smul γ :=
    ((smulT3_continuous γ.right).comp continuous_fst).prodMk
      ((smulT3_continuous γ.left).comp
        ((shiftTree_continuous (-epsF γ.right.1.1)).comp continuous_snd))
  apply_eq_iff_mem_orbit := covMap_apply_eq_iff
  disjoint x := by
    obtain ⟨UB, hUB, hB⟩ := exists_disjoint_nhds_tree3 x.1
    obtain ⟨UF, hUF, hF⟩ := exists_disjoint_nhds_tree3 x.2
    refine ⟨UB ×ˢ UF, prod_mem_nhds hUB hUF, fun γ hne => ?_⟩
    rcases hne with ⟨_, ⟨y, hy, rfl⟩, hγy⟩
    have hR : γ.right = 1 := hB γ.right ⟨γ.right • y.1, ⟨y.1, hy.1, rfl⟩, hγy.1⟩
    have hshift : shiftTree (-epsF γ.right.1.1) y.2 = y.2 := by
      rw [hR]; change shiftTree (-epsF ([] : List (Fin 3))) y.2 = y.2
      rw [epsF_nil, neg_zero, shiftTree_zero]
    have hL : γ.left = 1 := hF γ.left ⟨γ.left • y.2, ⟨y.2, hy.2, rfl⟩, by
      have := hγy.2; change γ.left • shiftTree (-epsF γ.right.1.1) y.2 ∈ UF at this
      rwa [hshift] at this⟩
    exact SemidirectProduct.ext hL hR

def mulOppositeInvEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun g := g.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' a b := by simp [mul_inv_rev]

noncomputable def basePtCov : Tree3 × Tree3 := (mkT3 1 0 0, mkT3 1 0 0)

noncomputable def fundamentalGroup_u2Core_equiv_G0 :
    FundamentalGroup U2Core (covMap basePtCov) ≃* G0 :=
  (isQuotientCoveringMap_covMap.fundamentalGroupEquiv ⟨basePtCov, rfl⟩).trans
    (mulOppositeInvEquiv G0)


-- ============================================================
-- Combining homotopy equivalences with the covering map
-- ============================================================

noncomputable def u2EquivCore : U2.carrier ≃ₕ U2Core :=
  (u2HomeoAff.toHomotopyEquiv.trans u2AffEquivDisk).trans
    (u2DiskEquivBase.trans u2BaseEquivCore)

noncomputable def x0 : U2.carrier := u2EquivCore.symm (covMap basePtCov)

noncomputable def pi1_U2_equiv_G0 : FundamentalGroup U2.carrier x0 ≃* G0 :=
  (fundamentalGroupEquivOfHomotopyEquiv u2EquivCore.symm (covMap basePtCov)).symm.trans
    fundamentalGroup_u2Core_equiv_G0

end MO508363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508363.main) := by
  intro h
  exact MO508363.not_bijective_comparisonMap_of_mulEquiv
    MO508363.pi1_U2_equiv_G0 (h 2 MO508363.U2 MO508363.U2_valid MO508363.x0 2)
