import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1
import Mathlib

private structure Heis where
  a : ZMod 667
  b : ZMod 667
  c : ZMod 667
  deriving DecidableEq

private lemma heis_ext {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x; cases y; simp_all

private instance : One Heis := ⟨⟨0, 0, 0⟩⟩
private instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
private instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] private lemma heis_one_a : (1 : Heis).a = 0 := rfl
@[simp] private lemma heis_one_b : (1 : Heis).b = 0 := rfl
@[simp] private lemma heis_one_c : (1 : Heis).c = 0 := rfl
@[simp] private lemma heis_mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma heis_mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
@[simp] private lemma heis_mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] private lemma heis_inv_a (x : Heis) : (x⁻¹).a = -x.a := rfl
@[simp] private lemma heis_inv_b (x : Heis) : (x⁻¹).b = -x.b := rfl
@[simp] private lemma heis_inv_c (x : Heis) : (x⁻¹).c = -x.c + x.a * x.b := rfl

private instance : Group Heis where
  mul_assoc x y z := by refine heis_ext ?_ ?_ ?_ <;> (simp; try ring)
  one_mul x := by refine heis_ext ?_ ?_ ?_ <;> simp
  mul_one x := by refine heis_ext ?_ ?_ ?_ <;> simp
  inv_mul_cancel x := by refine heis_ext ?_ ?_ ?_ <;> (simp; try ring)

private lemma heis_pow_formula (g : Heis) (k : ℕ) :
    g ^ k = ⟨(k : ZMod 667) * g.a, (k : ZMod 667) * g.b,
      (k : ZMod 667) * g.c + ((k * (k - 1) / 2 : ℕ) : ZMod 667) * (g.a * g.b)⟩ := by
  induction k with
  | zero =>
    refine heis_ext ?_ ?_ ?_ <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hk1 : k + 1 - 1 = k := by omega
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => rfl
      | succ m =>
        have hms : m + 1 - 1 = m := by omega
        have h1 : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
        rw [hms, h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
    refine heis_ext ?_ ?_ ?_ <;> simp only [heis_mul_a, heis_mul_b, heis_mul_c]
    · push_cast; ring
    · push_cast; ring
    · rw [hk1, htri]; push_cast; ring

private lemma heis_pow_667 (g : Heis) : g ^ 667 = 1 := by
  rw [heis_pow_formula]
  have h1 : ((667 : ℕ) : ZMod 667) = 0 := by decide
  have h2 : ((667 * (667 - 1) / 2 : ℕ) : ZMod 667) = 0 := by decide
  rw [h1, h2]
  refine heis_ext ?_ ?_ ?_ <;> simp

private def genHeis (i : Fin 2) : Heis :=
  if i = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

private def wordHeis (w : List (Fin 2)) : Heis :=
  (w.map genHeis).prod

private def decodeHeis (g : Heis) : List (Fin 2) :=
  if g = ⟨0, 0, 0⟩ then []
  else if g = ⟨1, 0, 0⟩ then [0]
  else if g = ⟨0, 1, 0⟩ then [1]
  else if g = ⟨2, 0, 0⟩ then [0, 0]
  else if g = ⟨1, 1, 1⟩ then [0, 1]
  else if g = ⟨1, 1, 0⟩ then [1, 0]
  else if g = ⟨0, 2, 0⟩ then [1, 1]
  else if g = ⟨3, 0, 0⟩ then [0, 0, 0]
  else if g = ⟨2, 1, 2⟩ then [0, 0, 1]
  else if g = ⟨2, 1, 1⟩ then [0, 1, 0]
  else if g = ⟨2, 1, 0⟩ then [1, 0, 0]
  else if g = ⟨1, 2, 2⟩ then [0, 1, 1]
  else if g = ⟨1, 2, 1⟩ then [1, 0, 1]
  else if g = ⟨1, 2, 0⟩ then [1, 1, 0]
  else [1, 1, 1]

private lemma decode_wordHeis (w : List (Fin 2)) (hw : w.length ≤ 3) :
    decodeHeis (wordHeis w) = w := by
  rcases w with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩
  · decide
  · fin_cases x1 <;> decide
  · fin_cases x1 <;> fin_cases x2 <;> decide
  · fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide
  · simp only [List.length_cons] at hw; omega

private lemma φ_list_eq (w : List (Fin 2)) :
    FreeGroup.lift genHeis (w.map FreeGroup.of).prod = wordHeis w := by
  rw [wordHeis, map_list_prod, List.map_map]
  congr 1
  ext i
  simp

set_option maxRecDepth 200000 in
private lemma burnside_sep {N : Subgroup (FreeGroup (Fin 2))} [N.Normal]
    (hsub : {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 667} ⊆
      ((FreeGroup.lift genHeis).ker : Set (FreeGroup (Fin 2))))
    (hN : N = Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), y = x ^ 667})
    {a b : List (Fin 2)} (ha : a.length ≤ 3) (hb : b.length ≤ 3)
    (heq : QuotientGroup.mk' N (a.map FreeGroup.of).prod =
      QuotientGroup.mk' N (b.map FreeGroup.of).prod) : a = b := by
  have hle : N ≤ (FreeGroup.lift genHeis).ker := by
    rw [hN]
    exact Subgroup.normalClosure_le_normal hsub
  have hmem : ((a.map FreeGroup.of).prod)⁻¹ * (b.map FreeGroup.of).prod ∈ N :=
    QuotientGroup.eq.mp heq
  have hker : FreeGroup.lift genHeis (((a.map FreeGroup.of).prod)⁻¹ * (b.map FreeGroup.of).prod) = 1 :=
    hle hmem
  rw [map_mul, map_inv, inv_mul_eq_one] at hker
  have himg : wordHeis a = wordHeis b := by
    rw [← φ_list_eq a, ← φ_list_eq b, hker]
  rw [← decode_wordHeis a ha, ← decode_wordHeis b hb, himg]

set_option maxRecDepth 200000 in
theorem OMA.solution :
    OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1.H1 := by
  intro a b ⟨ha, hb⟩ _ _ heq
  refine burnside_sep ?_ rfl ha hb heq
  rintro y ⟨x, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
  exact heis_pow_667 _
