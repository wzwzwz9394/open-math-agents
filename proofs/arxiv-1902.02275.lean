import OMAStatements.S_arxiv_1902_02275

namespace OMA.P_arxiv_1902_02275

open OMA.S_arxiv_1902_02275 Finset

section
variable {K : Type} [Field K] {N : ℕ} {q : K}

/-! ### Geometric sums -/

/-- Telescoping over the `k : Fin N` with `a ≤ k < b`. -/
lemma telF (f : ℕ → K) (g : Fin N → K) (p : Fin N → Prop) [DecidablePred p] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (hp : ∀ k : Fin N, p k ↔ a ≤ k ∧ k < b) (hg : ∀ k : Fin N, g k = f (k + 1) - f k) :
    ∑ k, (if p k then g k else 0) = f b - f a := by
  simp only [hp, hg]
  rw [Fin.sum_univ_eq_sum_range (fun k => if a ≤ k ∧ k < b then f (k + 1) - f k else 0), ← sum_filter,
    ← sum_Ico_sub f hab]
  congr 1; ext; simp only [mem_filter, mem_range, mem_Ico]; omega

lemma w_ne (hq : q ≠ 0) (i : Fin N) : w N q i ≠ 0 := zpow_ne_zero _ hq

/-- The weights as quotients of natural powers. -/
lemma w_eq (hq : q ≠ 0) (i : Fin N) : w N q i = q ^ (2 * i + 1 : ℕ) / q ^ N := by
  rw [w, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq]; congr 1; push_cast; ring

lemma sum_w (hq : q ≠ 0) : (q - q⁻¹) * ∑ i, w N q i = q ^ (N : ℤ) - (q ^ (N : ℤ))⁻¹ := by
  have h := telF (fun i => q ^ (2 * i) / q ^ N) (fun i => (q - q⁻¹) * w N q i) (fun _ => True)
    (Nat.zero_le N) le_rfl (by simp) fun i => by simp only [w_eq hq]; field_simp; ring
  simp only [if_true] at h
  rw [mul_sum, h]; simp only [zpow_natCast]; field_simp; ring

/-! ### Two kinds of matrices -/

abbrev Mat (N : ℕ) (K : Type) := Matrix (Fin N × Fin N) (Fin N × Fin N) K

/-- Exchange of the two factors, with coefficients. -/
def Fl (c : Fin N → Fin N → K) : Mat N K := Matrix.of fun o i => if o.1 = i.2 ∧ o.2 = i.1 then c o.1 o.2 else 0

/-- Cap followed by cup, with coefficients. -/
def Di (g : Fin N → Fin N → K) : Mat N K := Matrix.of fun o i => if o.1 = o.2 ∧ i.1 = i.2 then g o.1 i.1 else 0

lemma Fl_Fl (c c' : Fin N → Fin N → K) (h : ∀ a b, c a b * c' b a = 1) : Fl c * Fl c' = 1 := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, sum_eq_single (b, a)] <;> intros <;> simp only [Fl, Matrix.of_apply, Matrix.one_apply] <;>
    split_ifs <;> simp_all [Prod.ext_iff]

lemma Fl_Di (c g : Fin N → Fin N → K) : Fl c * Di g = Di fun a x => c a a * g a x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, sum_eq_single (b, a)] <;> intros <;> simp only [Fl, Di, Matrix.of_apply] <;>
    split_ifs <;> simp_all [Prod.ext_iff]

lemma Di_Fl (c g : Fin N → Fin N → K) : Di g * Fl c = Di fun a x => g a x * c x x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, sum_eq_single (y, x)] <;> intros <;> simp only [Fl, Di, Matrix.of_apply] <;>
    split_ifs <;> simp_all [Prod.ext_iff]

lemma Di_Di (g h : Fin N → Fin N → K) : Di g * Di h = Di fun a x => ∑ s, g a s * h s x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Di, Matrix.of_apply, ite_and, ite_mul, mul_ite, zero_mul, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true] <;> split_ifs <;> rfl

lemma Di_add (g h : Fin N → Fin N → K) : Di g + Di h = Di fun a x => g a x + h a x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp only [Di, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma Di_smul (r : K) (g : Fin N → Fin N → K) : r • Di g = Di fun a x => r * g a x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp [Di]

/-- Coefficients of the exchange part of a crossing. -/
def co (r : K) : Fin N → Fin N → K := fun a b => if a = b then r else 1

lemma c1R (hq : q ≠ 0) : cross₁ N q (R N q) = Fl (co q) + Di fun k i => if k < i then (q - q⁻¹) * ((w N q k)⁻¹ * w N q i) else 0 := by
  ext ⟨k, l⟩ ⟨i, j⟩
  simp only [cross₁, R, Fl, Di, co, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all [w_ne hq]; ring

lemma c2Rinv : cross₂ N (Rinv N q) = Fl (co q⁻¹) + Di fun j k => if j < k then - (q - q⁻¹) else 0 := by
  ext ⟨i', j'⟩ ⟨k, l⟩
  simp only [cross₂, Rinv, Fl, Di, co, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all

/-- The skein relation of the two crossings. -/
lemma skein_R (o₁ o₂ i₁ i₂ : Fin N) : R N q o₁ o₂ i₁ i₂ = Rinv N q o₁ o₂ i₁ i₂ + (q - q⁻¹) * if o₁ = i₁ ∧ o₂ = i₂ then 1 else 0 := by
  unfold R Rinv
  split_ifs <;> first | ring1 | omega

lemma c2_skein : cross₂ N (R N q) = cross₂ N (Rinv N q) + (q - q⁻¹) • Di fun _ _ => 1 := by
  ext ⟨i', j'⟩ ⟨k, l⟩
  simp only [cross₂, Di, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skein_R]
  congr 2
  exact if_congr and_comm rfl rfl

lemma c1_skein : cross₁ N q (Rinv N q) = cross₁ N q (R N q) - (q - q⁻¹) • Di fun k i => (w N q k)⁻¹ * w N q i := by
  ext ⟨k, l⟩ ⟨i, j⟩
  simp only [cross₁, Di, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, skein_R]
  split_ifs <;> simp_all; ring

/-! ### Full twists -/

/-- The second Reidemeister move for antiparallel strands. -/
lemma reid (hq : q ≠ 0) : cross₂ N (Rinv N q) * cross₁ N q (R N q) = 1 := by
  rw [c2Rinv, c1R hq, add_mul, mul_add, mul_add, Fl_Fl _ _ (fun a b => ?_), Fl_Di, Di_Fl, Di_Di, add_assoc, Di_add, Di_add,
    add_eq_left]
  · ext ⟨a, b⟩ ⟨x, y⟩
    simp only [Di, Matrix.of_apply, Matrix.zero_apply, co, if_true, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
    refine ite_eq_right_iff.2 fun _ => ?_
    by_cases hax : a < x
    · rw [telF (fun k => (q - q⁻¹) * q ^ (2 * x + 1 : ℕ) / q ^ (2 * k)) _ _ (a := a + 1) hax x.2.le fun k => by omega]
      all_goals intros; simp only [w_eq hq, hax, if_true]; field_simp; ring
    · simp only [hax, if_false, zero_add]; exact sum_eq_zero fun s _ => if_neg (by omega)
  · simp only [co]; split_ifs <;> simp_all

/-- Cup and cap on V ⊗ V*. -/
def E (N : ℕ) (q : K) : Mat N K := Di fun _ x => w N q x

/-- Cup and cap on V* ⊗ V. -/
def E' (N : ℕ) (q : K) : Mat N K := Di fun a _ => (w N q a)⁻¹

lemma curl1 (hq : q ≠ 0) : (Di fun _ _ => 1) * cross₁ N q (R N q) = q ^ (N : ℤ) • E N q := by
  rw [c1R hq, mul_add, Di_Fl, Di_Di, Di_add, E, Di_smul]
  congr 1; funext a x
  simp only [one_mul, co, if_true]
  rw [telF (fun k => -q ^ (2 * x + 1 : ℕ) / q ^ (2 * k)) _ _ (Nat.zero_le x) x.2.le fun k => by omega]
  all_goals intros; simp only [w_eq hq, zpow_natCast]; field_simp; ring

lemma curl2 (hq : q ≠ 0) : cross₂ N (Rinv N q) * (Di fun k i => (w N q k)⁻¹ * w N q i) = (q ^ (N : ℤ))⁻¹ • E N q := by
  rw [c2Rinv, add_mul, Fl_Di, Di_Di, Di_add, E, Di_smul]
  congr 1; funext a x
  simp only [ite_mul, zero_mul, co, if_true]
  rw [telF (fun k => w N q x * q ^ N / q ^ (2 * k)) _ _ (a := a + 1) a.2 le_rfl fun k => by omega]
  all_goals intros; simp only [w_eq hq, zpow_natCast]; field_simp; ring

lemma curl3 (hq : q ≠ 0) : cross₁ N q (R N q) * (Di fun _ _ => 1) = q ^ (N : ℤ) • E' N q := by
  rw [c1R hq, add_mul, Fl_Di, Di_Di, Di_add, E', Di_smul]
  congr 1; funext a x
  simp only [mul_one, co, if_true]
  rw [telF (fun i => q ^ (2 * i) / q ^ (2 * a + 1 : ℕ)) _ _ (a := a + 1) a.2 le_rfl fun i => by omega]
  all_goals intros; simp only [w_eq hq, zpow_natCast]; field_simp; ring

lemma curl4 (hq : q ≠ 0) : (Di fun k i => (w N q k)⁻¹ * w N q i) * cross₂ N (Rinv N q) = (q ^ (N : ℤ))⁻¹ • E' N q := by
  rw [c2Rinv, mul_add, Di_Fl, Di_Di, Di_add, E', Di_smul]
  congr 1; funext a x
  simp only [mul_ite, mul_zero, co, if_true]
  rw [telF (fun i => -q ^ (2 * i) / q ^ (2 * a + 1 : ℕ)) _ _ (Nat.zero_le x) x.2.le fun i => by omega]
  all_goals intros; simp only [w_eq hq, zpow_natCast]; field_simp; ring

lemma pos1 (hq : q ≠ 0) : cross₂ N (R N q) * cross₁ N q (R N q) = 1 + ((q - q⁻¹) * q ^ (N : ℤ)) • E N q := by
  rw [c2_skein, add_mul, reid hq, smul_mul_assoc, curl1 hq, smul_smul]

lemma neg1 (hq : q ≠ 0) : cross₂ N (Rinv N q) * cross₁ N q (Rinv N q) = 1 + (- (q - q⁻¹) * (q ^ (N : ℤ))⁻¹) • E N q := by
  rw [c1_skein, mul_sub, reid hq, mul_smul_comm, curl2 hq, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]

lemma pos2 (hq : q ≠ 0) : cross₁ N q (R N q) * cross₂ N (R N q) = 1 + ((q - q⁻¹) * q ^ (N : ℤ)) • E' N q := by
  rw [c2_skein, mul_add, mul_eq_one_comm.1 (reid hq), mul_smul_comm, curl3 hq, smul_smul]

lemma neg2 (hq : q ≠ 0) : cross₁ N q (Rinv N q) * cross₂ N (Rinv N q) = 1 + (- (q - q⁻¹) * (q ^ (N : ℤ))⁻¹) • E' N q := by
  rw [c1_skein, sub_mul, mul_eq_one_comm.1 (reid hq), smul_mul_assoc, curl4 hq, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]

lemma E_sq : E N q * E N q = (∑ i, w N q i) • E N q := by
  rw [E, Di_Di, Di_smul]; congr 1; funext a x; rw [sum_mul]

lemma sum_inv : ∑ i : Fin N, (w N q i)⁻¹ = ∑ i, w N q i :=
  Fintype.sum_bijective _ Fin.rev_bijective _ _ fun i => by rw [w, w, ← zpow_neg, Fin.val_rev]; congr 1; omega

lemma E'_sq : E' N q * E' N q = (∑ i, w N q i) • E' N q := by
  rw [E', Di_Di, Di_smul, ← sum_inv]; congr 1; funext a x; rw [← mul_sum, mul_comm]

/-- Powers of 1 + cX for a multiple X of an idempotent. -/
lemma pow_one_add {X : Mat N K} {d c e : K} (hd : d ≠ 0) (hX : X * X = d • X) (he : 1 + c * d = e) (n : ℕ) :
    (1 + c • X) ^ n = 1 + ((e ^ n - 1) / d) • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hX, smul_smul, add_assoc, ← add_smul, ← add_smul]
    congr 2
    rw [← he, pow_succ]
    field_simp
    ring

section
variable (hq : q ≠ 0) (hd : ∑ i, w N q i ≠ 0)
include hq hd

lemma e_pos : 1 + (q - q⁻¹) * q ^ (N : ℤ) * ∑ i, w N q i = (q ^ (N : ℤ)) ^ (2 : ℤ) := by
  rw [mul_right_comm, sum_w hq, sub_mul, inv_mul_cancel₀ (zpow_ne_zero _ hq), zpow_ofNat]; ring

lemma e_neg : 1 + - (q - q⁻¹) * (q ^ (N : ℤ))⁻¹ * ∑ i, w N q i = (q ^ (N : ℤ)) ^ (-2 : ℤ) := by
  rw [mul_right_comm, neg_mul, sum_w hq, neg_mul, sub_mul, mul_inv_cancel₀ (zpow_ne_zero _ hq), zpow_neg, zpow_ofNat]
  ring

/-- m full twists, from the powers of 1 + cX. -/
lemma tw {X : Mat N K} (hX : X * X = (∑ i, w N q i) • X) (m : ℤ) :
    (if 0 ≤ m then (1 + ((q - q⁻¹) * q ^ (N : ℤ)) • X) ^ m.toNat else (1 + (- (q - q⁻¹) * (q ^ (N : ℤ))⁻¹) • X) ^ (-m).toNat) =
      1 + (((q ^ (N : ℤ)) ^ (2 * m) - 1) / ∑ i, w N q i) • X := by
  split_ifs with h
  · rw [pow_one_add hd hX (e_pos hq hd)]; congr 4; rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg h]
  · rw [pow_one_add hd hX (e_neg hq hd)]; congr 4
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg (by omega)]; congr 1; ring

lemma rot_eq (b : K) : rot N q (1 + b • E' N q) = E N q + b • 1 := by
  ext ⟨i', j'⟩ ⟨i, j⟩
  simp only [rot, E, E', Di, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Prod.mk.injEq, mul_add, mul_left_comm (w N q i), mul_ite, mul_one, mul_zero, mul_inv_cancel₀ (w_ne hq i)]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all

lemma stateSum_eq (m n : ℤ) : stateSum N q m n = (∑ i, w N q i) * (1 + ((q ^ (N : ℤ)) ^ (2 * m) - 1) + ((q ^ (N : ℤ)) ^ (2 * n) - 1)
    + ((q ^ (N : ℤ)) ^ (2 * m) - 1) * ((q ^ (N : ℤ)) ^ (2 * n) - 1) / (∑ i, w N q i) ^ 2) := by
  unfold stateSum twist twist'
  rw [pos1 hq, neg1 hq, pos2 hq, neg2 hq, tw hq hd E_sq, tw hq hd E'_sq, rot_eq hq hd]
  set d := ∑ i, w N q i with hdd
  generalize (q ^ (N : ℤ)) ^ (2 * m) - 1 = X
  generalize (q ^ (N : ℤ)) ^ (2 * n) - 1 = Y
  have h1 : (1 + (X / d) • E N q) * (E N q + (Y / d) • 1) = (Y / d) • 1 + (1 + X + X / d * (Y / d)) • E N q := by
    rw [add_mul, one_mul, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, E_sq, ← hdd, smul_smul, div_mul_cancel₀ _ hd]
    module
  rw [h1]
  have h2 : ∀ i j : Fin N, w N q i * (w N q j)⁻¹ * ((Y / d) • 1 + (1 + X + X / d * (Y / d)) • E N q) (i, j) (i, j)
      = w N q i * (w N q j)⁻¹ * (Y / d) + (1 + X + X / d * (Y / d)) * if j = i then w N q i else 0 := by
    intro i j
    by_cases h : j = i
    · subst h; simp [E, Di, w_ne hq]
    · simp [E, Di, h, Ne.symm h]
  simp only [h2, sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq', mem_univ, if_true]
  rw [sum_inv, ← hdd]
  field_simp
  ring

end

lemma formula (hq : q ≠ 0) (h2 : q ^ 2 ≠ 1) (hA2 : (q ^ N) ^ 2 ≠ 1) (m n : ℤ) : homfly N q m n =
    1 - (q ^ N) ^ (-2 : ℤ) * twistFactor (q ^ N) m * twistFactor (q ^ N) n *
      ((q ^ N * q - (q ^ N * q)⁻¹) * (q ^ N * q⁻¹ - (q ^ N * q⁻¹)⁻¹)) := by
  have hs := sum_w (N := N) hq
  have hA : q ^ N ≠ 0 := pow_ne_zero _ hq
  have hz : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h2
  have hz2 : (q ^ N) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hA2
  have hdv : ∑ i, w N q i = (((q ^ N) ^ 2 - 1) * q) / (q ^ N * (q ^ 2 - 1)) := by
    rw [eq_div_iff (mul_ne_zero hA hz)]
    rw [zpow_natCast] at hs
    field_simp at hs
    linear_combination hs
  unfold homfly twistFactor
  rw [stateSum_eq hq (by rw [hdv]; exact div_ne_zero (mul_ne_zero hz2 hq) (mul_ne_zero hA hz)), hdv, zpow_natCast]
  generalize q ^ N = A at *
  have hx : A ^ (2 * m) ≠ 0 := zpow_ne_zero _ hA
  have hy : A ^ (2 * n) ≠ 0 := zpow_ne_zero _ hA
  simp only [neg_mul, zpow_neg, mul_add, zpow_add₀ hA, mul_inv, zpow_ofNat]
  generalize A ^ (2 * m) = x at *
  generalize A ^ (2 * n) = y at *
  rw [show 1 - (A ^ 2)⁻¹ = (A ^ 2 - 1) / A ^ 2 by field_simp]
  field_simp
  ring

lemma tf0 (A : K) : twistFactor A 0 = 0 := by simp [twistFactor]

lemma tf1 {A : K} (h : A ^ 2 ≠ 1) : twistFactor A 1 = 1 := by
  rw [twistFactor, mul_one, div_self]; rwa [zpow_neg, zpow_ofNat, sub_ne_zero, ne_comm, inv_ne_one]

lemma tfm {A : K} (hA : A ≠ 0) (h : A ^ 2 ≠ 1) : twistFactor A (-1) = - A ^ 2 := by
  have := sub_ne_zero.2 h
  rw [twistFactor, show (-2 * -1 : ℤ) = 2 by rfl, zpow_neg, zpow_ofNat,
    show 1 - (A ^ 2)⁻¹ = (A ^ 2 - 1) / A ^ 2 by field_simp]
  field_simp
  ring

end

end OMA.P_arxiv_1902_02275

open OMA.S_arxiv_1902_02275 OMA.P_arxiv_1902_02275 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_02275.main := by
  intro K _ N q hq h2 hA2
  have hA : q ^ N ≠ 0 := pow_ne_zero _ hq
  refine ⟨formula hq h2 hA2, fun m => ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [formula hq h2 hA2] <;>
    simp only [tf0, tf1 hA2, tfm hA hA2, zpow_neg, zpow_ofNat] <;> generalize q ^ N = A at * <;> field_simp <;> ring
