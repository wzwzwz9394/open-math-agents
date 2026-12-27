import OMAStatements.S_mo_440983
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_440983
open scoped BigOperators

namespace OMA.P_mo_440983

def low {g : ℕ} (k : Fin g) : Fin (2*g) := ⟨2*k.val, by omega⟩
def high {g : ℕ} (k : Fin g) : Fin (2*g) := ⟨2*k.val+1, by omega⟩

@[simp] lemma low_eq {g} (i j : Fin g) : low i = low j ↔ i = j := by
  simp only [low, Fin.mk.injEq, ← Fin.val_inj]
  omega

@[simp] lemma high_eq {g} (i j : Fin g) : high i = high j ↔ i = j := by
  simp only [high, Fin.mk.injEq, ← Fin.val_inj]
  omega

@[simp] lemma low_ne_high {g} (i j : Fin g) : low i ≠ high j := by
  intro h
  have := congrArg Fin.val h
  dsimp [low, high] at this
  omega

@[simp] lemma high_ne_low {g} (i j : Fin g) : high i ≠ low j :=
  (low_ne_high j i).symm

lemma coords_ext {g} {x y : Fin (2*g) → ZMod 2}
    (a : ∀ k, x (low k) = y (low k)) (b : ∀ k, x (high k) = y (high k)) : x = y := by
  funext i
  let k : Fin g := ⟨i.val / 2, by omega⟩
  have h : i = low k ∨ i = high k := by
    simp only [← Fin.val_inj, low, high, k]
    omega
  rcases h with hi | hi
  · exact (congrArg x hi).trans ((a k).trans (congrArg y hi).symm)
  · exact (congrArg x hi).trans ((b k).trans (congrArg y hi).symm)

def block {g} (k : Fin g) (p : ZMod 2 × ZMod 2) : Fin (2*g) → ZMod 2 :=
  fun i => if i = low k then p.1 else if i = high k then p.2 else 0

lemma block_q {g} (q : (Fin (2*g) → ZMod 2) → ZMod 2) (hq : IsQuadRefinement g q)
    (k : Fin g) (p : ZMod 2 × ZMod 2) :
    q (block k p) = q (stdVec2 (low k)) * p.1 + q (stdVec2 (high k)) * p.2 + p.1 * p.2 := by
  have zero_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hb : ∀ i, block k (1, 1) i = stdVec2 (low k) i + stdVec2 (high k) i := by
    intro i
    by_cases hi : i = low k
    · subst i
      simp [block, stdVec2]
    · simp [block, stdVec2, hi]
  have hs : sympForm2 g (stdVec2 (low k)) (stdVec2 (high k)) = 1 := by
    change (∑ l : Fin g, (stdVec2 (low k) (low l) * stdVec2 (high k) (high l) +
      stdVec2 (low k) (high l) * stdVec2 (high k) (low l))) = 1
    simp [stdVec2, ite_mul]
  obtain ⟨a, b⟩ := p
  rcases zero_one a with rfl | rfl <;> rcases zero_one b with rfl | rfl
  · have hz : block k (0, 0) = 0 := by
      funext i
      simp [block]
    simp [hz, hq.1]
  · have hz : block k (0, 1) = stdVec2 (high k) := by
      funext i
      by_cases hi : i = low k
      · subst i
        simp [block, stdVec2]
      · simp [block, stdVec2, hi]
    simp [hz]
  · have hz : block k (1, 0) = stdVec2 (low k) := by
      funext i
      simp [block, stdVec2]
    simp [hz]
  · rw [show block k (1, 1) = _ from funext hb, hq.2, hs]
    simp

def sign (z : ZMod 2) : ℤ := (-1 : ℤ) ^ z.val

lemma sign_add : ∀ a b, sign (a + b) = sign a * sign b := by decide
lemma sign_inj : ∀ a b, sign a = sign b → a = b := by decide
lemma block_sum : ∀ a b : ZMod 2,
    (∑ p : ZMod 2 × ZMod 2, sign (a*p.1 + b*p.2 + p.1*p.2)) = sign (a*b) * 2 := by decide

lemma sign_sum {g} (s : Finset (Fin g)) (f : Fin g → ZMod 2) :
    sign (∑ k ∈ s, f k) = ∏ k ∈ s, sign (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert k s hk ih => simp [hk, sign_add, ih]

lemma brown {g} (q : (Fin (2*g) → ZMod 2) → ZMod 2) (hq : IsQuadRefinement g q) :
    brownSum g q = sign (arfInv g q) * 2^g := by
  let pack (x : Fin (2*g) → ZMod 2) (k : Fin g) := (x (low k), x (high k))
  have unpack (p : Fin g → ZMod 2 × ZMod 2) : pack (∑ k : Fin g, block k (p k)) = p := by
    funext l
    apply Prod.ext <;> simp [pack, block, Finset.sum_apply, Finset.sum_ite_eq', eq_comm]
  have hpack : Function.Bijective pack :=
    ⟨fun x y h => coords_ext (fun k => congrArg (fun p => (p k).1) h)
      (fun k => congrArg (fun p => (p k).2) h), fun p => ⟨_, unpack p⟩⟩
  have hqsum (p : Fin g → ZMod 2 × ZMod 2) (s : Finset (Fin g)) :
      q (∑ k ∈ s, block k (p k)) = ∑ k ∈ s, q (block k (p k)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hq.1
    | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        change q (fun i => block k (p k) i + (∑ l ∈ s, block l (p l)) i) = _
        rw [hq.2, ih, add_eq_left]
        change (∑ l : Fin g, (block k (p k) (low l) * (∑ j ∈ s, block j (p j)) (high l) +
          block k (p k) (high l) * (∑ j ∈ s, block j (p j)) (low l))) = 0
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : l = k
        · subst l
          simp [block, Finset.sum_apply, Finset.sum_ite_eq', hk, eq_comm]
        · simp [block, hl]
  change (∑ x, sign (q x)) = _
  calc
    _ = ∑ p : Fin g → ZMod 2 × ZMod 2, sign (q (∑ k, block k (p k))) :=
      Fintype.sum_bijective pack hpack _ _ fun x =>
        congrArg (fun y => sign (q y)) (hpack.1 (unpack (pack x))).symm
    _ = ∏ k : Fin g, ∑ p : ZMod 2 × ZMod 2, sign (q (block k p)) := by
      simp_rw [hqsum, sign_sum]
      exact (Fintype.prod_sum (fun (k : Fin g) (p : ZMod 2 × ZMod 2) => sign (q (block k p)))).symm
    _ = _ := by
      simp_rw [block_q q hq, block_sum, Finset.prod_mul_distrib]
      unfold arfInv
      rw [sign_sum]
      simp [low, high]

def unit {n} (i : Fin n) : Fin n → ℤ := fun j => if j = i then 1 else 0

lemma bil_sub {n} (A : Fin n → Fin n → ℤ) (x y z : Fin n → ℤ) :
    bilForm A (fun i => x i - y i) z = bilForm A x z - bilForm A y z := by
  simp only [bilForm, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma bil_sym {n} (A : Fin n → Fin n → ℤ) (hA : IsSymMat A) (x y : Fin n → ℤ) :
    bilForm A x y = bilForm A y x := by
  unfold bilForm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hA j i]
    ring

lemma shift {n} (A : Fin n → Fin n → ℤ) (hA : IsSymMat A) (w v : Fin n → ℤ) (c : ℤ) :
    quadForm A (fun i => w i + c * v i) - quadForm A w =
      2*c*bilForm A w v + c*c*quadForm A v := by
  have hb (x y z : Fin n → ℤ) :
      bilForm A x (fun i => y i + c * z i) = bilForm A x y + c * bilForm A x z := by
    simp only [bilForm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let u : Fin n → ℤ := fun i => w i + c * v i
  change bilForm A u u - bilForm A w w = _
  rw [hb u w v, bil_sym A hA u w, bil_sym A hA u v, hb w w v, hb v w v, bil_sym A hA v w]
  unfold quadForm
  ring

lemma shift_two {n} (A : Fin n → Fin n → ℤ) (hA : IsSymMat A) (w v : Fin n → ℤ)
    (hw : IsCharacteristic A w) : (8 : ℤ) ∣ (quadForm A (fun i => w i + 2 * v i) - quadForm A w) := by
  rw [shift A hA]
  obtain ⟨k, hk⟩ := hw v
  exact ⟨k + quadForm A v, by omega⟩

lemma inv_pair {n} (A B : Fin n → Fin n → ℤ)
    (h : ∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0) (x : Fin n → ℤ) (j : Fin n) :
    bilForm A x (fun k => B k j) = x j := by
  unfold bilForm
  simp_rw [mul_right_comm (A _ _) (x _) (B _ j), ← Finset.sum_mul, h, ite_mul, one_mul, zero_mul]
  simp

lemma mat_inv {n} (P B : Fin n → Fin n → ℤ)
    (h : ∀ i j, (∑ k, P i k * B k j) = if i = j then 1 else 0) (x : Fin n → ℤ) :
    matVec P (matVec B x) = x := by
  funext i
  simp only [matVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, h, ite_mul, one_mul, zero_mul]
  simp

lemma diag_unit {n} (e w : Fin n → ℤ) (i : Fin n) :
    bilForm (diagForm e) w (unit i) = e i * w i := by
  simp [bilForm, diagForm, unit, ite_mul, mul_ite, Finset.sum_ite_eq', eq_comm]

lemma diag_quad {n} (e w : Fin n → ℤ) :
    quadForm (diagForm e) w = ∑ i, e i * w i * w i := by
  simp [quadForm, bilForm, diagForm, ite_mul]

end OMA.P_mo_440983

open OMA.P_mo_440983

theorem OMA.solution : type_of% @OMA.S_mo_440983.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro g q hq
    refine ⟨brown q hq, ?_⟩
    intro T Ti hTi hT h0 hadd hs
    have hr : IsQuadRefinement g (fun x => q (T x)) :=
      ⟨by simpa only [h0] using hq.1, fun u v => by dsimp; rw [hadd, hq.2, hs]⟩
    have hb : brownSum g (fun x => q (T x)) = brownSum g q := by
      exact (show Function.Bijective T from ⟨Function.LeftInverse.injective hTi,
        fun x => ⟨Ti x, hT x⟩⟩).sum_comp (fun x => sign (q x))
    rw [brown _ hr, brown _ hq] at hb
    exact sign_inj _ _ (mul_right_cancel₀ (pow_ne_zero g (by decide : (2 : ℤ) ≠ 0)) hb)
  · intro n A hA hU w₁ w₂ h₁ h₂
    obtain ⟨B, hB, _⟩ := hU
    have he (i : Fin n) : (2 : ℤ) ∣ (w₁ i - w₂ i) := by
      let z : Fin n → ℤ := fun j => B j i
      have hd := dvd_sub (h₁ z) (h₂ z)
      rw [sub_sub_sub_cancel_right, ← bil_sub, inv_pair A B hB] at hd
      exact hd
    choose v hv using he
    have hw : (fun i => w₂ i + 2 * v i) = w₁ := by
      funext i
      have := hv i
      omega
    exact ⟨fun i => ⟨v i, hv i⟩, hw ▸ shift_two A hA w₂ v h₂⟩
  · intro n e he w hw
    rw [diag_quad, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h := hw (unit i)
    rw [quadForm, diag_unit, diag_unit] at h
    simp [unit] at h
    have hodd : (2 : ℤ) ∣ w i - 1 := by rcases he i with hp | hp <;> rw [hp] at h <;> omega
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨l, hl⟩ := Int.two_dvd_mul_add_one k
    refine ⟨-e i*l, ?_⟩
    rw [show w i = 2*k+1 by omega]
    calc
      _ = -4 * e i * (k*(k+1)) := by ring
      _ = _ := by rw [hl]; ring
  · intro w hw
    have h0 := hw (unit 0)
    have h1 := hw (unit 1)
    simp [quadForm, bilForm, hypForm, unit, Fin.sum_univ_two] at h0 h1 ⊢
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h0
    refine ⟨a*b, ?_⟩
    rw [ha, hb]
    ring
  · intro n A A' P B σ hA hB hp w
    have hq (x : Fin n → ℤ) : quadForm A' (matVec P x) = quadForm A x := hp x x
    refine ⟨⟨?_, ?_⟩, hq w, by rw [hq], ?_⟩
    · intro hw z
      obtain ⟨x, rfl⟩ : ∃ x, matVec P x = z := ⟨matVec B z, mat_inv P B hB z⟩
      rw [hp, hq]
      exact hw x
    · intro hw x
      simpa only [hp, hq] using hw (matVec P x)
    · intro hw v
      refine ⟨shift_two A hA w v hw, ?_⟩
      have hc := shift A hA w v 8
      unfold fkArf
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-(bilForm A w v + 4 * quadForm A v), by omega⟩
