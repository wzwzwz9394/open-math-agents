import OMAStatements.S_mo_363419

open OMA.S_mo_363419

namespace MO363419

/-! ### Section 1: Branching sequence, shifts, and homomorphisms omega -/

def m (k : ℕ) : ℕ :=
  if k % 5 = 0 then k + 3 else 3

lemma m_ge_three (k : ℕ) : 3 ≤ m k := by
  unfold m
  split_ifs <;> omega

lemma m_ge_two (k : ℕ) : 2 ≤ m k :=
  le_trans (by decide) (m_ge_three k)

lemma m_pos (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by decide) (m_ge_three k)

instance instNeZeroM (k : ℕ) : NeZero (m k) :=
  ⟨Nat.ne_of_gt (m_pos k)⟩

lemma m_mod_five_eq_zero {k : ℕ} (h : k % 5 = 0) : m k = k + 3 := by
  simp [m, h]

lemma m_mod_five_ne_zero {k : ℕ} (h : k % 5 ≠ 0) : m k = 3 := by
  simp [m, h]

lemma m_mul_five_add_one (q : ℕ) : m (5 * q + 1) = 3 :=
  m_mod_five_ne_zero (by omega)

def mShift (k j : ℕ) : ℕ := m (j + k)

lemma mShift_zero : mShift 0 = m := rfl

lemma mShift_ge_three (k j : ℕ) : 3 ≤ mShift k j :=
  m_ge_three (j + k)

def omegaVal (k : ℕ) (b : ℤ × ℤ) : ℤ :=
  match k % 5 with
  | 0 => b.1
  | 1 => b.2
  | 2 => b.1 + b.2
  | 3 => b.1 - b.2
  | _ => b.1

def omegaValHom (k : ℕ) : (ℤ × ℤ) →+ ℤ where
  toFun := omegaVal k
  map_zero' := by
    unfold omegaVal
    split <;> simp
  map_add' x y := by
    unfold omegaVal
    split <;> simp <;> ring

def omega (k : ℕ) : (ℤ × ℤ) →+ ZMod (m (k + 1)) :=
  (Int.castAddHom (ZMod (m (k + 1)))).comp (omegaValHom k)

lemma omega_exists_eq_one (k : ℕ) : ∃ b : ℤ × ℤ, omega k b = 1 := by
  by_cases h1 : k % 5 = 1
  · refine ⟨(0, 1), ?_⟩
    simp [omega, omegaValHom, omegaVal, h1]
  · refine ⟨(1, 0), ?_⟩
    simp only [omega, AddMonoidHom.comp_apply, omegaValHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, omegaVal, Int.coe_castAddHom]
    have hlt : k % 5 < 5 := Nat.mod_lt k (by decide)
    interval_cases h : k % 5 <;> simp_all

lemma omega_four_cover (q : ℕ) (b : ℤ × ℤ) :
    omega (5 * q) b = 0 ∨ omega (5 * q + 1) b = 0 ∨
    omega (5 * q + 2) b = 0 ∨ omega (5 * q + 3) b = 0 := by
  have hm0 : m (5 * q + 1) = 3 := m_mod_five_ne_zero (by omega)
  have hm1 : m (5 * q + 1 + 1) = 3 := m_mod_five_ne_zero (by omega)
  have hm2 : m (5 * q + 2 + 1) = 3 := m_mod_five_ne_zero (by omega)
  have hm3 : m (5 * q + 3 + 1) = 3 := m_mod_five_ne_zero (by omega)
  have h0 : omega (5 * q) b = 0 ↔ (3 : ℤ) ∣ b.1 := by
    have hr : (5 * q) % 5 = 0 := by omega
    simp only [omega, AddMonoidHom.comp_apply, omegaValHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, omegaVal, hr, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd, hm0]
    norm_cast
  have h1 : omega (5 * q + 1) b = 0 ↔ (3 : ℤ) ∣ b.2 := by
    have hr : (5 * q + 1) % 5 = 1 := by omega
    simp only [omega, AddMonoidHom.comp_apply, omegaValHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, omegaVal, hr, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd, hm1]
    norm_cast
  have h2 : omega (5 * q + 2) b = 0 ↔ (3 : ℤ) ∣ (b.1 + b.2) := by
    have hr : (5 * q + 2) % 5 = 2 := by omega
    simp only [omega, AddMonoidHom.comp_apply, omegaValHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, omegaVal, hr, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd, hm2]
    norm_cast
  have h3 : omega (5 * q + 3) b = 0 ↔ (3 : ℤ) ∣ (b.1 - b.2) := by
    have hr : (5 * q + 3) % 5 = 3 := by omega
    simp only [omega, AddMonoidHom.comp_apply, omegaValHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, omegaVal, hr, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd, hm3]
    norm_cast
  rw [h0, h1, h2, h3]
  have h1m : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
  have h2m : b.2 % 3 = 0 ∨ b.2 % 3 = 1 ∨ b.2 % 3 = 2 := by omega
  rcases h1m with h1m | h1m | h1m <;> rcases h2m with h2m | h2m | h2m <;> omega

lemma omega_mod_four_eq_zero_iff (q : ℕ) (b : ℤ × ℤ) :
    omega (5 * q + 4) b = 0 ↔ ((5 * q + 8 : ℕ) : ℤ) ∣ b.1 := by
  have hr : (5 * q + 4) % 5 = 4 := by omega
  have hm : m (5 * q + 4 + 1) = 5 * q + 8 := by
    rw [m_mod_five_eq_zero (by omega)]
  simp only [omega, AddMonoidHom.comp_apply, omegaValHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, omegaVal, hr, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd, hm]

/-! ### Section 2: Vertex operations and generators aPerm, bPerm -/

def rootVertex (k : ℕ) : Vertex (mShift k) :=
  ⟨[], fun _ hi => by simp at hi⟩

def singletonVertex (k : ℕ) (i : Fin (m k)) : Vertex (mShift k) :=
  ⟨[i.1], fun j hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa [mShift] using i.2⟩

def consVertex (k : ℕ) (i : Fin (m k)) (w : Vertex (mShift (k + 1))) : Vertex (mShift k) :=
  ⟨i.1 :: w.1, fun j hj => by
    cases j with
    | zero => simpa [mShift] using i.2
    | succ j' =>
      have hw := w.2 j' (by simpa using hj)
      simpa [mShift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw⟩

def tailVertex {k : ℕ} (v : Vertex (mShift k)) (hne : v.1 ≠ []) : Vertex (mShift (k + 1)) :=
  ⟨v.1.tail, fun j hj => by
    rcases v with ⟨l, hl⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      simp only [List.tail_cons] at hj ⊢
      have hv := hl (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_succ, mShift] at hv ⊢
      have heq : j + (k + 1) = j + 1 + k := by omega
      rw [heq]
      exact hv⟩

def headFin {k : ℕ} (v : Vertex (mShift k)) (hne : v.1 ≠ []) : Fin (m k) :=
  ⟨v.1.head hne, by
    rcases v with ⟨l, hl⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      have hv := hl 0 (by simp)
      simp only [List.head_cons, List.getElem_cons_zero, mShift, zero_add] at hv ⊢
      exact hv⟩

lemma headFin_val_eq_of_eq_cons {k : ℕ} {v : Vertex (mShift k)} (hne : v.1 ≠ [])
    {a : ℕ} {rest : List ℕ} (h : v.1 = a :: rest) : (headFin v hne).1 = a := by
  rcases v with ⟨l, hl⟩
  simp only at h
  subst h
  rfl

lemma consVertex_head_tail {k : ℕ} (v : Vertex (mShift k)) (hne : v.1 ≠ []) :
    consVertex k (headFin v hne) (tailVertex v hne) = v := by
  rcases v with ⟨l, hl⟩
  cases l with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    apply Subtype.ext
    rfl

lemma consVertex_inj {k : ℕ} {i₁ i₂ : Fin (m k)} {w₁ w₂ : Vertex (mShift (k + 1))}
    (h : consVertex k i₁ w₁ = consVertex k i₂ w₂) : i₁ = i₂ ∧ w₁ = w₂ := by
  have h1 : i₁.1 :: w₁.1 = i₂.1 :: w₂.1 := congrArg Subtype.val h
  simp only [List.cons.injEq] at h1
  exact ⟨Fin.ext h1.1, Subtype.ext h1.2⟩

def appendVertex (k n : ℕ) (v : Vertex (mShift k)) (hv : v.1.length = n)
    (u : Vertex (mShift (k + n))) : Vertex (mShift k) :=
  ⟨v.1 ++ u.1, fun i hi => by
    by_cases hlt : i < v.1.length
    · rw [List.getElem_append_left hlt]
      exact v.2 i hlt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hlen : i - v.1.length < u.1.length := by
        simp only [List.length_append] at hi
        omega
      have hu := u.2 (i - v.1.length) hlen
      simp only [mShift] at hu ⊢
      have heq : i - v.1.length + (k + n) = i + k := by omega
      rw [heq] at hu
      exact hu⟩

def snocVertex (k n : ℕ) (v : Vertex (mShift k)) (hv : v.1.length = n) (i : Fin (m (k + n))) :
    Vertex (mShift k) :=
  appendVertex k n v hv (singletonVertex (k + n) i)

lemma snocVertex_length (k n : ℕ) (v : Vertex (mShift k)) (hv : v.1.length = n)
    (i : Fin (m (k + n))) : (snocVertex k n v hv i).1.length = n + 1 := by
  simp [snocVertex, appendVertex, singletonVertex, hv]

lemma appendVertex_snoc (k n : ℕ) (v : Vertex (mShift k)) (hv : v.1.length = n)
    (i : Fin (m (k + n))) (u : Vertex (mShift (k + (n + 1)))) :
    appendVertex k (n + 1) (snocVertex k n v hv i) (snocVertex_length k n v hv i) u =
      appendVertex k n v hv (consVertex (k + n) i u) := by
  apply Subtype.ext
  simp [appendVertex, snocVertex, singletonVertex, consVertex]

def shiftFin (k : ℕ) (r : ZMod (m k)) (i : Fin (m k)) : Fin (m k) :=
  ⟨(i.1 + r.val) % m k, Nat.mod_lt _ (m_pos k)⟩

lemma shiftFin_zero (k : ℕ) (i : Fin (m k)) : shiftFin k 0 i = i := by
  apply Fin.ext
  simp [shiftFin, Nat.mod_eq_of_lt i.2]

lemma shiftFin_add (k : ℕ) (r₁ r₂ : ZMod (m k)) (i : Fin (m k)) :
    shiftFin k r₁ (shiftFin k r₂ i) = shiftFin k (r₁ + r₂) i := by
  apply Fin.ext
  simp only [shiftFin, ZMod.val_add]
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

def shiftPerm (k : ℕ) (r : ZMod (m k)) : Equiv.Perm (Fin (m k)) where
  toFun := shiftFin k r
  invFun := shiftFin k (-r)
  left_inv i := by rw [shiftFin_add, neg_add_cancel, shiftFin_zero]
  right_inv i := by rw [shiftFin_add, add_neg_cancel, shiftFin_zero]

lemma shiftPerm_zero (k : ℕ) : shiftPerm k 0 = 1 := by
  ext i
  exact congrArg Fin.val (shiftFin_zero k i)

lemma shiftPerm_add (k : ℕ) (r₁ r₂ : ZMod (m k)) :
    shiftPerm k r₁ * shiftPerm k r₂ = shiftPerm k (r₁ + r₂) := by
  ext i
  exact congrArg Fin.val (shiftFin_add k r₁ r₂ i)

lemma shiftPerm_injective (k : ℕ) : Function.Injective (shiftPerm k) := by
  intro r₁ r₂ h
  have h0 := congrArg (fun p : Equiv.Perm (Fin (m k)) => (p ⟨0, m_pos k⟩).1) h
  simp only [shiftPerm, Equiv.coe_fn_mk, shiftFin, zero_add] at h0
  have h1 : r₁.val = r₂.val := by
    rwa [Nat.mod_eq_of_lt r₁.val_lt, Nat.mod_eq_of_lt r₂.val_lt] at h0
  exact ZMod.val_injective (m k) h1

lemma shiftFin_zero_zero (k : ℕ) (r : ZMod (m k)) :
    (shiftFin k r ⟨0, m_pos k⟩).1 = r.val := by
  simp [shiftFin, Nat.mod_eq_of_lt r.val_lt]

lemma zmod_val_one (k : ℕ) : (1 : ZMod (m k)).val = 1 := by
  have hm : 1 < m k := lt_of_lt_of_le (by decide) (m_ge_three k)
  have : Fact (1 < m k) := ⟨hm⟩
  exact ZMod.val_one (m k)

lemma zmod_val_neg_one (k : ℕ) : (-1 : ZMod (m k)).val = m k - 1 := by
  have hm : 1 < m k := lt_of_lt_of_le (by decide) (m_ge_three k)
  have hlt : (-1 : ZMod (m k)).val < m k := ZMod.val_lt _
  have hadd : ((-1 : ZMod (m k)).val + 1) % m k = 0 := by
    have h0 : ((-1 : ZMod (m k)) + 1).val = 0 := by rw [neg_add_cancel, ZMod.val_zero]
    rw [ZMod.val_add, zmod_val_one k] at h0
    exact h0
  have hne0 : (-1 : ZMod (m k)).val ≠ 0 := by
    intro hz
    rw [hz, zero_add, Nat.mod_eq_of_lt hm] at hadd
    omega
  have hdvd : m k ∣ (-1 : ZMod (m k)).val + 1 := Nat.dvd_of_mod_eq_zero hadd
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  omega

lemma shiftFin_one_zero (k : ℕ) :
    (shiftFin k 1 ⟨0, m_pos k⟩).1 = 1 := by
  rw [shiftFin_zero_zero, zmod_val_one k]

lemma shiftFin_neg_one_zero (k : ℕ) :
    (shiftFin k (-1) ⟨0, m_pos k⟩).1 = m k - 1 := by
  rw [shiftFin_zero_zero, zmod_val_neg_one k]

lemma shiftFin_neg_one_one (k : ℕ) :
    (shiftFin k (-1) ⟨1, lt_of_lt_of_le (by decide) (m_ge_three k)⟩).1 = 0 := by
  have hm : 1 < m k := lt_of_lt_of_le (by decide) (m_ge_three k)
  simp only [shiftFin, zmod_val_neg_one k]
  have : 1 + (m k - 1) = m k := by omega
  rw [this, Nat.mod_self]

lemma shiftFin_neg_one_two (k : ℕ) :
    (shiftFin k (-1) ⟨2, lt_of_lt_of_le (by decide) (m_ge_three k)⟩).1 = 1 := by
  have hm : 3 ≤ m k := m_ge_three k
  simp only [shiftFin, zmod_val_neg_one k]
  have : 2 + (m k - 1) = m k + 1 := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

def aList (k : ℕ) (r : ZMod (m k)) : List ℕ → List ℕ
  | [] => []
  | i :: rest => ((i + r.val) % m k) :: rest

def bList : ℕ → (ℤ × ℤ) → List ℕ → List ℕ
  | _, _, [] => []
  | k, b, 0 :: rest => 0 :: bList (k + 1) b rest
  | k, b, 1 :: rest => 1 :: aList (k + 1) (omega k b) rest
  | _, _, (i + 2) :: rest => (i + 2) :: rest

lemma aList_length (k : ℕ) (r : ZMod (m k)) (l : List ℕ) :
    (aList k r l).length = l.length := by
  cases l <;> rfl

lemma bList_length (k : ℕ) (b : ℤ × ℤ) (l : List ℕ) :
    (bList k b l).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons a rest ih =>
    match a with
    | 0 => simp [bList, ih]
    | 1 => simp [bList, aList_length]
    | _ + 2 => simp [bList]

lemma aList_valid (k : ℕ) (r : ZMod (m k)) (l : List ℕ)
    (hl : ∀ i (hi : i < l.length), l[i] < mShift k i) :
    ∀ i (hi : i < (aList k r l).length), (aList k r l)[i] < mShift k i := by
  cases l with
  | nil => intro i hi; simp [aList] at hi
  | cons a rest =>
    intro i hi
    cases i with
    | zero => simpa [aList, mShift] using Nat.mod_lt (a + r.val) (m_pos k)
    | succ i' => exact hl (i' + 1) (by simpa [aList] using hi)

lemma bList_valid (k : ℕ) (b : ℤ × ℤ) (l : List ℕ)
    (hl : ∀ i (hi : i < l.length), l[i] < mShift k i) :
    ∀ i (hi : i < (bList k b l).length), (bList k b l)[i] < mShift k i := by
  induction l generalizing k with
  | nil => intro i hi; simp [bList] at hi
  | cons a rest ih =>
    have hrest : ∀ j (hj : j < rest.length), rest[j] < mShift (k + 1) j := by
      intro j hj
      have h := hl (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_succ, mShift] at h ⊢
      have heq : j + (k + 1) = j + 1 + k := by omega
      rwa [heq]
    match a with
    | 0 =>
      intro i hi
      cases i with
      | zero => exact hl 0 (by simp)
      | succ i' =>
        have h := ih (k + 1) hrest i' (by simpa [bList] using hi)
        simp only [bList, List.getElem_cons_succ, mShift] at h ⊢
        have heq : i' + 1 + k = i' + (k + 1) := by omega
        rwa [heq]
    | 1 =>
      intro i hi
      cases i with
      | zero => exact hl 0 (by simp)
      | succ i' =>
        have h := aList_valid (k + 1) (omega k b) rest hrest i' (by simpa [bList] using hi)
        simp only [bList, List.getElem_cons_succ, mShift] at h ⊢
        have heq : i' + 1 + k = i' + (k + 1) := by omega
        rwa [heq]
    | n + 2 =>
      intro i hi
      exact hl i (by simpa [bList] using hi)

lemma aList_zero (k : ℕ) (l : List ℕ)
    (hl : ∀ i (hi : i < l.length), l[i] < mShift k i) :
    aList k 0 l = l := by
  cases l with
  | nil => rfl
  | cons a rest =>
    have ha : a < m k := by
      have h0 := hl 0 (by simp)
      simp only [List.getElem_cons_zero, mShift, zero_add] at h0
      exact h0
    simp [aList, Nat.mod_eq_of_lt ha]

lemma aList_add (k : ℕ) (r₁ r₂ : ZMod (m k)) (l : List ℕ) :
    aList k r₁ (aList k r₂ l) = aList k (r₁ + r₂) l := by
  cases l with
  | nil => rfl
  | cons a rest =>
    simp only [aList, List.cons.injEq, and_true, ZMod.val_add]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega

lemma bList_zero (k : ℕ) (l : List ℕ)
    (hl : ∀ i (hi : i < l.length), l[i] < mShift k i) :
    bList k 0 l = l := by
  induction l generalizing k with
  | nil => rfl
  | cons a rest ih =>
    have hrest : ∀ j (hj : j < rest.length), rest[j] < mShift (k + 1) j := by
      intro j hj
      have h := hl (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_succ, mShift] at h ⊢
      have heq : j + (k + 1) = j + 1 + k := by omega
      rwa [heq]
    match a with
    | 0 => simp [bList, ih (k + 1) hrest]
    | 1 => simp [bList, map_zero, aList_zero (k + 1) rest hrest]
    | _ + 2 => rfl

lemma bList_add (k : ℕ) (b₁ b₂ : ℤ × ℤ) (l : List ℕ) :
    bList k b₁ (bList k b₂ l) = bList k (b₁ + b₂) l := by
  induction l generalizing k with
  | nil => rfl
  | cons a rest ih =>
    match a with
    | 0 => simp [bList, ih (k + 1)]
    | 1 => simp [bList, aList_add, map_add]
    | _ + 2 => rfl

lemma aList_prefix (k : ℕ) (r : ZMod (m k)) {u v : List ℕ} (h : u <+: v) :
    aList k r u <+: aList k r v := by
  rcases h with ⟨t, rfl⟩
  cases u with
  | nil => exact List.nil_prefix
  | cons a rest =>
    refine ⟨t, ?_⟩
    simp [aList]

lemma bList_prefix (k : ℕ) (b : ℤ × ℤ) {u v : List ℕ} (h : u <+: v) :
    bList k b u <+: bList k b v := by
  rcases h with ⟨t, rfl⟩
  induction u generalizing k with
  | nil => exact List.nil_prefix
  | cons a rest ih =>
    match a with
    | 0 =>
      rcases ih (k + 1) with ⟨t', ht'⟩
      refine ⟨t', ?_⟩
      simp [bList, ← ht']
    | 1 =>
      have hp : aList (k + 1) (omega k b) rest <+: aList (k + 1) (omega k b) (rest ++ t) :=
        aList_prefix (k + 1) (omega k b) (List.prefix_append rest t)
      rcases hp with ⟨t', ht'⟩
      refine ⟨t', ?_⟩
      simp [bList, ← ht']
    | n + 2 =>
      refine ⟨t, ?_⟩
      simp [bList]

def aPerm (k : ℕ) (r : ZMod (m k)) : Equiv.Perm (Vertex (mShift k)) where
  toFun v := ⟨aList k r v.1, aList_valid k r v.1 v.2⟩
  invFun v := ⟨aList k (-r) v.1, aList_valid k (-r) v.1 v.2⟩
  left_inv v := Subtype.ext (by dsimp only; rw [aList_add, neg_add_cancel, aList_zero k v.1 v.2])
  right_inv v := Subtype.ext (by dsimp only; rw [aList_add, add_neg_cancel, aList_zero k v.1 v.2])

def bPerm (k : ℕ) (b : ℤ × ℤ) : Equiv.Perm (Vertex (mShift k)) where
  toFun v := ⟨bList k b v.1, bList_valid k b v.1 v.2⟩
  invFun v := ⟨bList k (-b) v.1, bList_valid k (-b) v.1 v.2⟩
  left_inv v := Subtype.ext (by dsimp only; rw [bList_add, neg_add_cancel, bList_zero k v.1 v.2])
  right_inv v := Subtype.ext (by dsimp only; rw [bList_add, add_neg_cancel, bList_zero k v.1 v.2])

@[simp] lemma aPerm_val (k : ℕ) (r : ZMod (m k)) (v : Vertex (mShift k)) :
    (aPerm k r v).1 = aList k r v.1 := rfl

@[simp] lemma bPerm_val (k : ℕ) (b : ℤ × ℤ) (v : Vertex (mShift k)) :
    (bPerm k b v).1 = bList k b v.1 := rfl

lemma aPerm_zero (k : ℕ) : aPerm k 0 = 1 := by
  ext v : 1
  exact Subtype.ext (aList_zero k v.1 v.2)

lemma aPerm_add (k : ℕ) (r₁ r₂ : ZMod (m k)) :
    aPerm k r₁ * aPerm k r₂ = aPerm k (r₁ + r₂) := by
  ext v : 1
  exact Subtype.ext (aList_add k r₁ r₂ v.1)

lemma aPerm_inv (k : ℕ) (r : ZMod (m k)) : (aPerm k r)⁻¹ = aPerm k (-r) := by
  ext v : 1
  rfl

lemma bPerm_zero (k : ℕ) : bPerm k 0 = 1 := by
  ext v : 1
  exact Subtype.ext (bList_zero k v.1 v.2)

lemma bPerm_add (k : ℕ) (b₁ b₂ : ℤ × ℤ) :
    bPerm k b₁ * bPerm k b₂ = bPerm k (b₁ + b₂) := by
  ext v : 1
  exact Subtype.ext (bList_add k b₁ b₂ v.1)

lemma bPerm_inv (k : ℕ) (b : ℤ × ℤ) : (bPerm k b)⁻¹ = bPerm k (-b) := by
  ext v : 1
  rfl

lemma aPerm_npow (k : ℕ) (r : ZMod (m k)) (n : ℕ) :
    (aPerm k r) ^ n = aPerm k (n • r) := by
  induction n with
  | zero => simp [aPerm_zero]
  | succ n ih => rw [pow_succ, ih, aPerm_add, succ_nsmul, add_comm]

lemma bPerm_zpow (k : ℕ) (b : ℤ × ℤ) (n : ℤ) :
    (bPerm k b) ^ n = bPerm k (n • b) := by
  induction n using Int.induction_on with
  | zero => simp [bPerm_zero]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, bPerm_add, add_zsmul, one_zsmul]
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih, bPerm_inv, bPerm_add, sub_zsmul, one_zsmul]

lemma aPerm_ne_one (k : ℕ) : aPerm k 1 ≠ 1 := by
  intro h
  have hv := congrArg (fun p : Equiv.Perm (Vertex (mShift k)) =>
    (p (singletonVertex k ⟨0, m_pos k⟩)).1) h
  have hm : 1 < m k := lt_of_lt_of_le (by decide) (m_ge_three k)
  change aList k 1 [0] = [0] at hv
  simp only [aList, zero_add, zmod_val_one k, Nat.mod_eq_of_lt hm, List.cons.injEq, and_true] at hv
  omega

def genSet (k : ℕ) : Set (Equiv.Perm (Vertex (mShift k))) :=
  {aPerm k 1, bPerm k (1, 0), bPerm k (0, 1)}

def G (k : ℕ) : Subgroup (Equiv.Perm (Vertex (mShift k))) :=
  Subgroup.closure (genSet k)

lemma aPerm_one_mem_G (k : ℕ) : aPerm k 1 ∈ G k :=
  Subgroup.subset_closure (by simp [genSet])

lemma bPerm_e1_mem_G (k : ℕ) : bPerm k (1, 0) ∈ G k :=
  Subgroup.subset_closure (by simp [genSet])

lemma bPerm_e2_mem_G (k : ℕ) : bPerm k (0, 1) ∈ G k :=
  Subgroup.subset_closure (by simp [genSet])

lemma aPerm_mem_G (k : ℕ) (r : ZMod (m k)) : aPerm k r ∈ G k := by
  have h : aPerm k r = (aPerm k 1) ^ r.val := by
    rw [aPerm_npow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact Subgroup.pow_mem _ (aPerm_one_mem_G k) r.val

lemma bPerm_mem_G (k : ℕ) (b : ℤ × ℤ) : bPerm k b ∈ G k := by
  have h : bPerm k b = (bPerm k (1, 0)) ^ b.1 * (bPerm k (0, 1)) ^ b.2 := by
    rw [bPerm_zpow, bPerm_zpow, bPerm_add]
    congr 1
    ext <;> simp
  rw [h]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (bPerm_e1_mem_G k) b.1)
    (Subgroup.zpow_mem _ (bPerm_e2_mem_G k) b.2)

/-! ### Section 3: Tree automorphisms and level-1 section decomposition -/

lemma perm_inv_apply {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x

lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x

lemma isTreeAut_one {f : ℕ → ℕ} : IsTreeAut (1 : Equiv.Perm (Vertex f)) := by
  intro u v
  simp

lemma isTreeAut_mul {f : ℕ → ℕ} {g₁ g₂ : Equiv.Perm (Vertex f)}
    (h₁ : IsTreeAut g₁) (h₂ : IsTreeAut g₂) : IsTreeAut (g₁ * g₂) := by
  intro u v
  refine ⟨?_, ?_⟩
  · simp [(h₁ (g₂ u) (g₂ v)).1, (h₂ u v).1]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact (h₂ u v).2.trans (h₁ (g₂ u) (g₂ v)).2

lemma isTreeAut_inv {f : ℕ → ℕ} {g : Equiv.Perm (Vertex f)} (hg : IsTreeAut g) :
    IsTreeAut g⁻¹ := by
  intro u v
  have h := hg (g⁻¹ u) (g⁻¹ v)
  rw [perm_apply_inv, perm_apply_inv] at h
  exact ⟨h.1.symm, h.2.symm⟩

lemma isTreeAut_aPerm (k : ℕ) (r : ZMod (m k)) : IsTreeAut (aPerm k r) := by
  intro u v
  refine ⟨aList_length k r u.1, ⟨aList_prefix k r, fun hp => ?_⟩⟩
  have hp' := aList_prefix k (-r) hp
  change (aPerm k (-r) (aPerm k r u)).1 <+: (aPerm k (-r) (aPerm k r v)).1 at hp'
  rwa [← aPerm_inv, perm_inv_apply, perm_inv_apply] at hp'

lemma isTreeAut_bPerm (k : ℕ) (b : ℤ × ℤ) : IsTreeAut (bPerm k b) := by
  intro u v
  refine ⟨bList_length k b u.1, ⟨bList_prefix k b, fun hp => ?_⟩⟩
  have hp' := bList_prefix k (-b) hp
  change (bPerm k (-b) (bPerm k b u)).1 <+: (bPerm k (-b) (bPerm k b v)).1 at hp'
  rwa [← bPerm_inv, perm_inv_apply, perm_inv_apply] at hp'

lemma isTreeAut_of_mem_G {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : g ∈ G k) :
    IsTreeAut g := by
  refine Subgroup.closure_induction ?_ isTreeAut_one (fun _ _ _ _ h₁ h₂ => isTreeAut_mul h₁ h₂)
    (fun _ _ h => isTreeAut_inv h) hg
  intro x hx
  simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact isTreeAut_aPerm k 1
  · exact isTreeAut_bPerm k (1, 0)
  · exact isTreeAut_bPerm k (0, 1)

lemma rootAct_ne_nil {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) : (g (singletonVertex k i)).1 ≠ [] := by
  intro h
  have hlen := (hg (singletonVertex k i) (singletonVertex k i)).1
  rw [h] at hlen
  simp [singletonVertex] at hlen

def rootAct {k : ℕ} (g : Equiv.Perm (Vertex (mShift k))) (hg : IsTreeAut g)
    (i : Fin (m k)) : Fin (m k) :=
  headFin (g (singletonVertex k i)) (rootAct_ne_nil hg i)

lemma g_singletonVertex {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) : g (singletonVertex k i) = singletonVertex k (rootAct g hg i) := by
  apply Subtype.ext
  have hlen : (g (singletonVertex k i)).1.length = 1 := by
    simpa [singletonVertex] using (hg (singletonVertex k i) (singletonVertex k i)).1
  cases hl : (g (singletonVertex k i)).1 with
  | nil => simp [hl] at hlen
  | cons a rest =>
    have hr : rest = [] := by simpa [hl] using hlen
    subst hr
    have hhd : (rootAct g hg i).1 = a := headFin_val_eq_of_eq_cons (rootAct_ne_nil hg i) hl
    simp [singletonVertex, hhd]

def rootPerm {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g) :
    Equiv.Perm (Fin (m k)) where
  toFun := rootAct g hg
  invFun := rootAct g⁻¹ (isTreeAut_inv hg)
  left_inv i := by
    have h1 := g_singletonVertex (isTreeAut_inv hg) (rootAct g hg i)
    rw [← g_singletonVertex hg i, perm_inv_apply] at h1
    have h2 : [i.1] = [(rootAct g⁻¹ (isTreeAut_inv hg) (rootAct g hg i)).1] :=
      congrArg Subtype.val h1
    exact Fin.ext (by simpa using h2.symm)
  right_inv i := by
    have h1 := g_singletonVertex hg (rootAct g⁻¹ (isTreeAut_inv hg) i)
    rw [← g_singletonVertex (isTreeAut_inv hg) i, perm_apply_inv] at h1
    have h2 : [i.1] = [(rootAct g hg (rootAct g⁻¹ (isTreeAut_inv hg) i)).1] :=
      congrArg Subtype.val h1
    exact Fin.ext (by simpa using h2.symm)

lemma cons_ne_nil {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) (w : Vertex (mShift (k + 1))) : (g (consVertex k i w)).1 ≠ [] := by
  intro h
  have hlen := (hg (consVertex k i w) (consVertex k i w)).1
  rw [h] at hlen
  simp [consVertex] at hlen

lemma head_g_cons {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) (w : Vertex (mShift (k + 1))) :
    headFin (g (consVertex k i w)) (cons_ne_nil hg i w) = rootPerm hg i := by
  have hp : (singletonVertex k i).1 <+: (consVertex k i w).1 :=
    ⟨w.1, by simp [singletonVertex, consVertex]⟩
  have hp' := (hg (singletonVertex k i) (consVertex k i w)).2.mp hp
  rw [g_singletonVertex hg i] at hp'
  rcases hp' with ⟨t, ht⟩
  apply Fin.ext
  have hcons : (g (consVertex k i w)).1 = (rootAct g hg i).1 :: t := by
    simpa [singletonVertex] using ht.symm
  exact headFin_val_eq_of_eq_cons (cons_ne_nil hg i w) hcons

def sectionFun {k : ℕ} (g : Equiv.Perm (Vertex (mShift k))) (hg : IsTreeAut g)
    (i : Fin (m k)) (w : Vertex (mShift (k + 1))) : Vertex (mShift (k + 1)) :=
  tailVertex (g (consVertex k i w)) (cons_ne_nil hg i w)

lemma g_consVertex_eq {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) (w : Vertex (mShift (k + 1))) :
    g (consVertex k i w) = consVertex k (rootPerm hg i) (sectionFun g hg i w) := by
  have h := consVertex_head_tail (g (consVertex k i w)) (cons_ne_nil hg i w)
  rw [head_g_cons hg i w] at h
  exact h.symm

def sectionAt {k : ℕ} (g : Equiv.Perm (Vertex (mShift k))) (hg : IsTreeAut g)
    (i : Fin (m k)) : Equiv.Perm (Vertex (mShift (k + 1))) where
  toFun := sectionFun g hg i
  invFun := sectionFun g⁻¹ (isTreeAut_inv hg) (rootPerm hg i)
  left_inv w := by
    have h1 := g_consVertex_eq (isTreeAut_inv hg) (rootPerm hg i) (sectionFun g hg i w)
    rw [← g_consVertex_eq hg i w, perm_inv_apply] at h1
    exact (consVertex_inj h1.symm).2
  right_inv w := by
    have h1 := g_consVertex_eq hg i (sectionFun g⁻¹ (isTreeAut_inv hg) (rootPerm hg i) w)
    have h2 := g_consVertex_eq (isTreeAut_inv hg) (rootPerm hg i) w
    have hroot : rootPerm (isTreeAut_inv hg) (rootPerm hg i) = i :=
      (rootPerm hg).left_inv i
    rw [hroot] at h2
    rw [← h2, perm_apply_inv] at h1
    exact (consVertex_inj h1.symm).2

lemma g_consVertex {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) (w : Vertex (mShift (k + 1))) :
    g (consVertex k i w) = consVertex k (rootPerm hg i) (sectionAt g hg i w) :=
  g_consVertex_eq hg i w

lemma isTreeAut_sectionAt {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) : IsTreeAut (sectionAt g hg i) := by
  intro u v
  have h := hg (consVertex k i u) (consVertex k i v)
  rw [g_consVertex hg i u, g_consVertex hg i v] at h
  simp only [consVertex, List.length_cons, Nat.succ.injEq, List.cons_prefix_cons, true_and] at h
  exact h

lemma rootPerm_one (k : ℕ) : rootPerm (isTreeAut_one (f := mShift k)) = 1 := by
  ext i
  have h := g_singletonVertex (isTreeAut_one (f := mShift k)) i
  simp only [Equiv.Perm.one_apply] at h
  have h2 := congrArg Subtype.val h
  simp only [singletonVertex, List.cons.injEq, and_true] at h2
  exact h2.symm

lemma sectionAt_one (k : ℕ) (i : Fin (m k)) :
    sectionAt (1 : Equiv.Perm (Vertex (mShift k))) isTreeAut_one i = 1 := by
  ext w : 1
  have h := g_consVertex (isTreeAut_one (f := mShift k)) i w
  rw [rootPerm_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h
  exact (consVertex_inj h.symm).2

lemma rootPerm_mul {k : ℕ} {f g : Equiv.Perm (Vertex (mShift k))}
    (hf : IsTreeAut f) (hg : IsTreeAut g) :
    rootPerm (isTreeAut_mul hf hg) = rootPerm hf * rootPerm hg := by
  ext i
  have h1 := g_singletonVertex (isTreeAut_mul hf hg) i
  have h2 : (f * g) (singletonVertex k i) =
      singletonVertex k (rootPerm hf (rootPerm hg i)) := by
    change f (g (singletonVertex k i)) = _
    rw [g_singletonVertex hg i]
    exact g_singletonVertex hf (rootPerm hg i)
  rw [h1] at h2
  have h3 := congrArg Subtype.val h2
  simp only [singletonVertex, List.cons.injEq, and_true] at h3
  exact h3

lemma sectionAt_mul {k : ℕ} {f g : Equiv.Perm (Vertex (mShift k))}
    (hf : IsTreeAut f) (hg : IsTreeAut g) (i : Fin (m k)) :
    sectionAt (f * g) (isTreeAut_mul hf hg) i =
      sectionAt f hf (rootPerm hg i) * sectionAt g hg i := by
  ext w : 1
  have h1 := g_consVertex (isTreeAut_mul hf hg) i w
  have h2 : (f * g) (consVertex k i w) =
      consVertex k (rootPerm hf (rootPerm hg i))
        (sectionAt f hf (rootPerm hg i) (sectionAt g hg i w)) := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, g_consVertex hg i w,
      g_consVertex hf (rootPerm hg i) (sectionAt g hg i w)]
  rw [h1] at h2
  exact (consVertex_inj h2).2

lemma rootPerm_inv {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g) :
    rootPerm (isTreeAut_inv hg) = (rootPerm hg)⁻¹ := rfl

lemma sectionAt_inv {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (i : Fin (m k)) :
    sectionAt g⁻¹ (isTreeAut_inv hg) i = (sectionAt g hg ((rootPerm hg)⁻¹ i))⁻¹ := by
  have h := sectionAt_mul hg (isTreeAut_inv hg) i
  have h1 : g * g⁻¹ = 1 := mul_inv_cancel g
  have h2 : sectionAt (g * g⁻¹) (isTreeAut_mul hg (isTreeAut_inv hg)) i = 1 := by
    have : ∀ (x : Equiv.Perm (Vertex (mShift k))) (hx : IsTreeAut x), x = 1 →
        sectionAt x hx i = 1 := by
      rintro _ _ rfl
      exact sectionAt_one k i
    exact this _ _ h1
  rw [h2, rootPerm_inv hg] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma rootPerm_proof_irrel {k : ℕ} {f g : Equiv.Perm (Vertex (mShift k))}
    (hf : IsTreeAut f) (hg : IsTreeAut g) (h : f = g) :
    rootPerm hf = rootPerm hg := by
  subst h; rfl

lemma sectionAt_proof_irrel {k : ℕ} {f g : Equiv.Perm (Vertex (mShift k))}
    (hf : IsTreeAut f) (hg : IsTreeAut g) (h : f = g) (i : Fin (m k)) :
    sectionAt f hf i = sectionAt g hg i := by
  subst h; rfl

lemma eq_of_rootPerm_and_sectionAt {k : ℕ} {f g : Equiv.Perm (Vertex (mShift k))}
    (hf : IsTreeAut f) (hg : IsTreeAut g)
    (hr : rootPerm hf = rootPerm hg)
    (hs : ∀ i, sectionAt f hf i = sectionAt g hg i) : f = g := by
  ext v : 1
  by_cases hne : v.1 = []
  · apply Subtype.ext
    have hfl := (hf v v).1
    have hgl := (hg v v).1
    rw [hne, List.length_nil] at hfl hgl
    rw [List.eq_nil_of_length_eq_zero hfl, List.eq_nil_of_length_eq_zero hgl]
  · rw [← consVertex_head_tail v hne, g_consVertex hf, g_consVertex hg, hr, hs]

lemma rootPerm_aPerm (k : ℕ) (r : ZMod (m k)) :
    rootPerm (isTreeAut_aPerm k r) = shiftPerm k r := by
  ext i
  have h := g_singletonVertex (isTreeAut_aPerm k r) i
  have h2 := congrArg Subtype.val h
  change aList k r [i.1] = [(rootPerm (isTreeAut_aPerm k r) i).1] at h2
  simp only [aList, List.cons.injEq, and_true] at h2
  exact h2.symm

lemma sectionAt_aPerm (k : ℕ) (r : ZMod (m k)) (i : Fin (m k)) :
    sectionAt (aPerm k r) (isTreeAut_aPerm k r) i = 1 := by
  ext w : 1
  have h := g_consVertex (isTreeAut_aPerm k r) i w
  have h2 : aPerm k r (consVertex k i w) = consVertex k (shiftPerm k r i) w :=
    Subtype.ext rfl
  rw [h2, rootPerm_aPerm] at h
  exact (consVertex_inj h.symm).2

lemma rootPerm_bPerm (k : ℕ) (b : ℤ × ℤ) :
    rootPerm (isTreeAut_bPerm k b) = 1 := by
  ext i
  have h := g_singletonVertex (isTreeAut_bPerm k b) i
  have h2 := congrArg Subtype.val h
  have hb : bList k b [i.1] = [i.1] := by
    match hi : i.1 with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  change bList k b [i.1] = [(rootPerm (isTreeAut_bPerm k b) i).1] at h2
  rw [hb] at h2
  simp only [List.cons.injEq, and_true] at h2
  exact h2.symm

lemma sectionAt_bPerm (k : ℕ) (b : ℤ × ℤ) (i : Fin (m k)) :
    sectionAt (bPerm k b) (isTreeAut_bPerm k b) i =
      if i.1 = 0 then bPerm (k + 1) b
      else if i.1 = 1 then aPerm (k + 1) (omega k b)
      else 1 := by
  ext w : 1
  have h := g_consVertex (isTreeAut_bPerm k b) i w
  rw [rootPerm_bPerm, Equiv.Perm.one_apply] at h
  have h2 : bPerm k b (consVertex k i w) =
      consVertex k i ((if i.1 = 0 then bPerm (k + 1) b
        else if i.1 = 1 then aPerm (k + 1) (omega k b) else 1) w) := by
    apply Subtype.ext
    change bList k b (i.1 :: w.1) = i.1 :: ((if i.1 = 0 then bPerm (k + 1) b
      else if i.1 = 1 then aPerm (k + 1) (omega k b) else 1) w).1
    match hi : i.1 with
    | 0 => simp [bList]
    | 1 => simp [bList]
    | n + 2 => simp [bList]
  rw [h2] at h
  exact (consVertex_inj h.symm).2

lemma sectionAt_mem_G {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : g ∈ G k)
    (i : Fin (m k)) : sectionAt g (isTreeAut_of_mem_G hg) i ∈ G (k + 1) := by
  revert i
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro x hx i
    simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [sectionAt_aPerm]
      exact Subgroup.one_mem _
    · rw [sectionAt_bPerm]
      split_ifs
      · exact bPerm_mem_G (k + 1) (1, 0)
      · exact aPerm_mem_G (k + 1) _
      · exact Subgroup.one_mem _
    · rw [sectionAt_bPerm]
      split_ifs
      · exact bPerm_mem_G (k + 1) (0, 1)
      · exact aPerm_mem_G (k + 1) _
      · exact Subgroup.one_mem _
  · intro i
    rw [sectionAt_one]
    exact Subgroup.one_mem _
  · intro x y hx hy ihx ihy i
    rw [sectionAt_mul (isTreeAut_of_mem_G hx) (isTreeAut_of_mem_G hy) i]
    exact Subgroup.mul_mem _ (ihx _) (ihy i)
  · intro x hx ihx i
    rw [sectionAt_inv (isTreeAut_of_mem_G hx) i]
    exact Subgroup.inv_mem _ (ihx _)

/-! ### Section 4: Word representation, well-definedness of Phi_x, and not just-infinite -/

inductive Gen (k : ℕ) where
  | a (r : ZMod (m k))
  | b (v : ℤ × ℤ)

def evalGen (k : ℕ) : Gen k → Equiv.Perm (Vertex (mShift k))
  | .a r => aPerm k r
  | .b v => bPerm k v

def evalWord (k : ℕ) (w : List (Gen k)) : Equiv.Perm (Vertex (mShift k)) :=
  (w.map (evalGen k)).prod

lemma evalWord_nil (k : ℕ) : evalWord k [] = 1 := rfl

lemma evalWord_cons (k : ℕ) (g : Gen k) (w : List (Gen k)) :
    evalWord k (g :: w) = evalGen k g * evalWord k w := rfl

lemma evalWord_append (k : ℕ) (w₁ w₂ : List (Gen k)) :
    evalWord k (w₁ ++ w₂) = evalWord k w₁ * evalWord k w₂ := by
  simp [evalWord]

lemma evalWord_mem_G (k : ℕ) (w : List (Gen k)) : evalWord k w ∈ G k := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons g w ih =>
    rw [evalWord_cons]
    refine Subgroup.mul_mem _ ?_ ih
    cases g with
    | a r => exact aPerm_mem_G k r
    | b v => exact bPerm_mem_G k v

def invGen {k : ℕ} : Gen k → Gen k
  | .a r => .a (-r)
  | .b v => .b (-v)

def invWord {k : ℕ} (w : List (Gen k)) : List (Gen k) :=
  (w.map invGen).reverse

lemma evalWord_invWord (k : ℕ) (w : List (Gen k)) :
    evalWord k (invWord w) = (evalWord k w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons g w ih =>
    simp only [invWord, List.map_cons, List.reverse_cons, evalWord_append, evalWord_cons,
      evalWord_nil, mul_one]
    rw [← invWord, ih]
    have hg : evalGen k (invGen g) = (evalGen k g)⁻¹ := by
      cases g with
      | a r => simp [evalGen, invGen, aPerm_inv]
      | b v => simp [evalGen, invGen, bPerm_inv]
    rw [hg, mul_inv_rev]

lemma exists_word_of_mem_G {k : ℕ} {g : Equiv.Perm (Vertex (mShift k))} (hg : g ∈ G k) :
    ∃ w : List (Gen k), evalWord k w = g := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[.a 1], by simp [evalWord, evalGen]⟩
    · exact ⟨[.b (1, 0)], by simp [evalWord, evalGen]⟩
    · exact ⟨[.b (0, 1)], by simp [evalWord, evalGen]⟩
  · exact ⟨[], rfl⟩
  · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    exact ⟨w₁ ++ w₂, evalWord_append k w₁ w₂⟩
  · rintro _ _ ⟨w, rfl⟩
    exact ⟨invWord w, evalWord_invWord k w⟩

def sumA {k : ℕ} : List (Gen k) → ZMod (m k)
  | [] => 0
  | .a r :: w => r + sumA w
  | .b _ :: w => sumA w

def sumB {k : ℕ} : List (Gen k) → ℤ × ℤ
  | [] => 0
  | .a _ :: w => sumB w
  | .b v :: w => v + sumB w

lemma sumA_append {k : ℕ} (w₁ w₂ : List (Gen k)) : sumA (w₁ ++ w₂) = sumA w₁ + sumA w₂ := by
  induction w₁ with
  | nil => simp [sumA]
  | cons g w ih =>
    cases g <;> simp [sumA, ih, add_assoc]

lemma sumB_append {k : ℕ} (w₁ w₂ : List (Gen k)) : sumB (w₁ ++ w₂) = sumB w₁ + sumB w₂ := by
  induction w₁ with
  | nil => simp [sumB]
  | cons g w ih =>
    cases g <;> simp [sumB, ih, add_assoc]

lemma sumB_invWord {k : ℕ} (w : List (Gen k)) : sumB (invWord w) = -sumB w := by
  induction w with
  | nil => simp [invWord, sumB]
  | cons g w ih =>
    simp only [invWord, List.map_cons, List.reverse_cons, sumB_append]
    rw [← invWord, ih]
    cases g <;> simp [invGen, sumB, add_comm]

lemma rootPerm_evalWord (k : ℕ) (w : List (Gen k)) :
    rootPerm (isTreeAut_of_mem_G (evalWord_mem_G k w)) = shiftPerm k (sumA w) := by
  induction w with
  | nil =>
    rw [rootPerm_proof_irrel (isTreeAut_of_mem_G (evalWord_mem_G k [])) isTreeAut_one rfl,
      rootPerm_one, sumA, shiftPerm_zero]
  | cons g w ih =>
    have hg : IsTreeAut (evalGen k g) := by
      cases g with
      | a r => exact isTreeAut_aPerm k r
      | b v => exact isTreeAut_bPerm k v
    rw [rootPerm_proof_irrel (isTreeAut_of_mem_G (evalWord_mem_G k (g :: w)))
      (isTreeAut_mul hg (isTreeAut_of_mem_G (evalWord_mem_G k w))) rfl,
      rootPerm_mul hg (isTreeAut_of_mem_G (evalWord_mem_G k w)), ih]
    cases g with
    | a r =>
      rw [rootPerm_proof_irrel hg (isTreeAut_aPerm k r) rfl, rootPerm_aPerm, shiftPerm_add, sumA]
    | b v =>
      rw [rootPerm_proof_irrel hg (isTreeAut_bPerm k v) rfl, rootPerm_bPerm, one_mul, sumA]

lemma sumA_eq_zero_of_eval_eq_one {k : ℕ} {w : List (Gen k)} (h : evalWord k w = 1) :
    sumA w = 0 := by
  apply shiftPerm_injective k
  rw [← rootPerm_evalWord k w, shiftPerm_zero]
  rw [rootPerm_proof_irrel _ isTreeAut_one h, rootPerm_one]

def genSection (k : ℕ) : Gen k → Fin (m k) → List (Gen (k + 1))
  | .a _, _ => []
  | .b v, j =>
    if j.1 = 0 then [.b v]
    else if j.1 = 1 then [.a (omega k v)]
    else []

def wordSections (k : ℕ) : List (Gen k) → Fin (m k) → List (Gen (k + 1))
  | [] => fun _ => []
  | g :: w => fun i => genSection k g (shiftPerm k (sumA w) i) ++ wordSections k w i

lemma evalWord_wordSections (k : ℕ) (w : List (Gen k)) (i : Fin (m k)) :
    evalWord (k + 1) (wordSections k w i) =
      sectionAt (evalWord k w) (isTreeAut_of_mem_G (evalWord_mem_G k w)) i := by
  induction w with
  | nil =>
    rw [sectionAt_proof_irrel (isTreeAut_of_mem_G (evalWord_mem_G k [])) isTreeAut_one rfl,
      sectionAt_one]
    rfl
  | cons g w ih =>
    have hg : IsTreeAut (evalGen k g) := by
      cases g with
      | a r => exact isTreeAut_aPerm k r
      | b v => exact isTreeAut_bPerm k v
    simp only [wordSections, evalWord_append, ih]
    rw [sectionAt_proof_irrel (isTreeAut_of_mem_G (evalWord_mem_G k (g :: w)))
      (isTreeAut_mul hg (isTreeAut_of_mem_G (evalWord_mem_G k w))) rfl,
      sectionAt_mul hg (isTreeAut_of_mem_G (evalWord_mem_G k w)), rootPerm_evalWord]
    congr 1
    cases g with
    | a r =>
      rw [sectionAt_proof_irrel hg (isTreeAut_aPerm k r) rfl, sectionAt_aPerm]
      rfl
    | b v =>
      rw [sectionAt_proof_irrel hg (isTreeAut_bPerm k v) rfl, sectionAt_bPerm]
      simp only [genSection]
      split_ifs <;> simp [evalWord, evalGen]

lemma sum_sumB_wordSections (k : ℕ) (w : List (Gen k)) :
    ∑ i : Fin (m k), sumB (wordSections k w i) = sumB w := by
  induction w with
  | nil => simp [wordSections, sumB]
  | cons g w ih =>
    simp only [wordSections, sumB_append, Finset.sum_add_distrib, ih]
    have hbij : ∑ i : Fin (m k), sumB (genSection k g (shiftPerm k (sumA w) i)) =
        ∑ j : Fin (m k), sumB (genSection k g j) :=
      Equiv.sum_comp (shiftPerm k (sumA w)) (fun j => sumB (genSection k g j))
    rw [hbij]
    cases g with
    | a r => simp [genSection, sumB]
    | b v =>
      simp only [sumB]
      congr 1
      rw [Finset.sum_eq_single ⟨0, m_pos k⟩]
      · simp [genSection, sumB]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp only [genSection, hj0, if_false]
        split_ifs <;> simp [sumB]
      · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_sumA_wordSections (k : ℕ) (w : List (Gen k)) :
    ∑ i : Fin (m k), sumA (wordSections k w i) = omega k (sumB w) := by
  induction w with
  | nil => simp [wordSections, sumA, sumB]
  | cons g w ih =>
    simp only [wordSections, sumA_append, Finset.sum_add_distrib, ih]
    have hbij : ∑ i : Fin (m k), sumA (genSection k g (shiftPerm k (sumA w) i)) =
        ∑ j : Fin (m k), sumA (genSection k g j) :=
      Equiv.sum_comp (shiftPerm k (sumA w)) (fun j => sumA (genSection k g j))
    rw [hbij]
    cases g with
    | a r => simp [genSection, sumA, sumB]
    | b v =>
      simp only [sumB, map_add]
      congr 1
      have h1lt : 1 < m k := lt_of_lt_of_le (by decide) (m_ge_three k)
      rw [Finset.sum_eq_single ⟨1, h1lt⟩]
      · simp [genSection, sumA]
      · intro j _ hj
        have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
        simp only [genSection, hj1, if_false]
        split_ifs <;> simp [sumA]
      · intro h; exact (h (Finset.mem_univ _)).elim

lemma omega_sumB_eq_zero_of_eval_eq_one :
    ∀ d k (w : List (Gen k)), evalWord k w = 1 → omega (k + d) (sumB w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro k w hw
    change omega k (sumB w) = 0
    rw [← sum_sumA_wordSections k w]
    refine Finset.sum_eq_zero fun i _ => ?_
    apply sumA_eq_zero_of_eval_eq_one
    rw [evalWord_wordSections k w i, sectionAt_proof_irrel _ isTreeAut_one hw, sectionAt_one]
  | succ d ih =>
    intro k w hw
    have heq : k + (d + 1) = (k + 1) + d := by omega
    have hgoal : omega ((k + 1) + d) (sumB w) = 0 := by
      rw [← sum_sumB_wordSections k w, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      apply ih (k + 1) (wordSections k w i)
      rw [evalWord_wordSections k w i, sectionAt_proof_irrel _ isTreeAut_one hw, sectionAt_one]
    have hcast : ∀ a b : ℕ, a = b → omega a (sumB w) = 0 → omega b (sumB w) = 0 := by
      rintro _ _ rfl h; exact h
    exact hcast _ _ heq.symm hgoal

lemma sumB_fst_eq_zero_of_eval_eq_one {k : ℕ} {w : List (Gen k)} (hw : evalWord k w = 1) :
    (sumB w).1 = 0 := by
  set q : ℕ := k + (sumB w).1.natAbs
  have hge : k ≤ 5 * q + 4 := by omega
  have hom : omega (5 * q + 4) (sumB w) = 0 := by
    have h1 := omega_sumB_eq_zero_of_eval_eq_one (5 * q + 4 - k) k w hw
    rwa [Nat.add_sub_cancel' hge] at h1
  have hdvd : ((5 * q + 8 : ℕ) : ℤ) ∣ (sumB w).1 :=
    (omega_mod_four_eq_zero_iff q (sumB w)).mp hom
  have hdvd_nat : (5 * q + 8) ∣ (sumB w).1.natAbs := Int.natCast_dvd.mp hdvd
  have hlt : (sumB w).1.natAbs < 5 * q + 8 := by omega
  have hzero : (sumB w).1.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
  exact Int.natAbs_eq_zero.mp hzero

noncomputable def phiX (k : ℕ) (g : G k) : ℤ :=
  (sumB (Classical.choose (exists_word_of_mem_G g.2))).1

lemma phiX_eq_sumB_fst {k : ℕ} (g : G k) (w : List (Gen k)) (hw : evalWord k w = g.1) :
    phiX k g = (sumB w).1 := by
  unfold phiX
  set w₀ := Classical.choose (exists_word_of_mem_G g.2)
  have hw₀ : evalWord k w₀ = g.1 := Classical.choose_spec (exists_word_of_mem_G g.2)
  have h1 : evalWord k (w₀ ++ invWord w) = 1 := by
    rw [evalWord_append, hw₀, evalWord_invWord, hw, mul_inv_cancel]
  have h2 := sumB_fst_eq_zero_of_eval_eq_one h1
  rw [sumB_append, sumB_invWord] at h2
  simp only [Prod.fst_add, Prod.fst_neg] at h2
  omega

lemma phiX_one (k : ℕ) : phiX k 1 = 0 :=
  phiX_eq_sumB_fst 1 [] rfl

lemma phiX_mul (k : ℕ) (g₁ g₂ : G k) : phiX k (g₁ * g₂) = phiX k g₁ + phiX k g₂ := by
  rcases exists_word_of_mem_G g₁.2 with ⟨w₁, hw₁⟩
  rcases exists_word_of_mem_G g₂.2 with ⟨w₂, hw₂⟩
  rw [phiX_eq_sumB_fst g₁ w₁ hw₁, phiX_eq_sumB_fst g₂ w₂ hw₂]
  have h12 : evalWord k (w₁ ++ w₂) = (g₁ * g₂).1 := by
    rw [evalWord_append, hw₁, hw₂]; rfl
  rw [phiX_eq_sumB_fst (g₁ * g₂) (w₁ ++ w₂) h12, sumB_append]
  rfl

lemma phiX_aPerm (k : ℕ) (r : ZMod (m k)) :
    phiX k ⟨aPerm k r, aPerm_mem_G k r⟩ = 0 :=
  phiX_eq_sumB_fst ⟨aPerm k r, aPerm_mem_G k r⟩ [.a r] (by simp [evalWord, evalGen])

lemma phiX_bPerm (k : ℕ) (b : ℤ × ℤ) :
    phiX k ⟨bPerm k b, bPerm_mem_G k b⟩ = b.1 := by
  have h := phiX_eq_sumB_fst ⟨bPerm k b, bPerm_mem_G k b⟩ [.b b] (by simp [evalWord, evalGen])
  simpa [sumB] using h

noncomputable def phiXHom (k : ℕ) : G k →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (phiX k g)
  map_one' := by simp [phiX_one]
  map_mul' g₁ g₂ := by simp [phiX_mul, ofAdd_add]

lemma phiXHom_surjective (k : ℕ) : Function.Surjective (phiXHom k) := by
  intro z
  refine ⟨⟨bPerm k (Multiplicative.toAdd z, 0), bPerm_mem_G k _⟩, ?_⟩
  simp [phiXHom, phiX_bPerm]

lemma not_isJustInfinite_G0 : ¬ IsJustInfinite (G 0) := by
  rintro ⟨_, hji⟩
  set N : Subgroup (G 0) := (phiXHom 0).ker
  have hN_norm : N.Normal := MonoidHom.normal_ker (phiXHom 0)
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have hmem : (⟨aPerm 0 1, aPerm_mem_G 0 1⟩ : G 0) ∈ N := by
      simp [N, MonoidHom.mem_ker, phiXHom, phiX_aPerm]
    rw [hbot, Subgroup.mem_bot] at hmem
    exact aPerm_ne_one 0 (congrArg Subtype.val hmem)
  have hfin : N.FiniteIndex := hji N hN_norm hN_ne_bot
  have hqfin : Finite (G 0 ⧸ N) := Nat.finite_of_card_ne_zero hfin.index_ne_zero
  have heq : (G 0 ⧸ N) ≃* Multiplicative ℤ :=
    QuotientGroup.quotientKerEquivOfSurjective (phiXHom 0) (phiXHom_surjective 0)
  have : Infinite (G 0 ⧸ N) := (Equiv.infinite_iff heq.toEquiv).mpr inferInstance
  exact not_finite (G 0 ⧸ N)

/-! ### Section 5: FiniteIndex helpers and IsBranchGroup (G 0) -/

lemma finiteIndex_of_finite_quotient {H : Type*} [Group H] (K : Subgroup H)
    [Finite (H ⧸ K)] : K.FiniteIndex := by
  refine ⟨?_⟩
  change Nat.card (H ⧸ K) ≠ 0
  exact Nat.ne_of_gt Nat.card_pos

lemma finite_quotient_of_finiteIndex {H : Type*} [Group H] (K : Subgroup H)
    [hK : K.FiniteIndex] : Finite (H ⧸ K) :=
  Nat.finite_of_card_ne_zero hK.index_ne_zero

lemma finiteIndex_of_le_aux {H : Type*} [Group H] {K₁ K₂ : Subgroup H}
    (hle : K₁ ≤ K₂) [h₁ : K₁.FiniteIndex] : K₂.FiniteIndex := by
  have : Finite (H ⧸ K₁) := finite_quotient_of_finiteIndex K₁
  let qmap : H ⧸ K₁ → H ⧸ K₂ := fun q =>
    Quotient.liftOn' q (fun x => (QuotientGroup.mk x : H ⧸ K₂))
      (fun x y h => QuotientGroup.eq.mpr (hle (QuotientGroup.leftRel_apply.mp h)))
  have hsurj : Function.Surjective qmap := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x => exact ⟨QuotientGroup.mk x, rfl⟩
  have : Finite (H ⧸ K₂) := Finite.of_surjective qmap hsurj
  exact finiteIndex_of_finite_quotient K₂

lemma finiteIndex_comap_aux {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (f : H₁ →* H₂) (K : Subgroup H₂) [hK : K.FiniteIndex] : (K.comap f).FiniteIndex := by
  have : Finite (H₂ ⧸ K) := finite_quotient_of_finiteIndex K
  let qf : H₁ ⧸ K.comap f → H₂ ⧸ K := fun q =>
    Quotient.liftOn' q (fun x => (QuotientGroup.mk (f x) : H₂ ⧸ K))
      (fun x y h => QuotientGroup.eq.mpr (by
        have h' : x⁻¹ * y ∈ K.comap f := QuotientGroup.leftRel_apply.mp h
        change f (x⁻¹ * y) ∈ K at h'
        rwa [map_mul, map_inv] at h'))
  have hinj : Function.Injective qf := by
    intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with
    | H x₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H x₂ =>
        change (QuotientGroup.mk (f x₁) : H₂ ⧸ K) = QuotientGroup.mk (f x₂) at h
        rw [QuotientGroup.eq] at h ⊢
        change f (x₁⁻¹ * x₂) ∈ K
        rw [map_mul, map_inv]
        exact h
  have : Finite (H₁ ⧸ K.comap f) := Finite.of_injective qf hinj
  exact finiteIndex_of_finite_quotient (K.comap f)

lemma finiteIndex_ker_of_finite {H₁ H₂ : Type*} [Group H₁] [Group H₂] [Finite H₂]
    (f : H₁ →* H₂) : f.ker.FiniteIndex := by
  have h : f.ker = (⊥ : Subgroup H₂).comap f := rfl
  rw [h]
  have : Finite (H₂ ⧸ (⊥ : Subgroup H₂)) :=
    Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  have : (⊥ : Subgroup H₂).FiniteIndex := finiteIndex_of_finite_quotient ⊥
  exact finiteIndex_comap_aux f ⊥

lemma finiteIndex_iInf_aux {H ι : Type*} [Group H] [Finite ι]
    (K : ι → Subgroup H) [∀ i, (K i).FiniteIndex] : (⨅ i, K i).FiniteIndex := by
  have : ∀ i, Finite (H ⧸ K i) := fun i => finite_quotient_of_finiteIndex (K i)
  let phi : H ⧸ (⨅ i, K i) → ∀ i, H ⧸ K i := fun q i =>
    Quotient.liftOn' q (fun x => (QuotientGroup.mk x : H ⧸ K i))
      (fun x y h => QuotientGroup.eq.mpr
        (Subgroup.mem_iInf.mp (QuotientGroup.leftRel_apply.mp h) i))
  have hinj : Function.Injective phi := by
    intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with
    | H x₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H x₂ =>
        rw [QuotientGroup.eq, Subgroup.mem_iInf]
        intro i
        have hi : (QuotientGroup.mk x₁ : H ⧸ K i) = QuotientGroup.mk x₂ := congrFun h i
        exact QuotientGroup.eq.mp hi
  have : Finite (H ⧸ (⨅ i, K i)) := Finite.of_injective phi hinj
  exact finiteIndex_of_finite_quotient (⨅ i, K i)

lemma finiteIndex_map_subtype_aux {H : Type*} [Group H] (K : Subgroup H)
    (L : Subgroup K) [hK : K.FiniteIndex] [hL : L.FiniteIndex] :
    (L.map K.subtype).FiniteIndex := by
  have : Finite (H ⧸ K) := finite_quotient_of_finiteIndex K
  have : Finite (K ⧸ L) := finite_quotient_of_finiteIndex L
  let f : (H ⧸ K) × (K ⧸ L) → H ⧸ L.map K.subtype := fun p =>
    QuotientGroup.mk (Quotient.out p.1 * (Quotient.out p.2 : K).1)
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      let q₁ : H ⧸ K := QuotientGroup.mk x
      have hmemK : (Quotient.out q₁)⁻¹ * x ∈ K := by
        have hq : (QuotientGroup.mk (Quotient.out q₁) : H ⧸ K) = QuotientGroup.mk x :=
          Quotient.out_eq q₁
        exact QuotientGroup.eq.mp hq
      let k : K := ⟨(Quotient.out q₁)⁻¹ * x, hmemK⟩
      let q₂ : K ⧸ L := QuotientGroup.mk k
      refine ⟨(q₁, q₂), ?_⟩
      change QuotientGroup.mk (Quotient.out q₁ * (Quotient.out q₂ : K).1) = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      have hq₂ : (QuotientGroup.mk (Quotient.out q₂) : K ⧸ L) = QuotientGroup.mk k :=
        Quotient.out_eq q₂
      have hmemL : (Quotient.out q₂)⁻¹ * k ∈ L := QuotientGroup.eq.mp hq₂
      refine ⟨(Quotient.out q₂)⁻¹ * k, hmemL, ?_⟩
      change ((Quotient.out q₂ : K).1)⁻¹ * ((Quotient.out q₁)⁻¹ * x) =
        (Quotient.out q₁ * (Quotient.out q₂ : K).1)⁻¹ * x
      group
  have : Finite (H ⧸ L.map K.subtype) := Finite.of_surjective f hsurj
  exact finiteIndex_of_finite_quotient (L.map K.subtype)

lemma finiteIndex_pi_aux {H ι : Type*} [Group H] [Finite ι]
    (L : Subgroup H) [hL : L.FiniteIndex] :
    (Subgroup.pi Set.univ (fun _ : ι => L)).FiniteIndex := by
  have : Finite (H ⧸ L) := finite_quotient_of_finiteIndex L
  let phi : (ι → H) ⧸ Subgroup.pi Set.univ (fun _ : ι => L) → (ι → H ⧸ L) := fun q i =>
    Quotient.liftOn' q (fun f => (QuotientGroup.mk (f i) : H ⧸ L))
      (fun f₁ f₂ h => QuotientGroup.eq.mpr
        (QuotientGroup.leftRel_apply.mp h i (Set.mem_univ i)))
  have hinj : Function.Injective phi := by
    intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with
    | H f₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H f₂ =>
        rw [QuotientGroup.eq]
        intro i _
        have hi : (QuotientGroup.mk (f₁ i) : H ⧸ L) = QuotientGroup.mk (f₂ i) := congrFun h i
        exact QuotientGroup.eq.mp hi
  have : Finite ((ι → H) ⧸ Subgroup.pi Set.univ (fun _ : ι => L)) :=
    Finite.of_injective phi hinj
  exact finiteIndex_of_finite_quotient _

/-! Level-1 stabilizer, surjectivity onto G (k+1), and ristZeroImg k -/

def rootHom (k : ℕ) : G k →* Equiv.Perm (Fin (m k)) where
  toFun g := rootPerm (isTreeAut_of_mem_G g.2)
  map_one' := by
    rw [rootPerm_proof_irrel _ isTreeAut_one rfl, rootPerm_one]
  map_mul' g₁ g₂ := by
    rw [rootPerm_proof_irrel _
      (isTreeAut_mul (isTreeAut_of_mem_G g₁.2) (isTreeAut_of_mem_G g₂.2)) rfl, rootPerm_mul]

def stabOne (k : ℕ) : Subgroup (G k) := (rootHom k).ker

def sectionOneHom (k : ℕ) (i : Fin (m k)) : stabOne k →* G (k + 1) where
  toFun g := ⟨sectionAt g.1.1 (isTreeAut_of_mem_G g.1.2) i, sectionAt_mem_G g.1.2 i⟩
  map_one' := Subtype.ext (by
    change sectionAt (1 : Equiv.Perm (Vertex (mShift k))) _ i = 1
    rw [sectionAt_proof_irrel _ isTreeAut_one rfl, sectionAt_one])
  map_mul' g₁ g₂ := Subtype.ext (by
    have h2 : rootPerm (isTreeAut_of_mem_G g₂.1.2) = 1 := g₂.2
    change sectionAt (g₁.1.1 * g₂.1.1) _ i = _
    rw [sectionAt_proof_irrel _
      (isTreeAut_mul (isTreeAut_of_mem_G g₁.1.2) (isTreeAut_of_mem_G g₂.1.2)) rfl,
      sectionAt_mul, h2, Equiv.Perm.one_apply]
    rfl)

lemma sectionOneHom_zero_surjective (k : ℕ) :
    Function.Surjective (sectionOneHom k ⟨0, m_pos k⟩) := by
  have hle : (⊤ : Subgroup (G (k + 1))) ≤ (sectionOneHom k ⟨0, m_pos k⟩).range := by
    intro h _
    have hsub : G (k + 1) ≤ (sectionOneHom k ⟨0, m_pos k⟩).range.map (G (k + 1)).subtype := by
      dsimp only [G]
      rw [Subgroup.closure_le]
      intro x hx
      simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rcases omega_exists_eq_one k with ⟨b, hb⟩
        let g : G k := ⟨aPerm k (-1) * bPerm k b * aPerm k 1,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ (aPerm_mem_G k _) (bPerm_mem_G k _))
            (aPerm_mem_G k _)⟩
        have hg_stab : g ∈ stabOne k := by
          change rootPerm (isTreeAut_of_mem_G g.2) = 1
          have h12 := isTreeAut_mul (isTreeAut_aPerm k (-1)) (isTreeAut_bPerm k b)
          have htr := isTreeAut_mul h12 (isTreeAut_aPerm k 1)
          rw [rootPerm_proof_irrel _ htr rfl, rootPerm_mul h12 (isTreeAut_aPerm k 1),
            rootPerm_mul (isTreeAut_aPerm k (-1)) (isTreeAut_bPerm k b),
            rootPerm_aPerm, rootPerm_bPerm, rootPerm_aPerm, mul_one, shiftPerm_add,
            neg_add_cancel, shiftPerm_zero]
        refine ⟨⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩, ⟨⟨g, hg_stab⟩, ?_⟩, rfl⟩
        apply Subtype.ext
        have h12 := isTreeAut_mul (isTreeAut_aPerm k (-1)) (isTreeAut_bPerm k b)
        have htr := isTreeAut_mul h12 (isTreeAut_aPerm k 1)
        change sectionAt g.1 (isTreeAut_of_mem_G g.2) ⟨0, m_pos k⟩ = aPerm (k + 1) 1
        rw [sectionAt_proof_irrel _ htr rfl, sectionAt_mul h12 (isTreeAut_aPerm k 1),
          sectionAt_mul (isTreeAut_aPerm k (-1)) (isTreeAut_bPerm k b),
          rootPerm_aPerm, rootPerm_bPerm, Equiv.Perm.one_apply,
          sectionAt_aPerm, sectionAt_aPerm, one_mul, mul_one, sectionAt_bPerm]
        have hidx : (shiftPerm k 1 ⟨0, m_pos k⟩).1 = 1 := shiftFin_one_zero k
        rw [hidx]
        simp [hb]
      · let g : G k := ⟨bPerm k (1, 0), bPerm_mem_G k (1, 0)⟩
        have hg_stab : g ∈ stabOne k := by
          change rootPerm (isTreeAut_of_mem_G g.2) = 1
          rw [rootPerm_proof_irrel _ (isTreeAut_bPerm k (1, 0)) rfl, rootPerm_bPerm]
        refine ⟨⟨bPerm (k + 1) (1, 0), bPerm_mem_G (k + 1) (1, 0)⟩, ⟨⟨g, hg_stab⟩, ?_⟩, rfl⟩
        apply Subtype.ext
        change sectionAt (bPerm k (1, 0)) _ ⟨0, m_pos k⟩ = bPerm (k + 1) (1, 0)
        rw [sectionAt_proof_irrel _ (isTreeAut_bPerm k (1, 0)) rfl, sectionAt_bPerm]
        simp
      · let g : G k := ⟨bPerm k (0, 1), bPerm_mem_G k (0, 1)⟩
        have hg_stab : g ∈ stabOne k := by
          change rootPerm (isTreeAut_of_mem_G g.2) = 1
          rw [rootPerm_proof_irrel _ (isTreeAut_bPerm k (0, 1)) rfl, rootPerm_bPerm]
        refine ⟨⟨bPerm (k + 1) (0, 1), bPerm_mem_G (k + 1) (0, 1)⟩, ⟨⟨g, hg_stab⟩, ?_⟩, rfl⟩
        apply Subtype.ext
        change sectionAt (bPerm k (0, 1)) _ ⟨0, m_pos k⟩ = bPerm (k + 1) (0, 1)
        rw [sectionAt_proof_irrel _ (isTreeAut_bPerm k (0, 1)) rfl, sectionAt_bPerm]
        simp
    rcases hsub h.2 with ⟨h', hh', heq⟩
    have : h' = h := Subtype.ext heq
    rwa [← this]
  intro h
  exact hle (Subgroup.mem_top h)

lemma level_transitive_aux :
    ∀ n k (u v : Vertex (mShift k)),
      u.1.length = n → v.1.length = n → ∃ g ∈ G k, g u = v := by
  intro n
  induction n with
  | zero =>
    intro k u v hu hv
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    apply Subtype.ext
    rw [Equiv.Perm.one_apply, List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
  | succ n ih =>
    intro k u v hu hv
    have hune : u.1 ≠ [] := by intro h; simp [h] at hu
    have hvne : v.1 ≠ [] := by intro h; simp [h] at hv
    let iu := headFin u hune
    let iv := headFin v hvne
    let tu := tailVertex u hune
    let tv := tailVertex v hvne
    have htu : tu.1.length = n := by
      cases hl : u.1 with
      | nil => exact (hune hl).elim
      | cons a rest => simp [tu, tailVertex, hl] at hu ⊢; omega
    have htv : tv.1.length = n := by
      cases hl : v.1 with
      | nil => exact (hvne hl).elim
      | cons a rest => simp [tv, tailVertex, hl] at hv ⊢; omega
    rcases ih (k + 1) tu tv htu htv with ⟨h, hhG, hhuv⟩
    rcases sectionOneHom_zero_surjective k ⟨h, hhG⟩ with ⟨g₁, hg₁⟩
    let ru : ZMod (m k) := (iu.1 : ZMod (m k))
    let rv : ZMod (m k) := (iv.1 : ZMod (m k))
    refine ⟨aPerm k rv * g₁.1.1 * aPerm k (-ru),
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (aPerm_mem_G k rv) g₁.1.2) (aPerm_mem_G k (-ru)), ?_⟩
    rw [← consVertex_head_tail u hune, ← consVertex_head_tail v hvne]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hstep1 : aPerm k (-ru) (consVertex k iu tu) = consVertex k ⟨0, m_pos k⟩ tu := by
      rw [g_consVertex (isTreeAut_aPerm k (-ru)), rootPerm_aPerm, sectionAt_aPerm,
        Equiv.Perm.one_apply]
      congr 1
      apply Fin.ext
      simp only [shiftPerm, Equiv.coe_fn_mk, shiftFin]
      have hru : (ru : ZMod (m k)).val = iu.1 := ZMod.val_natCast_of_lt iu.2
      have hcast : ((iu.1 + (-ru).val : ℕ) : ZMod (m k)) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        simp [ru]
      have hdvd : m k ∣ (iu.1 + (-ru).val) :=
        (ZMod.natCast_eq_zero_iff (iu.1 + (-ru).val) (m k)).mp hcast
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hstep2 : g₁.1.1 (consVertex k ⟨0, m_pos k⟩ tu) = consVertex k ⟨0, m_pos k⟩ tv := by
      rw [g_consVertex (isTreeAut_of_mem_G g₁.1.2)]
      have hrt : rootPerm (isTreeAut_of_mem_G g₁.1.2) = 1 := g₁.2
      rw [hrt, Equiv.Perm.one_apply]
      have hsec : sectionAt g₁.1.1 (isTreeAut_of_mem_G g₁.1.2) ⟨0, m_pos k⟩ = h :=
        congrArg Subtype.val hg₁
      rw [hsec, hhuv]
    have hstep3 : aPerm k rv (consVertex k ⟨0, m_pos k⟩ tv) = consVertex k iv tv := by
      rw [g_consVertex (isTreeAut_aPerm k rv), rootPerm_aPerm, sectionAt_aPerm,
        Equiv.Perm.one_apply]
      congr 1
      apply Fin.ext
      simp only [shiftPerm, Equiv.coe_fn_mk, shiftFin, zero_add]
      rw [ZMod.val_natCast_of_lt iv.2, Nat.mod_eq_of_lt iv.2]
    rw [hstep1, hstep2, hstep3]

/-! Rigid stabilizer of coordinate 0 and its finite index in G (k+1) -/

def ristZeroImg (k : ℕ) : Subgroup (G (k + 1)) where
  carrier := {h : G (k + 1) | ∃ g : stabOne k,
    sectionOneHom k ⟨0, m_pos k⟩ g = h ∧
    ∀ i : Fin (m k), i ≠ ⟨0, m_pos k⟩ → sectionOneHom k i g = 1}
  one_mem' := ⟨1, map_one _, fun i _ => map_one _⟩
  mul_mem' := by
    rintro h₁ h₂ ⟨g₁, hg₁0, hg₁o⟩ ⟨g₂, hg₂0, hg₂o⟩
    refine ⟨g₁ * g₂, by rw [map_mul, hg₁0, hg₂0], fun i hi => by
      rw [map_mul, hg₁o i hi, hg₂o i hi, mul_one]⟩
  inv_mem' := by
    rintro h ⟨g, hg0, hgo⟩
    refine ⟨g⁻¹, by rw [map_inv, hg0], fun i hi => by
      rw [map_inv, hgo i hi, inv_one]⟩

instance ristZeroImg_normal (k : ℕ) : (ristZeroImg k).Normal where
  conj_mem h hh x := by
    rcases hh with ⟨g, hg0, hgo⟩
    rcases sectionOneHom_zero_surjective k x with ⟨u, hu⟩
    refine ⟨u * g * u⁻¹, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hu, hg0]
    · intro i hi
      rw [map_mul, map_mul, map_inv, hgo i hi, mul_one, mul_inv_cancel]

lemma bPerm_mem_ristZeroImg_of_omega_zero (k : ℕ) (b : ℤ × ℤ) (hb : omega k b = 0) :
    ⟨bPerm (k + 1) b, bPerm_mem_G (k + 1) b⟩ ∈ ristZeroImg k := by
  let g : G k := ⟨bPerm k b, bPerm_mem_G k b⟩
  have hstab : g ∈ stabOne k := by
    change rootPerm (isTreeAut_of_mem_G g.2) = 1
    rw [rootPerm_proof_irrel _ (isTreeAut_bPerm k b) rfl, rootPerm_bPerm]
  refine ⟨⟨g, hstab⟩, ?_, ?_⟩
  · apply Subtype.ext
    change sectionAt (bPerm k b) _ ⟨0, m_pos k⟩ = bPerm (k + 1) b
    rw [sectionAt_proof_irrel _ (isTreeAut_bPerm k b) rfl, sectionAt_bPerm]
    simp
  · intro i hi
    apply Subtype.ext
    change sectionAt (bPerm k b) _ i = 1
    rw [sectionAt_proof_irrel _ (isTreeAut_bPerm k b) rfl, sectionAt_bPerm]
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp only [hi0, if_false]
    split_ifs
    · rw [hb, aPerm_zero]
    · rfl

lemma comm_a_b_mem_ristZeroImg (k : ℕ) (c : ℤ × ℤ) :
    ⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩ *
    ⟨bPerm (k + 1) c, bPerm_mem_G (k + 1) c⟩ *
    ⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩⁻¹ *
    ⟨bPerm (k + 1) c, bPerm_mem_G (k + 1) c⟩⁻¹ ∈ ristZeroImg k := by
  rcases omega_exists_eq_one k with ⟨b, hb⟩
  let g₁ : G k := ⟨bPerm k b, bPerm_mem_G k b⟩
  let g₂ : G k := ⟨aPerm k 1 * bPerm k c * aPerm k (-1),
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (aPerm_mem_G k 1) (bPerm_mem_G k c))
      (aPerm_mem_G k (-1))⟩
  have hg₁_stab : g₁ ∈ stabOne k := by
    change rootPerm (isTreeAut_of_mem_G g₁.2) = 1
    rw [rootPerm_proof_irrel _ (isTreeAut_bPerm k b) rfl, rootPerm_bPerm]
  have hg₂_stab : g₂ ∈ stabOne k := by
    change rootPerm (isTreeAut_of_mem_G g₂.2) = 1
    have h12 := isTreeAut_mul (isTreeAut_aPerm k 1) (isTreeAut_bPerm k c)
    have htr := isTreeAut_mul h12 (isTreeAut_aPerm k (-1))
    rw [rootPerm_proof_irrel _ htr rfl, rootPerm_mul h12 (isTreeAut_aPerm k (-1)),
      rootPerm_mul (isTreeAut_aPerm k 1) (isTreeAut_bPerm k c),
      rootPerm_aPerm, rootPerm_bPerm, rootPerm_aPerm, mul_one, shiftPerm_add,
      add_neg_cancel, shiftPerm_zero]
  let comm : G k := g₁ * g₂ * g₁⁻¹ * g₂⁻¹
  have hcomm_stab : comm ∈ stabOne k := by
    change rootHom k (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1
    have h1 : rootHom k g₁ = 1 := hg₁_stab
    have h2 : rootHom k g₂ = 1 := hg₂_stab
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1, h2]
    group
  let g : G k := ⟨aPerm k (-1), aPerm_mem_G k (-1)⟩ * comm * ⟨aPerm k 1, aPerm_mem_G k 1⟩
  have hg_stab : g ∈ stabOne k := by
    change rootHom k (⟨aPerm k (-1), aPerm_mem_G k (-1)⟩ * comm * ⟨aPerm k 1, aPerm_mem_G k 1⟩) = 1
    simp only [map_mul]
    have hc : rootHom k comm = 1 := hcomm_stab
    rw [hc, mul_one]
    change rootPerm _ * rootPerm _ = 1
    rw [rootPerm_proof_irrel _ (isTreeAut_aPerm k (-1)) rfl,
      rootPerm_proof_irrel _ (isTreeAut_aPerm k 1) rfl,
      rootPerm_aPerm, rootPerm_aPerm, shiftPerm_add, neg_add_cancel, shiftPerm_zero]
  have hsec_g2 : ∀ j : Fin (m k),
      sectionAt g₂.1 (isTreeAut_of_mem_G g₂.2) j =
        sectionAt (bPerm k c) (isTreeAut_bPerm k c) (shiftPerm k (-1) j) := by
    intro j
    have h12 := isTreeAut_mul (isTreeAut_aPerm k 1) (isTreeAut_bPerm k c)
    have htr := isTreeAut_mul h12 (isTreeAut_aPerm k (-1))
    rw [sectionAt_proof_irrel _ htr rfl, sectionAt_mul h12 (isTreeAut_aPerm k (-1)),
      sectionAt_mul (isTreeAut_aPerm k 1) (isTreeAut_bPerm k c),
      rootPerm_aPerm, sectionAt_aPerm, sectionAt_aPerm, one_mul, mul_one]
  have hsec_g : ∀ i : Fin (m k),
      sectionAt g.1 (isTreeAut_of_mem_G g.2) i =
        sectionAt comm.1 (isTreeAut_of_mem_G comm.2) (shiftPerm k 1 i) := by
    intro i
    have h12 := isTreeAut_mul (isTreeAut_aPerm k (-1)) (isTreeAut_of_mem_G comm.2)
    have htr := isTreeAut_mul h12 (isTreeAut_aPerm k 1)
    have hg_eq : g.1 = aPerm k (-1) * comm.1 * aPerm k 1 := rfl
    rw [sectionAt_proof_irrel (isTreeAut_of_mem_G g.2) htr hg_eq,
      sectionAt_mul h12 (isTreeAut_aPerm k 1),
      sectionAt_mul (isTreeAut_aPerm k (-1)) (isTreeAut_of_mem_G comm.2),
      rootPerm_aPerm, sectionAt_aPerm, sectionAt_aPerm, one_mul, mul_one]
  have hsec_comm : ∀ j : Fin (m k),
      sectionAt comm.1 (isTreeAut_of_mem_G comm.2) j =
        sectionAt g₁.1 (isTreeAut_of_mem_G g₁.2) j *
        sectionAt g₂.1 (isTreeAut_of_mem_G g₂.2) j *
        (sectionAt g₁.1 (isTreeAut_of_mem_G g₁.2) j)⁻¹ *
        (sectionAt g₂.1 (isTreeAut_of_mem_G g₂.2) j)⁻¹ := by
    intro j
    have h' : sectionOneHom k j ⟨comm, hcomm_stab⟩ =
        sectionOneHom k j ⟨g₁, hg₁_stab⟩ * sectionOneHom k j ⟨g₂, hg₂_stab⟩ *
        (sectionOneHom k j ⟨g₁, hg₁_stab⟩)⁻¹ * (sectionOneHom k j ⟨g₂, hg₂_stab⟩)⁻¹ := by
      change sectionOneHom k j (⟨g₁, hg₁_stab⟩ * ⟨g₂, hg₂_stab⟩ *
        ⟨g₁, hg₁_stab⟩⁻¹ * ⟨g₂, hg₂_stab⟩⁻¹) = _
      simp only [map_mul, map_inv]
    exact congrArg Subtype.val h'
  refine ⟨⟨g, hg_stab⟩, ?_, ?_⟩
  · apply Subtype.ext
    change sectionAt g.1 (isTreeAut_of_mem_G g.2) ⟨0, m_pos k⟩ = _
    rw [hsec_g, hsec_comm, hsec_g2]
    have h1 : (shiftPerm k 1 ⟨0, m_pos k⟩).1 = 1 := shiftFin_one_zero k
    have h0 : (shiftPerm k (-1) (shiftPerm k 1 ⟨0, m_pos k⟩)).1 = 0 := by
      have : shiftPerm k (-1) (shiftPerm k 1 ⟨0, m_pos k⟩) = ⟨0, m_pos k⟩ := by
        change (shiftPerm k (-1) * shiftPerm k 1) ⟨0, m_pos k⟩ = _
        rw [shiftPerm_add, neg_add_cancel, shiftPerm_zero, Equiv.Perm.one_apply]
      rw [this]
    have hs1 : sectionAt g₁.1 (isTreeAut_of_mem_G g₁.2) (shiftPerm k 1 ⟨0, m_pos k⟩) =
        aPerm (k + 1) 1 := by
      rw [sectionAt_proof_irrel _ (isTreeAut_bPerm k b) rfl, sectionAt_bPerm, h1]
      simp [hb]
    have hs2 : sectionAt (bPerm k c) (isTreeAut_bPerm k c)
        (shiftPerm k (-1) (shiftPerm k 1 ⟨0, m_pos k⟩)) = bPerm (k + 1) c := by
      rw [sectionAt_bPerm, h0]
      simp
    rw [hs1, hs2]
    rfl
  · intro i hi
    apply Subtype.ext
    change sectionAt g.1 (isTreeAut_of_mem_G g.2) i = 1
    rw [hsec_g, hsec_comm, hsec_g2]
    set j : Fin (m k) := shiftPerm k 1 i
    have hj_ne_one : j.1 ≠ 1 := by
      intro hj1
      have h1 : shiftPerm k 1 i = shiftPerm k 1 ⟨0, m_pos k⟩ := by
        apply Fin.ext
        change (shiftPerm k 1 i).1 = (shiftFin k 1 ⟨0, m_pos k⟩).1
        rw [shiftFin_one_zero k]
        exact hj1
      exact hi ((shiftPerm k 1).injective h1)
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, m_pos k⟩ := Fin.ext hj0
      have hs2 : sectionAt (bPerm k c) (isTreeAut_bPerm k c) (shiftPerm k (-1) j) = 1 := by
        rw [sectionAt_bPerm, hj_eq]
        have hm3 : 3 ≤ m k := m_ge_three k
        have hneg : (shiftPerm k (-1) ⟨0, m_pos k⟩).1 = m k - 1 := shiftFin_neg_one_zero k
        rw [hneg]
        have hne0 : m k - 1 ≠ 0 := by omega
        have hne1 : m k - 1 ≠ 1 := by omega
        simp [hne0, hne1]
      rw [hs2]
      group
    · have hs1 : sectionAt g₁.1 (isTreeAut_of_mem_G g₁.2) j = 1 := by
        rw [sectionAt_proof_irrel _ (isTreeAut_bPerm k b) rfl, sectionAt_bPerm]
        simp [hj0, hj_ne_one]
      rw [hs1]
      group

instance ristZeroImg_finiteIndex (k : ℕ) : (ristZeroImg k).FiniteIndex := by
  let Q := G (k + 1) ⧸ ristZeroImg k
  let q : G (k + 1) →* Q := QuotientGroup.mk' (ristZeroImg k)
  let qa : Q := q ⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩
  let qb1 : Q := q ⟨bPerm (k + 1) (1, 0), bPerm_mem_G (k + 1) (1, 0)⟩
  let qb2 : Q := q ⟨bPerm (k + 1) (0, 1), bPerm_mem_G (k + 1) (0, 1)⟩
  have hcomm_ab1 : qa * qb1 = qb1 * qa := by
    have hmem := comm_a_b_mem_ristZeroImg k (1, 0)
    have h1 : q (⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩ *
        ⟨bPerm (k + 1) (1, 0), bPerm_mem_G (k + 1) (1, 0)⟩ *
        ⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩⁻¹ *
        ⟨bPerm (k + 1) (1, 0), bPerm_mem_G (k + 1) (1, 0)⟩⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv] at h1
    calc qa * qb1 = (qa * qb1 * qa⁻¹ * qb1⁻¹) * (qb1 * qa) := by group
      _ = 1 * (qb1 * qa) := by rw [h1]
      _ = qb1 * qa := one_mul _
  have hcomm_ab2 : qa * qb2 = qb2 * qa := by
    have hmem := comm_a_b_mem_ristZeroImg k (0, 1)
    have h1 : q (⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩ *
        ⟨bPerm (k + 1) (0, 1), bPerm_mem_G (k + 1) (0, 1)⟩ *
        ⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩⁻¹ *
        ⟨bPerm (k + 1) (0, 1), bPerm_mem_G (k + 1) (0, 1)⟩⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv] at h1
    calc qa * qb2 = (qa * qb2 * qa⁻¹ * qb2⁻¹) * (qb2 * qa) := by group
      _ = 1 * (qb2 * qa) := by rw [h1]
      _ = qb2 * qa := one_mul _
  have hcomm_b12 : qb1 * qb2 = qb2 * qb1 := by
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    change bPerm (k + 1) (1, 0) * bPerm (k + 1) (0, 1) =
      bPerm (k + 1) (0, 1) * bPerm (k + 1) (1, 0)
    rw [bPerm_add, bPerm_add, add_comm ((1 : ℤ), (0 : ℤ))]
  have ha_pow : qa ^ m (k + 1) = 1 := by
    rw [← map_pow]
    have h1 : (⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩ : G (k + 1)) ^ m (k + 1) = 1 := by
      apply Subtype.ext
      change (aPerm (k + 1) 1) ^ m (k + 1) = 1
      rw [aPerm_npow, nsmul_eq_mul, mul_one, ZMod.natCast_self, aPerm_zero]
    rw [h1, map_one]
  have hb1_pow : qb1 ^ m (k + 1) = 1 := by
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    have h1 : (⟨bPerm (k + 1) (1, 0), bPerm_mem_G (k + 1) (1, 0)⟩ : G (k + 1)) ^ m (k + 1) =
        ⟨bPerm (k + 1) ((m (k + 1) : ℤ), 0), bPerm_mem_G (k + 1) _⟩ := by
      apply Subtype.ext
      change (bPerm (k + 1) (1, 0)) ^ (m (k + 1) : ℤ) = _
      rw [bPerm_zpow]
      congr 1
      ext <;> simp
    rw [h1]
    apply bPerm_mem_ristZeroImg_of_omega_zero
    have heq : ((m (k + 1) : ℤ), (0 : ℤ)) = m (k + 1) • ((1 : ℤ), (0 : ℤ)) := by ext <;> simp
    rw [heq, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hb2_pow : qb2 ^ m (k + 1) = 1 := by
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    have h1 : (⟨bPerm (k + 1) (0, 1), bPerm_mem_G (k + 1) (0, 1)⟩ : G (k + 1)) ^ m (k + 1) =
        ⟨bPerm (k + 1) (0, (m (k + 1) : ℤ)), bPerm_mem_G (k + 1) _⟩ := by
      apply Subtype.ext
      change (bPerm (k + 1) (0, 1)) ^ (m (k + 1) : ℤ) = _
      rw [bPerm_zpow]
      congr 1
      ext <;> simp
    rw [h1]
    apply bPerm_mem_ristZeroImg_of_omega_zero
    have heq : ((0 : ℤ), (m (k + 1) : ℤ)) = m (k + 1) • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    rw [heq, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let f : Fin (m (k + 1)) × Fin (m (k + 1)) × Fin (m (k + 1)) → Q :=
    fun p => qa ^ p.1.1 * qb1 ^ p.2.1.1 * qb2 ^ p.2.2.1
  have hpow_mod : ∀ (x : Q) (n : ℕ), x ^ m (k + 1) = 1 → x ^ n = x ^ (n % m (k + 1)) := by
    intro x n hx
    conv_lhs => rw [← Nat.div_add_mod n (m (k + 1))]
    rw [pow_add, pow_mul, hx, one_pow, one_mul]
  have hpow_comm : ∀ {x y : Q}, x * y = y * x → ∀ (i j : ℕ), x ^ i * y ^ j = y ^ j * x ^ i := by
    intro x y hxy i j
    exact (Commute.pow_pow hxy i j).eq
  let imgSub : Subgroup Q :=
    { carrier := Set.range f
      one_mem' := ⟨(⟨0, m_pos _⟩, ⟨0, m_pos _⟩, ⟨0, m_pos _⟩), by simp [f]⟩
      mul_mem' := by
        rintro _ _ ⟨⟨i₁, j₁, l₁⟩, rfl⟩ ⟨⟨i₂, j₂, l₂⟩, rfl⟩
        refine ⟨(⟨(i₁.1 + i₂.1) % m (k + 1), Nat.mod_lt _ (m_pos _)⟩,
          ⟨(j₁.1 + j₂.1) % m (k + 1), Nat.mod_lt _ (m_pos _)⟩,
          ⟨(l₁.1 + l₂.1) % m (k + 1), Nat.mod_lt _ (m_pos _)⟩), ?_⟩
        simp only [f]
        rw [← hpow_mod qa _ ha_pow, ← hpow_mod qb1 _ hb1_pow, ← hpow_mod qb2 _ hb2_pow,
          pow_add, pow_add, pow_add]
        have c1 := hpow_comm hcomm_ab1 i₂.1 j₁.1
        have c2 := hpow_comm hcomm_ab2 i₂.1 l₁.1
        have c3 := hpow_comm hcomm_b12 j₂.1 l₁.1
        calc qa ^ i₁.1 * qa ^ i₂.1 * (qb1 ^ j₁.1 * qb1 ^ j₂.1) * (qb2 ^ l₁.1 * qb2 ^ l₂.1)
            = qa ^ i₁.1 * (qa ^ i₂.1 * qb1 ^ j₁.1) * qb1 ^ j₂.1 * qb2 ^ l₁.1 * qb2 ^ l₂.1 := by group
          _ = qa ^ i₁.1 * (qb1 ^ j₁.1 * qa ^ i₂.1) * qb1 ^ j₂.1 * qb2 ^ l₁.1 * qb2 ^ l₂.1 := by rw [c1]
          _ = qa ^ i₁.1 * qb1 ^ j₁.1 * qa ^ i₂.1 * (qb1 ^ j₂.1 * qb2 ^ l₁.1) * qb2 ^ l₂.1 := by group
          _ = qa ^ i₁.1 * qb1 ^ j₁.1 * qa ^ i₂.1 * (qb2 ^ l₁.1 * qb1 ^ j₂.1) * qb2 ^ l₂.1 := by rw [c3]
          _ = qa ^ i₁.1 * qb1 ^ j₁.1 * (qa ^ i₂.1 * qb2 ^ l₁.1) * qb1 ^ j₂.1 * qb2 ^ l₂.1 := by group
          _ = qa ^ i₁.1 * qb1 ^ j₁.1 * (qb2 ^ l₁.1 * qa ^ i₂.1) * qb1 ^ j₂.1 * qb2 ^ l₂.1 := by rw [c2]
          _ = qa ^ i₁.1 * qb1 ^ j₁.1 * qb2 ^ l₁.1 * (qa ^ i₂.1 * qb1 ^ j₂.1 * qb2 ^ l₂.1) := by group
      inv_mem' := by
        rintro _ ⟨⟨i, j, l⟩, rfl⟩
        have hinv_pow : ∀ (x : Q) (t : Fin (m (k + 1))), x ^ m (k + 1) = 1 →
            (x ^ t.1)⁻¹ = x ^ ((m (k + 1) - t.1) % m (k + 1)) := by
          intro x t hx
          rw [← hpow_mod x _ hx]
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt t.2), hx]
        refine ⟨(⟨(m (k + 1) - i.1) % m (k + 1), Nat.mod_lt _ (m_pos _)⟩,
          ⟨(m (k + 1) - j.1) % m (k + 1), Nat.mod_lt _ (m_pos _)⟩,
          ⟨(m (k + 1) - l.1) % m (k + 1), Nat.mod_lt _ (m_pos _)⟩), ?_⟩
        simp only [f]
        rw [← hinv_pow qa i ha_pow, ← hinv_pow qb1 j hb1_pow, ← hinv_pow qb2 l hb2_pow]
        have c1 := hpow_comm hcomm_ab1 i.1 j.1
        have c2 := hpow_comm hcomm_ab2 i.1 l.1
        have c3 := hpow_comm hcomm_b12 j.1 l.1
        apply eq_inv_of_mul_eq_one_right
        calc (qa ^ i.1 * qb1 ^ j.1 * qb2 ^ l.1) * ((qa ^ i.1)⁻¹ * (qb1 ^ j.1)⁻¹ * (qb2 ^ l.1)⁻¹)
            = qa ^ i.1 * (qb1 ^ j.1 * qb2 ^ l.1) * (qa ^ i.1)⁻¹ * (qb1 ^ j.1)⁻¹ * (qb2 ^ l.1)⁻¹ := by group
          _ = qa ^ i.1 * qb1 ^ j.1 * (qb2 ^ l.1 * (qa ^ i.1)⁻¹) * (qb1 ^ j.1)⁻¹ * (qb2 ^ l.1)⁻¹ := by group
          _ = (qa ^ i.1 * qb1 ^ j.1 * qb2 ^ l.1) * ((qa ^ i.1)⁻¹ * (qb1 ^ j.1)⁻¹ * (qb2 ^ l.1)⁻¹) := by group
          _ = (qb2 ^ l.1 * qb1 ^ j.1 * qa ^ i.1) * ((qa ^ i.1)⁻¹ * (qb1 ^ j.1)⁻¹ * (qb2 ^ l.1)⁻¹) := by
              congr 1
              calc qa ^ i.1 * qb1 ^ j.1 * qb2 ^ l.1
                  = qb1 ^ j.1 * qa ^ i.1 * qb2 ^ l.1 := by rw [c1]
                _ = qb1 ^ j.1 * (qa ^ i.1 * qb2 ^ l.1) := by group
                _ = qb1 ^ j.1 * (qb2 ^ l.1 * qa ^ i.1) := by rw [c2]
                _ = (qb1 ^ j.1 * qb2 ^ l.1) * qa ^ i.1 := by group
                _ = (qb2 ^ l.1 * qb1 ^ j.1) * qa ^ i.1 := by rw [c3]
          _ = 1 := by group }
  have hsurj : Function.Surjective f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change q g ∈ imgSub
      have hsub : G (k + 1) ≤ (imgSub.comap q).map (G (k + 1)).subtype := by
        dsimp only [G]
        rw [Subgroup.closure_le]
        intro y hy
        have h1lt : 1 < m (k + 1) := lt_of_lt_of_le (by decide) (m_ge_three _)
        simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · refine ⟨⟨aPerm (k + 1) 1, aPerm_mem_G (k + 1) 1⟩, ?_, rfl⟩
          exact ⟨(⟨1, h1lt⟩, ⟨0, m_pos _⟩, ⟨0, m_pos _⟩), by simp only [f, pow_one, pow_zero, mul_one, one_mul]; rfl⟩
        · refine ⟨⟨bPerm (k + 1) (1, 0), bPerm_mem_G (k + 1) (1, 0)⟩, ?_, rfl⟩
          exact ⟨(⟨0, m_pos _⟩, ⟨1, h1lt⟩, ⟨0, m_pos _⟩), by simp only [f, pow_one, pow_zero, mul_one, one_mul]; rfl⟩
        · refine ⟨⟨bPerm (k + 1) (0, 1), bPerm_mem_G (k + 1) (0, 1)⟩, ?_, rfl⟩
          exact ⟨(⟨0, m_pos _⟩, ⟨0, m_pos _⟩, ⟨1, h1lt⟩), by simp only [f, pow_one, pow_zero, mul_one, one_mul]; rfl⟩
      rcases hsub g.2 with ⟨g', hg', heq⟩
      have : g' = g := Subtype.ext heq
      rwa [← this]
  have : Finite Q := Finite.of_surjective f hsurj
  exact finiteIndex_of_finite_quotient (ristZeroImg k)

/-! Level-n vertices, level-n stabilizers, and inductive rigid stabilizer theorem -/

def LevelVertex (k n : ℕ) : Type :=
  {v : Vertex (mShift k) // v.1.length = n}

instance finite_levelVertex : ∀ n k, Finite (LevelVertex k n) := by
  intro n
  induction n with
  | zero =>
    intro k
    have hsub : Subsingleton (LevelVertex k 0) := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ =>
      Subtype.ext (Subtype.ext (by
        rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]))⟩
    infer_instance
  | succ n ih =>
    intro k
    let e : LevelVertex k (n + 1) → Fin (m k) × LevelVertex (k + 1) n := fun ⟨v, hv⟩ =>
      have hne : v.1 ≠ [] := by intro h; simp [h] at hv
      (headFin v hne, ⟨tailVertex v hne, by
        cases hl : v.1 with
        | nil => exact (hne hl).elim
        | cons a rest => simp [tailVertex, hl] at hv ⊢; omega⟩)
    have hinj : Function.Injective e := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      have hne₁ : v₁.1 ≠ [] := by intro h; simp [h] at hv₁
      have hne₂ : v₂.1 ≠ [] := by intro h; simp [h] at hv₂
      have h1 : headFin v₁ hne₁ = headFin v₂ hne₂ := congrArg Prod.fst heq
      have h2 : tailVertex v₁ hne₁ = tailVertex v₂ hne₂ := congrArg (fun p => p.2.1) heq
      apply Subtype.ext
      dsimp only
      rw [← consVertex_head_tail v₁ hne₁, ← consVertex_head_tail v₂ hne₂, h1, h2]
    have := ih (k + 1)
    exact Finite.of_injective e hinj

def levelActHom (k n : ℕ) : G k →* Equiv.Perm (LevelVertex k n) where
  toFun g :=
    { toFun := fun v => ⟨g.1 v.1, by rw [(isTreeAut_of_mem_G g.2 v.1 v.1).1, v.2]⟩
      invFun := fun v => ⟨g.1⁻¹ v.1, by
        rw [(isTreeAut_inv (isTreeAut_of_mem_G g.2) v.1 v.1).1, v.2]⟩
      left_inv := fun v => Subtype.ext (perm_inv_apply g.1 v.1)
      right_inv := fun v => Subtype.ext (perm_apply_inv g.1 v.1) }
  map_one' := by ext v : 1; exact Subtype.ext (Equiv.Perm.one_apply v.1)
  map_mul' g₁ g₂ := by ext v : 1; rfl

def stabLevel (k n : ℕ) : Subgroup (G k) := (levelActHom k n).ker

instance stabLevel_finiteIndex (k n : ℕ) : (stabLevel k n).FiniteIndex :=
  finiteIndex_ker_of_finite (levelActHom k n)

lemma stabLevel_fixes {k n : ℕ} {g : G k} (hg : g ∈ stabLevel k n)
    (v : Vertex (mShift k)) (hv : v.1.length = n) : g.1 v = v := by
  have h := congrArg (fun p : Equiv.Perm (LevelVertex k n) => (p ⟨v, hv⟩).1) hg
  exact h

lemma exists_extension_of_le (k n : ℕ) (w : Vertex (mShift k)) (hle : w.1.length ≤ n) :
    ∃ v : Vertex (mShift k), v.1.length = n ∧ w.1 <+: v.1 := by
  refine ⟨⟨w.1 ++ List.replicate (n - w.1.length) 0, fun i hi => ?_⟩, ?_, List.prefix_append _ _⟩
  · by_cases hlt : i < w.1.length
    · rw [List.getElem_append_left hlt]
      exact w.2 i hlt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]
      exact m_pos _
  · simp [hle]

lemma stabLevel_fixes_le {k n : ℕ} {g : G k} (hg : g ∈ stabLevel k n)
    (w : Vertex (mShift k)) (hle : w.1.length ≤ n) : g.1 w = w := by
  rcases exists_extension_of_le k n w hle with ⟨v, hv, hpref⟩
  have hp' := (isTreeAut_of_mem_G g.2 w v).2.mp hpref
  rw [stabLevel_fixes hg v hv] at hp'
  have hlen : (g.1 w).1.length = w.1.length := (isTreeAut_of_mem_G g.2 w v).1
  apply Subtype.ext
  rcases hpref with ⟨t₁, ht₁⟩
  rcases hp' with ⟨t₂, ht₂⟩
  have htake1 : v.1.take w.1.length = w.1 := by
    rw [← ht₁, List.take_left]
  have htake2 : v.1.take (g.1 w).1.length = (g.1 w).1 := by
    rw [← ht₂, List.take_left]
  rw [hlen] at htake2
  rw [← htake2, htake1]

lemma stabLevel_succ_le (k n : ℕ) : stabLevel k (n + 1) ≤ stabLevel k n := by
  intro g hg
  ext ⟨v, hv⟩ : 1
  exact Subtype.ext (stabLevel_fixes_le hg v (by omega))

def sectionNFun (k n : ℕ) (g : Equiv.Perm (Vertex (mShift k))) (hg : IsTreeAut g)
    (hfix : ∀ v : Vertex (mShift k), v.1.length = n → g v = v)
    (v : Vertex (mShift k)) (hv : v.1.length = n) (u : Vertex (mShift (k + n))) :
    Vertex (mShift (k + n)) :=
  ⟨(g (appendVertex k n v hv u)).1.drop n, fun i hi => by
    have hlen : (g (appendVertex k n v hv u)).1.length = n + u.1.length := by
      rw [(hg (appendVertex k n v hv u) (appendVertex k n v hv u)).1]
      simp [appendVertex, hv]
    have hlt : n + i < (g (appendVertex k n v hv u)).1.length := by
      simp only [List.length_drop] at hi
      omega
    have hget := (g (appendVertex k n v hv u)).2 (n + i) hlt
    rw [List.getElem_drop]
    simp only [mShift] at hget ⊢
    have heq : i + (k + n) = n + i + k := by omega
    rw [heq]
    exact hget⟩

lemma appendVertex_sectionNFun (k n : ℕ) (g : Equiv.Perm (Vertex (mShift k))) (hg : IsTreeAut g)
    (hfix : ∀ v : Vertex (mShift k), v.1.length = n → g v = v)
    (v : Vertex (mShift k)) (hv : v.1.length = n) (u : Vertex (mShift (k + n))) :
    appendVertex k n v hv (sectionNFun k n g hg hfix v hv u) = g (appendVertex k n v hv u) := by
  apply Subtype.ext
  have hp : v.1 <+: (appendVertex k n v hv u).1 := List.prefix_append v.1 u.1
  have hp' := (hg v (appendVertex k n v hv u)).2.mp hp
  rw [hfix v hv] at hp'
  rcases hp' with ⟨t, ht⟩
  change v.1 ++ (g (appendVertex k n v hv u)).1.drop n = (g (appendVertex k n v hv u)).1
  rw [← ht, List.drop_left' hv]

def sectionAtN (k n : ℕ) (g : Equiv.Perm (Vertex (mShift k))) (hg : IsTreeAut g)
    (hfix : ∀ v : Vertex (mShift k), v.1.length = n → g v = v)
    (v : Vertex (mShift k)) (hv : v.1.length = n) :
    Equiv.Perm (Vertex (mShift (k + n))) :=
  let hfix_inv : ∀ w : Vertex (mShift k), w.1.length = n → g⁻¹ w = w := fun w hw =>
    g.symm_apply_eq.mpr (hfix w hw).symm
  { toFun := sectionNFun k n g hg hfix v hv
    invFun := sectionNFun k n g⁻¹ (isTreeAut_inv hg) hfix_inv v hv
    left_inv := fun u => by
      apply Subtype.ext
      have h1 := appendVertex_sectionNFun k n g⁻¹ (isTreeAut_inv hg) hfix_inv v hv
        (sectionNFun k n g hg hfix v hv u)
      rw [appendVertex_sectionNFun k n g hg hfix v hv u, perm_inv_apply] at h1
      have h2 := congrArg Subtype.val h1
      simp only [appendVertex, List.append_right_inj] at h2
      exact h2
    right_inv := fun u => by
      apply Subtype.ext
      have h1 := appendVertex_sectionNFun k n g hg hfix v hv
        (sectionNFun k n g⁻¹ (isTreeAut_inv hg) hfix_inv v hv u)
      rw [appendVertex_sectionNFun k n g⁻¹ (isTreeAut_inv hg) hfix_inv v hv u, perm_apply_inv] at h1
      have h2 := congrArg Subtype.val h1
      simp only [appendVertex, List.append_right_inj] at h2
      exact h2 }

lemma g_appendVertex (k n : ℕ) {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (hfix : ∀ v : Vertex (mShift k), v.1.length = n → g v = v)
    (v : Vertex (mShift k)) (hv : v.1.length = n) (u : Vertex (mShift (k + n))) :
    g (appendVertex k n v hv u) = appendVertex k n v hv (sectionAtN k n g hg hfix v hv u) :=
  (appendVertex_sectionNFun k n g hg hfix v hv u).symm

lemma sectionAtN_snoc (k n : ℕ) {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (hfix1 : ∀ v : Vertex (mShift k), v.1.length = n + 1 → g v = v)
    (hfix0 : ∀ v : Vertex (mShift k), v.1.length = n → g v = v)
    (hsecAut : ∀ v (hv : v.1.length = n), IsTreeAut (sectionAtN k n g hg hfix0 v hv))
    (v : Vertex (mShift k)) (hv : v.1.length = n) (i : Fin (m (k + n))) :
    sectionAtN k (n + 1) g hg hfix1 (snocVertex k n v hv i) (snocVertex_length k n v hv i) =
      sectionAt (sectionAtN k n g hg hfix0 v hv) (hsecAut v hv) i := by
  ext u : 1
  have h1 := g_appendVertex k (n + 1) hg hfix1 (snocVertex k n v hv i)
    (snocVertex_length k n v hv i) u
  rw [appendVertex_snoc, g_appendVertex k n hg hfix0 v hv (consVertex (k + n) i u),
    g_consVertex (hsecAut v hv) i u] at h1
  have hroot : rootPerm (hsecAut v hv) i = i := by
    have hs := hfix1 (snocVertex k n v hv i) (snocVertex_length k n v hv i)
    have hs2 : g (snocVertex k n v hv i) =
        appendVertex k n v hv (sectionAtN k n g hg hfix0 v hv (singletonVertex (k + n) i)) :=
      g_appendVertex k n hg hfix0 v hv (singletonVertex (k + n) i)
    rw [hs] at hs2
    have hval := congrArg Subtype.val hs2
    simp only [snocVertex, appendVertex, List.append_right_inj] at hval
    have hg1 := g_singletonVertex (hsecAut v hv) i
    have hval2 := congrArg Subtype.val hg1
    rw [← hval] at hval2
    simp only [singletonVertex, List.cons.injEq, and_true] at hval2
    exact Fin.ext hval2.symm
  rw [hroot, ← appendVertex_snoc] at h1
  have hval := congrArg Subtype.val h1
  simp only [appendVertex, List.append_right_inj] at hval
  exact Subtype.ext hval.symm

lemma isTreeAut_sectionAtN (k n : ℕ) {g : Equiv.Perm (Vertex (mShift k))} (hg : IsTreeAut g)
    (hfix : ∀ v : Vertex (mShift k), v.1.length = n → g v = v)
    (v : Vertex (mShift k)) (hv : v.1.length = n) :
    IsTreeAut (sectionAtN k n g hg hfix v hv) := by
  intro u₁ u₂
  have h := hg (appendVertex k n v hv u₁) (appendVertex k n v hv u₂)
  rw [g_appendVertex k n hg hfix v hv u₁, g_appendVertex k n hg hfix v hv u₂] at h
  simp only [appendVertex, List.length_append, Nat.add_left_cancel_iff,
    List.prefix_append_right_inj] at h
  exact h

lemma sectionAtN_mem_G :
    ∀ n k (g : stabLevel k n) (v : Vertex (mShift k)) (hv : v.1.length = n),
      sectionAtN k n g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v hv ∈ G (k + n) := by
  intro n
  induction n with
  | zero =>
    intro k g v hv
    have heq : sectionAtN k 0 g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v hv =
        g.1.1 := by
      ext u : 1
      have h := g_appendVertex k 0 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v hv u
      have hv0 : v.1 = [] := List.eq_nil_of_length_eq_zero hv
      have hval := congrArg Subtype.val h
      simp only [appendVertex, hv0, List.nil_append] at hval
      exact Subtype.ext hval.symm
    rw [heq]
    exact g.1.2
  | succ n ih =>
    intro k g v hv
    have hprev : g.1 ∈ stabLevel k n := stabLevel_succ_le k n g.2
    let vp : Vertex (mShift k) := ⟨v.1.take n, fun i hi => by
      have hlt : i < v.1.length := by
        simp only [List.length_take] at hi
        omega
      rw [List.getElem_take]
      exact v.2 i hlt⟩
    have hvp : vp.1.length = n := by simp [vp, hv]
    let ilast : Fin (m (k + n)) := ⟨v.1[n]'(by omega), by
      have h := v.2 n (by omega)
      simp only [mShift] at h
      have heq : n + k = k + n := by omega
      rwa [heq] at h⟩
    have hv_eq : v = snocVertex k n vp hvp ilast := by
      apply Subtype.ext
      simp only [snocVertex, appendVertex, singletonVertex, vp, ilast]
      have hdrop : v.1.drop n = [v.1[n]'(by omega)] := by
        have hlen : (v.1.drop n).length = 1 := by simp [hv]
        cases hd : v.1.drop n with
        | nil => simp [hd] at hlen
        | cons a rest =>
          have hrest : rest = [] := by simpa [hd] using hlen
          subst hrest
          have ha : a = v.1[n]'(by omega) := by
            have := congrArg (fun l => l[0]?) hd
            simp [hv] at this
            exact this.symm
          rw [ha]
      rw [← hdrop, List.take_append_drop]
    have hsec_eq : sectionAtN k (n + 1) g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v hv =
        sectionAtN k (n + 1) g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2)
          (snocVertex k n vp hvp ilast) (snocVertex_length k n vp hvp ilast) := by
      have hgen : ∀ (v₁ v₂ : Vertex (mShift k)) (hv₁ : v₁.1.length = n + 1)
          (hv₂ : v₂.1.length = n + 1), v₁ = v₂ →
          sectionAtN k (n + 1) g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v₁ hv₁ =
          sectionAtN k (n + 1) g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v₂ hv₂ := by
        rintro _ _ _ _ rfl; rfl
      exact hgen v (snocVertex k n vp hvp ilast) hv (snocVertex_length k n vp hvp ilast) hv_eq
    rw [hsec_eq, sectionAtN_snoc k n (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2)
      (stabLevel_fixes hprev) (fun w hw => isTreeAut_sectionAtN k n _ _ w hw) vp hvp ilast]
    have hmem : sectionAtN k n g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes hprev) vp hvp ∈
        G (k + n) := ih k ⟨g.1, hprev⟩ vp hvp
    rw [sectionAt_proof_irrel _ (isTreeAut_of_mem_G hmem) rfl]
    exact sectionAt_mem_G hmem ilast

def sectionNHom (k n : ℕ) : stabLevel k n →* (LevelVertex k n → G (k + n)) where
  toFun g v := ⟨sectionAtN k n g.1.1 (isTreeAut_of_mem_G g.1.2) (stabLevel_fixes g.2) v.1 v.2,
    sectionAtN_mem_G n k g v.1 v.2⟩
  map_one' := by
    funext v
    apply Subtype.ext
    ext u : 1
    have h := g_appendVertex k n (isTreeAut_of_mem_G (1 : G k).2)
      (stabLevel_fixes (1 : stabLevel k n).2) v.1 v.2 u
    have hval := congrArg Subtype.val h
    change (appendVertex k n v.1 v.2 u).1 =
      (appendVertex k n v.1 v.2 (sectionAtN k n (1 : G k).1 (isTreeAut_of_mem_G (1 : G k).2)
        (stabLevel_fixes (1 : stabLevel k n).2) v.1 v.2 u)).1 at hval
    simp only [appendVertex, List.append_right_inj] at hval
    exact Subtype.ext hval.symm
  map_mul' g₁ g₂ := by
    funext v
    apply Subtype.ext
    ext u : 1
    have h := g_appendVertex k n (isTreeAut_of_mem_G (g₁.1 * g₂.1).2)
      (stabLevel_fixes (g₁ * g₂).2) v.1 v.2 u
    have h2 : (g₁.1 * g₂.1).1 (appendVertex k n v.1 v.2 u) =
        appendVertex k n v.1 v.2
          (sectionAtN k n g₁.1.1 (isTreeAut_of_mem_G g₁.1.2) (stabLevel_fixes g₁.2) v.1 v.2
            (sectionAtN k n g₂.1.1 (isTreeAut_of_mem_G g₂.1.2) (stabLevel_fixes g₂.2) v.1 v.2 u)) := by
      change g₁.1.1 (g₂.1.1 (appendVertex k n v.1 v.2 u)) = _
      rw [g_appendVertex k n (isTreeAut_of_mem_G g₂.1.2) (stabLevel_fixes g₂.2) v.1 v.2 u,
        g_appendVertex k n (isTreeAut_of_mem_G g₁.1.2) (stabLevel_fixes g₁.2) v.1 v.2 _]
    rw [h2] at h
    have hval := congrArg Subtype.val h
    simp only [appendVertex, List.append_right_inj] at hval
    exact Subtype.ext hval.symm

def SupportedOn {k n : ℕ} (v : Vertex (mShift k)) (hv : v.1.length = n)
    (g : G k) (h : G (k + n)) : Prop :=
  (∀ w : Vertex (mShift k), ¬ v.1 <+: w.1 → g.1 w = w) ∧
  (∀ u : Vertex (mShift (k + n)), g.1 (appendVertex k n v hv u) = appendVertex k n v hv (h.1 u))

noncomputable def embedRistZero (k : ℕ) : ristZeroImg k →* G k where
  toFun h := (Classical.choose h.2).1
  map_one' := by
    apply Subtype.ext
    set g := Classical.choose (1 : ristZeroImg k).2
    have hg := Classical.choose_spec (1 : ristZeroImg k).2
    apply eq_of_rootPerm_and_sectionAt (isTreeAut_of_mem_G g.1.2) isTreeAut_one
    · rw [rootPerm_one]; exact g.2
    · intro i
      rw [sectionAt_one]
      by_cases hi : i = ⟨0, m_pos k⟩
      · subst hi
        exact congrArg Subtype.val hg.1
      · exact congrArg Subtype.val (hg.2 i hi)
  map_mul' h₁ h₂ := by
    apply Subtype.ext
    set g₁ := Classical.choose h₁.2
    set g₂ := Classical.choose h₂.2
    set g₁₂ := Classical.choose (h₁ * h₂).2
    have hg₁ := Classical.choose_spec h₁.2
    have hg₂ := Classical.choose_spec h₂.2
    have hg₁₂ := Classical.choose_spec (h₁ * h₂).2
    apply eq_of_rootPerm_and_sectionAt (isTreeAut_of_mem_G g₁₂.1.2)
      (isTreeAut_mul (isTreeAut_of_mem_G g₁.1.2) (isTreeAut_of_mem_G g₂.1.2))
    · rw [rootPerm_mul (isTreeAut_of_mem_G g₁.1.2) (isTreeAut_of_mem_G g₂.1.2)]
      have r1 : rootPerm (isTreeAut_of_mem_G g₁.1.2) = 1 := g₁.2
      have r2 : rootPerm (isTreeAut_of_mem_G g₂.1.2) = 1 := g₂.2
      have r12 : rootPerm (isTreeAut_of_mem_G g₁₂.1.2) = 1 := g₁₂.2
      rw [r1, r2, r12, mul_one]
    · intro i
      rw [sectionAt_mul (isTreeAut_of_mem_G g₁.1.2) (isTreeAut_of_mem_G g₂.1.2)]
      have r2 : rootPerm (isTreeAut_of_mem_G g₂.1.2) = 1 := g₂.2
      rw [r2, Equiv.Perm.one_apply]
      by_cases hi : i = ⟨0, m_pos k⟩
      · subst hi
        have e1 : sectionAt g₁.1.1 (isTreeAut_of_mem_G g₁.1.2) ⟨0, m_pos k⟩ = h₁.1.1 :=
          congrArg Subtype.val hg₁.1
        have e2 : sectionAt g₂.1.1 (isTreeAut_of_mem_G g₂.1.2) ⟨0, m_pos k⟩ = h₂.1.1 :=
          congrArg Subtype.val hg₂.1
        have e12 : sectionAt g₁₂.1.1 (isTreeAut_of_mem_G g₁₂.1.2) ⟨0, m_pos k⟩ = (h₁ * h₂).1.1 :=
          congrArg Subtype.val hg₁₂.1
        rw [e1, e2, e12]
        rfl
      · have e1 : sectionAt g₁.1.1 (isTreeAut_of_mem_G g₁.1.2) i = 1 :=
          congrArg Subtype.val (hg₁.2 i hi)
        have e2 : sectionAt g₂.1.1 (isTreeAut_of_mem_G g₂.1.2) i = 1 :=
          congrArg Subtype.val (hg₂.2 i hi)
        have e12 : sectionAt g₁₂.1.1 (isTreeAut_of_mem_G g₁₂.1.2) i = 1 :=
          congrArg Subtype.val (hg₁₂.2 i hi)
        rw [e1, e2, e12, mul_one]

noncomputable def embedRistAt (k : ℕ) (i : Fin (m k)) : ristZeroImg k →* G k where
  toFun h :=
    (⟨aPerm k (i.1 : ZMod (m k)), aPerm_mem_G k _⟩ : G k) *
      embedRistZero k h *
      (⟨aPerm k (i.1 : ZMod (m k)), aPerm_mem_G k _⟩ : G k)⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; group

lemma embedRistAt_spec (k : ℕ) (i : Fin (m k)) (h : ristZeroImg k) :
    rootPerm (isTreeAut_of_mem_G (embedRistAt k i h).2) = 1 ∧
    sectionAt (embedRistAt k i h).1 (isTreeAut_of_mem_G (embedRistAt k i h).2) i = h.1.1 ∧
    ∀ j : Fin (m k), j ≠ i →
      sectionAt (embedRistAt k i h).1 (isTreeAut_of_mem_G (embedRistAt k i h).2) j = 1 := by
  let r : ZMod (m k) := (i.1 : ZMod (m k))
  set g₀ := Classical.choose h.2
  have hg₀ := Classical.choose_spec h.2
  have h12 := isTreeAut_mul (isTreeAut_aPerm k r) (isTreeAut_of_mem_G g₀.1.2)
  have htr := isTreeAut_mul h12 (isTreeAut_aPerm k (-r))
  have heq_val : (embedRistAt k i h).1 = aPerm k r * g₀.1.1 * aPerm k (-r) := by
    change aPerm k r * g₀.1.1 * (aPerm k r)⁻¹ = _
    rw [aPerm_inv]
  have hroot : rootPerm (isTreeAut_of_mem_G (embedRistAt k i h).2) = 1 := by
    have hg0_root : rootPerm (isTreeAut_of_mem_G g₀.1.2) = 1 := g₀.2
    rw [rootPerm_proof_irrel (isTreeAut_of_mem_G (embedRistAt k i h).2) htr heq_val,
      rootPerm_mul h12 (isTreeAut_aPerm k (-r)),
      rootPerm_mul (isTreeAut_aPerm k r) (isTreeAut_of_mem_G g₀.1.2),
      rootPerm_aPerm, rootPerm_aPerm, hg0_root, mul_one, shiftPerm_add, add_neg_cancel, shiftPerm_zero]
  have hsec : ∀ j : Fin (m k),
      sectionAt (embedRistAt k i h).1 (isTreeAut_of_mem_G (embedRistAt k i h).2) j =
        sectionAt g₀.1.1 (isTreeAut_of_mem_G g₀.1.2) (shiftPerm k (-r) j) := by
    intro j
    rw [sectionAt_proof_irrel (isTreeAut_of_mem_G (embedRistAt k i h).2) htr heq_val,
      sectionAt_mul h12 (isTreeAut_aPerm k (-r)),
      sectionAt_mul (isTreeAut_aPerm k r) (isTreeAut_of_mem_G g₀.1.2),
      rootPerm_aPerm, sectionAt_aPerm, sectionAt_aPerm, one_mul, mul_one]
  have hshift_i : shiftPerm k (-r) i = ⟨0, m_pos k⟩ := by
    apply Fin.ext
    simp only [shiftPerm, Equiv.coe_fn_mk, shiftFin]
    have hcast : ((i.1 + (-r).val : ℕ) : ZMod (m k)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      simp [r]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  refine ⟨hroot, ?_, ?_⟩
  · rw [hsec i, hshift_i]
    exact congrArg Subtype.val hg₀.1
  · intro j hj
    rw [hsec j]
    have hne : shiftPerm k (-r) j ≠ ⟨0, m_pos k⟩ := by
      intro heq
      rw [← hshift_i] at heq
      exact hj ((shiftPerm k (-r)).injective heq)
    exact congrArg Subtype.val (hg₀.2 _ hne)

lemma exists_finiteIndex_rist :
    ∀ n k, ∃ L : Subgroup (G (k + n)), L.FiniteIndex ∧
      ∀ (v : Vertex (mShift k)) (hv : v.1.length = n) (h : G (k + n)),
        h ∈ L → ∃ g : G k, SupportedOn v hv g h := by
  intro n
  induction n with
  | zero =>
    intro k
    refine ⟨⊤, ?_, ?_⟩
    · have : Subsingleton (G k ⧸ (⊤ : Subgroup (G k))) :=
        ⟨fun q₁ q₂ => by
          induction q₁ using QuotientGroup.induction_on with
          | H x =>
            induction q₂ using QuotientGroup.induction_on with
            | H y => exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
      exact finiteIndex_of_finite_quotient ⊤
    · intro v hv h _
      have hv0 : v.1 = [] := List.eq_nil_of_length_eq_zero hv
      refine ⟨h, ?_, ?_⟩
      · intro w hw
        exfalso
        apply hw
        rw [hv0]
        exact List.nil_prefix
      · intro u
        have happ : appendVertex k 0 v hv u = u := Subtype.ext (by simp [appendVertex, hv0])
        rw [happ]
        apply Subtype.ext
        simp [appendVertex, hv0]
  | succ n ih =>
    intro k
    rcases ih k with ⟨L, hLfin, hLsup⟩
    have : L.FiniteIndex := hLfin
    let M : Subgroup (ristZeroImg (k + n)) :=
      ⨅ i : Fin (m (k + n)), L.comap (embedRistAt (k + n) i)
    have : ∀ i : Fin (m (k + n)), (L.comap (embedRistAt (k + n) i)).FiniteIndex :=
      fun i => finiteIndex_comap_aux (embedRistAt (k + n) i) L
    have hMfin : M.FiniteIndex := finiteIndex_iInf_aux _
    let Lnext : Subgroup (G (k + (n + 1))) := M.map (ristZeroImg (k + n)).subtype
    have hLnext_fin : Lnext.FiniteIndex := finiteIndex_map_subtype_aux (ristZeroImg (k + n)) M
    refine ⟨Lnext, hLnext_fin, ?_⟩
    intro v hv h hhL
    rcases hhL with ⟨h', hh'M, rfl⟩
    let vp : Vertex (mShift k) := ⟨v.1.take n, fun i hi => by
      have hlt : i < v.1.length := by
        simp only [List.length_take] at hi
        omega
      rw [List.getElem_take]
      exact v.2 i hlt⟩
    have hvp : vp.1.length = n := by simp [vp, hv]
    let ilast : Fin (m (k + n)) := ⟨v.1[n]'(by omega), by
      have h2 := v.2 n (by omega)
      simp only [mShift] at h2
      have heq : n + k = k + n := by omega
      rwa [heq] at h2⟩
    have hv_eq : v = snocVertex k n vp hvp ilast := by
      apply Subtype.ext
      simp only [snocVertex, appendVertex, singletonVertex, vp, ilast]
      have hdrop : v.1.drop n = [v.1[n]'(by omega)] := by
        have hlen : (v.1.drop n).length = 1 := by simp [hv]
        cases hd : v.1.drop n with
        | nil => simp [hd] at hlen
        | cons a rest =>
          have hrest : rest = [] := by simpa [hd] using hlen
          subst hrest
          have ha : a = v.1[n]'(by omega) := by
            have := congrArg (fun l => l[0]?) hd
            simp [hv] at this
            exact this.symm
          rw [ha]
      rw [← hdrop, List.take_append_drop]
    have hemb_mem : embedRistAt (k + n) ilast h' ∈ L := by
      have := Subgroup.mem_iInf.mp hh'M ilast
      exact this
    rcases hLsup vp hvp (embedRistAt (k + n) ilast h') hemb_mem with ⟨g, hg_out, hg_in⟩
    rcases embedRistAt_spec (k + n) ilast h' with ⟨hroot, hsec_i, hsec_o⟩
    refine ⟨g, ?_, ?_⟩
    · intro w hnw
      by_cases hvp_pref : vp.1 <+: w.1
      · rcases hvp_pref with ⟨rest, hrest⟩
        have hw_eq : w = appendVertex k n vp hvp ⟨rest, fun j hj => by
            have hlt : n + j < w.1.length := by rw [← hrest]; simp [hvp]; omega
            have hw2 := w.2 (n + j) hlt
            simp only [← hrest, List.getElem_append_right (by omega : vp.1.length ≤ n + j),
              hvp, Nat.add_sub_cancel_left] at hw2
            simp only [mShift] at hw2 ⊢
            have heq : j + (k + n) = n + j + k := by omega
            rwa [heq]⟩ := by
          apply Subtype.ext
          simp [appendVertex, hrest]
        set u : Vertex (mShift (k + n)) := ⟨rest, _⟩
        rw [hw_eq, hg_in u]
        cases hru : u.1 with
        | nil =>
          have hemb_nil : (embedRistAt (k + n) ilast h').1 u = u := by
            apply Subtype.ext
            have hlen := (isTreeAut_of_mem_G (embedRistAt (k + n) ilast h').2 u u).1
            rw [hru, List.length_nil] at hlen
            rw [hru, List.eq_nil_of_length_eq_zero hlen]
          rw [hemb_nil]
        | cons a tail =>
          have hune : u.1 ≠ [] := by simp [hru]
          have hne_i : headFin u hune ≠ ilast := by
            intro heq
            apply hnw
            rw [hv_eq, hw_eq]
            refine ⟨tail, ?_⟩
            have ha : a = ilast.1 := by
              have h1 := headFin_val_eq_of_eq_cons hune hru
              have h2 := congrArg Fin.val heq
              omega
            simp [snocVertex, appendVertex, singletonVertex, hru, ha]
          have hemb_fix : (embedRistAt (k + n) ilast h').1 u = u := by
            rw [← consVertex_head_tail u hune,
              g_consVertex (isTreeAut_of_mem_G (embedRistAt (k + n) ilast h').2),
              hroot, Equiv.Perm.one_apply, hsec_o (headFin u hune) hne_i, Equiv.Perm.one_apply]
          rw [hemb_fix]
      · exact hg_out w hvp_pref
    · intro u
      have happ_eq : appendVertex k (n + 1) v hv u =
          appendVertex k (n + 1) (snocVertex k n vp hvp ilast) (snocVertex_length k n vp hvp ilast) u := by
        apply Subtype.ext
        simp [appendVertex, hv_eq]
      have happ_eq2 : appendVertex k (n + 1) v hv (((ristZeroImg (k + n)).subtype h').1 u) =
          appendVertex k (n + 1) (snocVertex k n vp hvp ilast) (snocVertex_length k n vp hvp ilast)
            (((ristZeroImg (k + n)).subtype h').1 u) := by
        apply Subtype.ext
        simp [appendVertex, hv_eq]
      rw [happ_eq, happ_eq2, appendVertex_snoc, hg_in (consVertex (k + n) ilast u),
        g_consVertex (isTreeAut_of_mem_G (embedRistAt (k + n) ilast h').2),
        hroot, Equiv.Perm.one_apply, hsec_i, ← appendVertex_snoc]
      rfl

lemma rigidLevelStabilizer_finiteIndex (k n : ℕ) :
    ((rigidLevelStabilizer (G k) n).subgroupOf (G k)).FiniteIndex := by
  rcases exists_finiteIndex_rist n k with ⟨L, hLfin, hLsup⟩
  have : L.FiniteIndex := hLfin
  let P : Subgroup (LevelVertex k n → G (k + n)) := Subgroup.pi Set.univ (fun _ => L)
  have : P.FiniteIndex := finiteIndex_pi_aux L
  let Q : Subgroup (stabLevel k n) := P.comap (sectionNHom k n)
  have : Q.FiniteIndex := finiteIndex_comap_aux (sectionNHom k n) P
  let R : Subgroup (G k) := Q.map (stabLevel k n).subtype
  have : R.FiniteIndex := finiteIndex_map_subtype_aux (stabLevel k n) Q
  refine finiteIndex_of_le_aux (K₁ := R) ?_
  rintro g ⟨⟨g', hg'stab⟩, hg'Q, rfl⟩
  change g'.1 ∈ rigidLevelStabilizer (G k) n
  have hmemL : ∀ v : LevelVertex k n, sectionNHom k n ⟨g', hg'stab⟩ v ∈ L :=
    fun v => hg'Q v (Set.mem_univ v)
  have hgen : ∀ v : LevelVertex k n, ∃ gv : G k,
      SupportedOn v.1 v.2 gv (sectionNHom k n ⟨g', hg'stab⟩ v) :=
    fun v => hLsup v.1 v.2 (sectionNHom k n ⟨g', hg'stab⟩ v) (hmemL v)
  choose gv hgv_out hgv_in using hgen
  haveI : Fintype (LevelVertex k n) := Fintype.ofFinite (LevelVertex k n)
  let verts : List (LevelVertex k n) := (Finset.univ : Finset (LevelVertex k n)).toList
  have hverts_nodup : verts.Nodup := Finset.nodup_toList _
  have hverts_mem : ∀ v : LevelVertex k n, v ∈ verts := fun v =>
    (Finset.mem_toList).mpr (Finset.mem_univ v)
  have hprod_mem : ∀ l : List (LevelVertex k n),
      (l.map (fun v => (gv v).1)).prod ∈ rigidLevelStabilizer (G k) n := by
    intro l
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons]
      refine Subgroup.mul_mem _ ?_ ih
      exact Subgroup.subset_closure ⟨(gv v).2, v.1, v.2, hgv_out v⟩
  have hprod_eq : (verts.map (fun v => (gv v).1)).prod = g'.1 := by
    have hact_le : ∀ (l : List (LevelVertex k n)) (w : Vertex (mShift k)),
        w.1.length < n → (l.map (fun v => (gv v).1)).prod w = w := by
      intro l w hlt
      induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply, ih]
        apply hgv_out v w
        intro hp
        have := hp.length_le
        rw [v.2] at this
        omega
    have hact_out : ∀ (l : List (LevelVertex k n)) (v₀ : LevelVertex k n)
        (u : Vertex (mShift (k + n))), v₀ ∉ l →
        (l.map (fun v => (gv v).1)).prod (appendVertex k n v₀.1 v₀.2 u) =
          appendVertex k n v₀.1 v₀.2 u := by
      intro l v₀ u hnot
      induction l with
      | nil => simp
      | cons v vs ih =>
        have hne : v ≠ v₀ := fun h => hnot (by simp [h])
        have hnot' : v₀ ∉ vs := fun h => hnot (List.mem_cons_of_mem v h)
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
          ih hnot']
        apply hgv_out v
        intro hp
        have htake : (appendVertex k n v₀.1 v₀.2 u).1.take n = v₀.1.1 := by
          simp [appendVertex, List.take_left' v₀.2]
        have htake2 : (appendVertex k n v₀.1 v₀.2 u).1.take n = v.1.1 := by
          rcases hp with ⟨t, ht⟩
          rw [← ht, List.take_left' v.2]
        exact hne (Subtype.ext (Subtype.ext (htake2.symm.trans htake)))
    have hact_in : ∀ (l : List (LevelVertex k n)), l.Nodup →
        ∀ (v₀ : LevelVertex k n) (u : Vertex (mShift (k + n))), v₀ ∈ l →
        (l.map (fun v => (gv v).1)).prod (appendVertex k n v₀.1 v₀.2 u) =
          appendVertex k n v₀.1 v₀.2 ((sectionNHom k n ⟨g', hg'stab⟩ v₀).1 u) := by
      intro l hl
      induction l with
      | nil => intro _ _ h; simp at h
      | cons v vs ih =>
        rw [List.nodup_cons] at hl
        intro v₀ u hv₀
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
        rcases List.mem_cons.mp hv₀ with rfl | hmem
        · rw [hact_out vs v₀ u hl.1, hgv_in v₀ u]
        · rw [ih hl.2 v₀ u hmem]
          apply hgv_out v
          intro hp
          have htake : (appendVertex k n v₀.1 v₀.2 ((sectionNHom k n ⟨g', hg'stab⟩ v₀).1 u)).1.take n = v₀.1.1 := by
            simp [appendVertex, List.take_left' v₀.2]
          have htake2 : (appendVertex k n v₀.1 v₀.2 ((sectionNHom k n ⟨g', hg'stab⟩ v₀).1 u)).1.take n = v.1.1 := by
            rcases hp with ⟨t, ht⟩
            rw [← ht, List.take_left' v.2]
          have heq : v = v₀ := Subtype.ext (Subtype.ext (htake2.symm.trans htake))
          exact hl.1 (heq ▸ hmem)
    ext w : 1
    by_cases hlt : w.1.length < n
    · rw [hact_le verts w hlt, stabLevel_fixes_le hg'stab w (le_of_lt hlt)]
    · have hge : n ≤ w.1.length := Nat.le_of_not_lt hlt
      let v₀ : LevelVertex k n := ⟨⟨w.1.take n, fun i hi => by
          have hi' : i < w.1.length := by simp only [List.length_take] at hi; omega
          rw [List.getElem_take]
          exact w.2 i hi'⟩, by simp [hge]⟩
      let u : Vertex (mShift (k + n)) := ⟨w.1.drop n, fun i hi => by
          have hi' : n + i < w.1.length := by simp only [List.length_drop] at hi; omega
          rw [List.getElem_drop]
          have hw2 := w.2 (n + i) hi'
          simp only [mShift] at hw2 ⊢
          have heq : i + (k + n) = n + i + k := by omega
          rwa [heq]⟩
      have hw_eq : w = appendVertex k n v₀.1 v₀.2 u := by
        apply Subtype.ext
        simp [appendVertex, v₀, u, List.take_append_drop]
      rw [hw_eq, hact_in verts hverts_nodup v₀ u (hverts_mem v₀),
        g_appendVertex k n (isTreeAut_of_mem_G g'.2) (stabLevel_fixes hg'stab) v₀.1 v₀.2 u]
      rfl
  rw [← hprod_eq]
  exact hprod_mem verts

lemma isBranchGroup_G0 : IsBranchGroup (G 0) := by
  refine ⟨fun g hg => isTreeAut_of_mem_G hg, ?_, ?_⟩
  · intro u v hlen
    exact level_transitive_aux u.1.length 0 u v rfl hlen.symm
  · intro n
    have hfin := rigidLevelStabilizer_finiteIndex 0 n
    exact hfin.index_ne_zero

/-! ### Section 6: Generating set S and super-polynomial growth -/

noncomputable def S0 : Finset (G 0) :=
  letI := Classical.decEq (G 0)
  {(⟨aPerm 0 1, aPerm_one_mem_G 0⟩ : G 0),
   (⟨bPerm 0 (1, 0), bPerm_e1_mem_G 0⟩ : G 0),
   (⟨bPerm 0 (0, 1), bPerm_e2_mem_G 0⟩ : G 0)}

lemma mem_S0 (x : G 0) :
    x ∈ S0 ↔ x = ⟨aPerm 0 1, aPerm_one_mem_G 0⟩ ∨
      x = ⟨bPerm 0 (1, 0), bPerm_e1_mem_G 0⟩ ∨
      x = ⟨bPerm 0 (0, 1), bPerm_e2_mem_G 0⟩ := by
  classical
  simp [S0]

lemma closure_S0 : Subgroup.closure (S0 : Set (G 0)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hsub : G 0 ≤ (Subgroup.closure (S0 : Set (G 0))).map (G 0).subtype := by
    dsimp only [G]
    rw [Subgroup.closure_le]
    intro x hx
    simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨aPerm 0 1, aPerm_one_mem_G 0⟩,
        Subgroup.subset_closure ((mem_S0 _).mpr (Or.inl rfl)), rfl⟩
    · exact ⟨⟨bPerm 0 (1, 0), bPerm_e1_mem_G 0⟩,
        Subgroup.subset_closure ((mem_S0 _).mpr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨⟨bPerm 0 (0, 1), bPerm_e2_mem_G 0⟩,
        Subgroup.subset_closure ((mem_S0 _).mpr (Or.inr (Or.inr rfl))), rfl⟩
  rcases hsub g.2 with ⟨g', hg', heq⟩
  have : g' = g := Subtype.ext heq
  rwa [← this]

lemma wordBall_finite {H : Type*} [Group H] (S : Finset H) (r : ℕ) :
    (wordBall (S : Set H) r).Finite := by
  classical
  let A : Finset H := S ∪ S.image Inv.inv
  let Lists : Type _ := Σ k : Fin (r + 1), Fin k.1 → A
  have : Finite Lists := inferInstance
  let eval : Lists → H := fun ⟨k, f⟩ => ((List.finRange k.1).map (fun i => (f i).1)).prod
  have hsub : wordBall (S : Set H) r ⊆ Set.range eval := by
    rintro g ⟨l, hlen, hl, rfl⟩
    have hmemA : ∀ x ∈ l, x ∈ A := by
      intro x hx
      rcases hl x hx with h | h
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x⁻¹, h, inv_inv x⟩)
    let k : Fin (r + 1) := ⟨l.length, Nat.lt_succ_of_le hlen⟩
    let f : Fin k.1 → A := fun i => ⟨l[i.1]'i.2, hmemA _ (List.getElem_mem i.2)⟩
    refine ⟨⟨k, f⟩, ?_⟩
    simp only [eval]
    congr 1
    apply List.ext_getElem
    · simp [k]
    · intro i h₁ h₂
      simp [f]
  exact (Set.finite_range eval).subset hsub

lemma exists_mem_wordBall_of_closure_top {H : Type*} [Group H] (S : Set H)
    (hS : Subgroup.closure S = ⊤) (g : H) : ∃ r : ℕ, g ∈ wordBall S r := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro x hx
    exact ⟨1, [x], le_rfl, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact Or.inl hx, by simp⟩
  · exact ⟨0, [], le_rfl, fun _ h => by simp at h, rfl⟩
  · rintro x y _ _ ⟨rx, lx, hlx, hmx, rfl⟩ ⟨ry, ly, hly, hmy, rfl⟩
    refine ⟨rx + ry, lx ++ ly, by simp; omega, fun z hz => ?_, by simp⟩
    rcases List.mem_append.mp hz with h | h
    · exact hmx z h
    · exact hmy z h
  · rintro x _ ⟨rx, lx, hlx, hmx, rfl⟩
    refine ⟨rx, (lx.map Inv.inv).reverse, by simp [hlx], fun z hz => ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_map] at hz
      rcases hz with ⟨y, hy, rfl⟩
      rcases hmx y hy with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl h
    · have hrev : ∀ l : List H, (l.map Inv.inv).reverse.prod = l.prod⁻¹ := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ih => simp [mul_inv_rev, ih]
      exact hrev lx

lemma wordBall_mono {H : Type*} [Group H] (S : Set H) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    wordBall S r₁ ⊆ wordBall S r₂ := by
  rintro g ⟨l, hl, hmem, rfl⟩
  exact ⟨l, le_trans hl h, hmem, rfl⟩

lemma wordBall_mul {H : Type*} [Group H] (S : Set H) {r₁ r₂ : ℕ} {x y : H}
    (hx : x ∈ wordBall S r₁) (hy : y ∈ wordBall S r₂) :
    x * y ∈ wordBall S (r₁ + r₂) := by
  rcases hx with ⟨lx, hlx, hmx, rfl⟩
  rcases hy with ⟨ly, hly, hmy, rfl⟩
  refine ⟨lx ++ ly, by simp; omega, fun z hz => ?_, by simp⟩
  rcases List.mem_append.mp hz with h | h
  · exact hmx z h
  · exact hmy z h

lemma wordBall_pow {H : Type*} [Group H] (S : Set H) {r : ℕ} {x : H}
    (hx : x ∈ wordBall S r) (e : ℕ) : x ^ e ∈ wordBall S (e * r) := by
  induction e with
  | zero => exact ⟨[], by simp, fun _ h => by simp at h, by simp⟩
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact wordBall_mul S ih hx

lemma not_poly_growth_S0 :
    ∀ d : ℕ, ¬ ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → ((wordBall (S0 : Set (G 0)) r).ncard : ℝ) ≤ C * (r : ℝ) ^ d := by
  intro d ⟨C, hC⟩
  let n : ℕ := d + 1
  rcases exists_finiteIndex_rist n 0 with ⟨L, hLfin, hLsup⟩
  have : Finite (G (0 + n) ⧸ L) := finite_quotient_of_finiteIndex L
  let b1 : G (0 + n) := ⟨bPerm (0 + n) (1, 0), bPerm_e1_mem_G (0 + n)⟩
  have hcol : ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧
      (QuotientGroup.mk (b1 ^ t₁) : G (0 + n) ⧸ L) = QuotientGroup.mk (b1 ^ t₂) := by
    have hni : ¬ Function.Injective (fun t : ℕ => (QuotientGroup.mk (b1 ^ t) : G (0 + n) ⧸ L)) := by
      intro hinj
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    unfold Function.Injective at hni
    push Not at hni
    rcases hni with ⟨t₁, t₂, heq, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact ⟨t₂, t₁, hgt, heq.symm⟩
  rcases hcol with ⟨t₁, t₂, hlt, hqeq⟩
  let c : ℕ := t₂ - t₁
  have hc_pos : 0 < c := Nat.sub_pos_of_lt hlt
  have hb1c_mem : b1 ^ c ∈ L := by
    have hmem : (b1 ^ t₁)⁻¹ * (b1 ^ t₂) ∈ L := QuotientGroup.eq.mp hqeq
    have heq : (b1 ^ t₁)⁻¹ * (b1 ^ t₂) = b1 ^ c := by
      have : t₂ = t₁ + c := (Nat.add_sub_cancel' (le_of_lt hlt)).symm
      rw [this, pow_add]
      group
    rwa [heq] at hmem
  let h0 : G (0 + n) := b1 ^ c
  have hphi_h0 : phiX (0 + n) h0 = (c : ℤ) := by
    have hval : h0 = ⟨bPerm (0 + n) ((c : ℤ), 0), bPerm_mem_G (0 + n) _⟩ := by
      apply Subtype.ext
      change (bPerm (0 + n) (1, 0)) ^ c = bPerm (0 + n) ((c : ℤ), 0)
      have := bPerm_zpow (0 + n) (1, 0) (c : ℤ)
      rw [zpow_natCast] at this
      rw [this]
      congr 1
      ext <;> simp
    rw [hval, phiX_bPerm]
  -- Define n distinct vertices v_j of length n = d + 1
  let vj : Fin n → LevelVertex 0 n := fun j =>
    ⟨⟨List.ofFn (fun i : Fin n => if i = j then 1 else 0), fun i hi => by
      simp only [List.length_ofFn] at hi
      rw [List.getElem_ofFn]
      have hm := mShift_ge_three 0 i
      split_ifs <;> omega⟩, by simp [n]⟩
  have hvj_inj : Function.Injective vj := by
    intro j₁ j₂ heq
    have h1 := congrArg (fun v : LevelVertex 0 n => v.1.1[j₁.1]'(by simp [v.2])) heq
    simp only [vj, List.getElem_ofFn] at h1
    by_contra hne
    have hne' : j₁ ≠ j₂ := hne
    simp [hne'] at h1
  have hgen : ∀ j : Fin n, ∃ gj : G 0, SupportedOn (vj j).1 (vj j).2 gj h0 :=
    fun j => hLsup (vj j).1 (vj j).2 h0 hb1c_mem
  choose gj hgj_out hgj_in using hgen
  have hlen_gj : ∀ j : Fin n, ∃ wj : ℕ, gj j ∈ wordBall (S0 : Set (G 0)) wj :=
    fun j => exists_mem_wordBall_of_closure_top (S0 : Set (G 0)) closure_S0 (gj j)
  choose wj hwj using hlen_gj
  let W : ℕ := 1 + ∑ j : Fin n, wj j
  have hW_pos : 0 < W := by omega
  have hgj_ball : ∀ j : Fin n, gj j ∈ wordBall (S0 : Set (G 0)) W := fun j =>
    wordBall_mono (S0 : Set (G 0)) (by
      have hle : wj j ≤ ∑ i : Fin n, wj i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega) (hwj j)
  let F : (Fin n → ℕ) → G 0 := fun e =>
    ((List.finRange n).map (fun j => gj j ^ e j)).prod
  have hpow_in : ∀ (j : Fin n) (e : ℕ) (u : Vertex (mShift (0 + n))),
      (gj j ^ e).1 (appendVertex 0 n (vj j).1 (vj j).2 u) =
        appendVertex 0 n (vj j).1 (vj j).2 ((h0 ^ e).1 u) := by
    intro j e
    induction e with
    | zero => intro u; simp
    | succ e ih =>
      intro u
      rw [pow_succ, pow_succ]
      change ((gj j ^ e).1 * (gj j).1) (appendVertex 0 n (vj j).1 (vj j).2 u) = _
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hgj_in j u, ih]
      rfl
  have hpow_out : ∀ (j j₀ : Fin n) (e : ℕ) (u : Vertex (mShift (0 + n))), j ≠ j₀ →
      (gj j ^ e).1 (appendVertex 0 n (vj j₀).1 (vj j₀).2 u) =
        appendVertex 0 n (vj j₀).1 (vj j₀).2 u := by
    intro j j₀ e u hne
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ]
      change ((gj j ^ e).1 * (gj j).1) (appendVertex 0 n (vj j₀).1 (vj j₀).2 u) = _
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have h1 : (gj j).1 (appendVertex 0 n (vj j₀).1 (vj j₀).2 u) =
          appendVertex 0 n (vj j₀).1 (vj j₀).2 u := by
        apply hgj_out j
        intro hp
        have htake1 : (appendVertex 0 n (vj j₀).1 (vj j₀).2 u).1.take n = (vj j₀).1.1 := by
          simp [appendVertex, List.take_left' (vj j₀).2]
        have htake2 : (appendVertex 0 n (vj j₀).1 (vj j₀).2 u).1.take n = (vj j).1.1 := by
          rcases hp with ⟨t, ht⟩
          rw [← ht, List.take_left' (vj j).2]
        exact hne (hvj_inj (Subtype.ext (Subtype.ext (htake2.symm.trans htake1))))
      rw [h1, ih]
  have hF_act : ∀ (e : Fin n → ℕ) (j₀ : Fin n) (u : Vertex (mShift (0 + n))),
      (F e).1 (appendVertex 0 n (vj j₀).1 (vj j₀).2 u) =
        appendVertex 0 n (vj j₀).1 (vj j₀).2 ((h0 ^ e j₀).1 u) := by
    intro e j₀ u
    have haux : ∀ (l : List (Fin n)), l.Nodup →
        ((l.map (fun j => gj j ^ e j)).prod).1 (appendVertex 0 n (vj j₀).1 (vj j₀).2 u) =
          if j₀ ∈ l then appendVertex 0 n (vj j₀).1 (vj j₀).2 ((h0 ^ e j₀).1 u)
          else appendVertex 0 n (vj j₀).1 (vj j₀).2 u := by
      intro l hl
      induction l with
      | nil => simp
      | cons j js ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, ih hl.2]
        by_cases hj : j = j₀
        · subst hj
          rw [if_neg hl.1, if_pos (List.mem_cons_self ..), hpow_in]
        · have hj' : j₀ ≠ j := fun h => hj h.symm
          by_cases hmem : j₀ ∈ js
          · rw [if_pos hmem, if_pos (List.mem_cons_of_mem j hmem), hpow_out j j₀ (e j) _ hj]
          · rw [if_neg hmem, if_neg (by simp [hj', hmem]), hpow_out j j₀ (e j) _ hj]
    have := haux (List.finRange n) (List.nodup_finRange n)
    simpa [F, List.mem_finRange] using this
  have hF_inj : Function.Injective F := by
    intro e₁ e₂ heq
    funext j₀
    have hact : ∀ u : Vertex (mShift (0 + n)), (h0 ^ e₁ j₀).1 u = (h0 ^ e₂ j₀).1 u := by
      intro u
      have h1 := hF_act e₁ j₀ u
      have h2 := hF_act e₂ j₀ u
      rw [heq] at h1
      rw [h1] at h2
      have hval := congrArg Subtype.val h2
      simp only [appendVertex, List.append_right_inj] at hval
      exact Subtype.ext hval
    have hpow_eq : h0 ^ e₁ j₀ = h0 ^ e₂ j₀ := Subtype.ext (Equiv.ext hact)
    have hphi_pow : ∀ t : ℕ, phiX (0 + n) (h0 ^ t) = (t : ℤ) * (c : ℤ) := by
      intro t
      induction t with
      | zero => simp [phiX_one]
      | succ t ih =>
        rw [pow_succ, phiX_mul, ih, hphi_h0]
        push_cast
        ring
    have hphi_eq : (e₁ j₀ : ℤ) * (c : ℤ) = (e₂ j₀ : ℤ) * (c : ℤ) := by
      rw [← hphi_pow (e₁ j₀), ← hphi_pow (e₂ j₀), hpow_eq]
    have hc_ne : (c : ℤ) ≠ 0 := by omega
    have hz : (e₁ j₀ : ℤ) = (e₂ j₀ : ℤ) := mul_right_cancel₀ hc_ne hphi_eq
    exact Int.ofNat.inj hz
  have hF_ball : ∀ (K : ℕ) (e : Fin n → Fin (K + 1)),
      F (fun j => (e j).1) ∈ wordBall (S0 : Set (G 0)) (n * (K * W)) := by
    intro K e
    have haux : ∀ (l : List (Fin n)),
        (l.map (fun j => gj j ^ (e j).1)).prod ∈ wordBall (S0 : Set (G 0)) (l.length * (K * W)) := by
      intro l
      induction l with
      | nil => exact ⟨[], by simp, fun _ h => by simp at h, rfl⟩
      | cons j js ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hstep : gj j ^ (e j).1 ∈ wordBall (S0 : Set (G 0)) (K * W) :=
          wordBall_mono _ (Nat.mul_le_mul_right W (Nat.lt_succ_iff.mp (e j).2))
            (wordBall_pow _ (hgj_ball j) (e j).1)
        have hmul := wordBall_mul _ hstep ih
        have heq : K * W + js.length * (K * W) = (js.length + 1) * (K * W) := by ring
        rwa [heq] at hmul
    have := haux (List.finRange n)
    simpa [F, List.length_finRange] using this
  -- Choose K large enough to violate C * r^d at r = n * K * W
  let M_real : ℝ := max C 1 * ((n * W : ℕ) : ℝ) ^ d
  obtain ⟨K0, hK0⟩ := exists_nat_gt M_real
  let K : ℕ := max K0 1
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hK_gt : M_real < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1)
  let r : ℕ := n * (K * W)
  have hr_ge1 : 1 ≤ r := by
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le d)
    have hKW : 1 ≤ K * W := Nat.mul_le_mul hK_ge1 hW_pos
    exact Nat.mul_le_mul hn1 hKW
  let emb : (Fin n → Fin (K + 1)) → G 0 := fun e => F (fun j => (e j).1)
  have hemb_inj : Function.Injective emb := by
    intro e₁ e₂ h
    have h1 := hF_inj h
    funext j
    exact Fin.ext (congrFun h1 j)
  have hsub : Set.range emb ⊆ wordBall (S0 : Set (G 0)) r := by
    rintro _ ⟨e, rfl⟩
    exact hF_ball K e
  have hcard_range : (Set.range emb).ncard = (K + 1) ^ n := by
    rw [Set.ncard_range_of_injective hemb_inj, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle_ncard : (K + 1) ^ n ≤ (wordBall (S0 : Set (G 0)) r).ncard := by
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub (wordBall_finite S0 r)
  have hupper := hC r hr_ge1
  have hlower : ((K : ℝ)) ^ n < ((wordBall (S0 : Set (G 0)) r).ncard : ℝ) := by
    have h1 : (K : ℝ) < (K + 1 : ℕ) := by push_cast; linarith
    have h2 : (K : ℝ) ^ n < ((K + 1 : ℕ) : ℝ) ^ n := by
      exact pow_lt_pow_left₀ h1 (Nat.cast_nonneg K) (by omega : n ≠ 0)
    have h3 : ((K + 1 : ℕ) : ℝ) ^ n ≤ ((wordBall (S0 : Set (G 0)) r).ncard : ℝ) := by
      exact_mod_cast hle_ncard
    exact lt_of_lt_of_le h2 h3
  have hr_eq : (r : ℝ) = ((n * W : ℕ) : ℝ) * (K : ℝ) := by
    simp only [r]
    push_cast
    ring
  have hC_bound : C * (r : ℝ) ^ d ≤ M_real * (K : ℝ) ^ d := by
    rw [hr_eq, mul_pow]
    have hC_le : C ≤ max C 1 := le_max_left C 1
    have hnn : 0 ≤ ((n * W : ℕ) : ℝ) ^ d * (K : ℝ) ^ d := by positivity
    calc C * (((n * W : ℕ) : ℝ) ^ d * (K : ℝ) ^ d)
        ≤ max C 1 * (((n * W : ℕ) : ℝ) ^ d * (K : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right hC_le hnn
      _ = M_real * (K : ℝ) ^ d := by simp only [M_real]; ring
  have hK_pow_pos : (0 : ℝ) < (K : ℝ) ^ d := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK_ge1)
    exact pow_pos this d
  have hstrict : M_real * (K : ℝ) ^ d < (K : ℝ) ^ n := by
    calc M_real * (K : ℝ) ^ d < (K : ℝ) * (K : ℝ) ^ d :=
          mul_lt_mul_of_pos_right hK_gt hK_pow_pos
      _ = (K : ℝ) ^ n := by simp [n, pow_succ']
  linarith

/-! ### Section 7: Alternating words, exact sections, and 4-step contraction -/

structure AltWord (k : ℕ) where
  a0 : ZMod (m k)
  pairs : List ((ℤ × ℤ) × ZMod (m k))

def bNorm (b : ℤ × ℤ) : ℕ :=
  b.1.natAbs + b.2.natAbs

lemma bNorm_zero : bNorm 0 = 0 := rfl

lemma bNorm_add_le (b₁ b₂ : ℤ × ℤ) : bNorm (b₁ + b₂) ≤ bNorm b₁ + bNorm b₂ := by
  unfold bNorm
  have h1 := Int.natAbs_add_le b₁.1 b₂.1
  have h2 := Int.natAbs_add_le b₁.2 b₂.2
  simp only [Prod.fst_add, Prod.snd_add]
  omega

def evalPairs (k : ℕ) (ps : List ((ℤ × ℤ) × ZMod (m k))) : Equiv.Perm (Vertex (mShift k)) :=
  (ps.map (fun p => bPerm k p.1 * aPerm k p.2)).prod

def evalAlt (k : ℕ) (w : AltWord k) : Equiv.Perm (Vertex (mShift k)) :=
  aPerm k w.a0 * evalPairs k w.pairs

lemma evalPairs_nil (k : ℕ) : evalPairs k [] = 1 := rfl

lemma evalPairs_cons (k : ℕ) (p : (ℤ × ℤ) × ZMod (m k)) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    evalPairs k (p :: ps) = bPerm k p.1 * aPerm k p.2 * evalPairs k ps := rfl

lemma evalPairs_append (k : ℕ) (ps₁ ps₂ : List ((ℤ × ℤ) × ZMod (m k))) :
    evalPairs k (ps₁ ++ ps₂) = evalPairs k ps₁ * evalPairs k ps₂ := by
  simp [evalPairs]

lemma evalAlt_mem_G (k : ℕ) (w : AltWord k) : evalAlt k w ∈ G k := by
  refine Subgroup.mul_mem _ (aPerm_mem_G k w.a0) ?_
  unfold evalPairs
  induction w.pairs with
  | nil => exact Subgroup.one_mem _
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (bPerm_mem_G k p.1) (aPerm_mem_G k p.2)) ih

def syllables {k : ℕ} (w : AltWord k) : ℕ := w.pairs.length

def weightPairs (ps : List ((ℤ × ℤ) × ZMod (m k))) : ℕ :=
  (ps.map (fun p => bNorm p.1)).sum

def weight {k : ℕ} (w : AltWord k) : ℕ := weightPairs w.pairs

lemma exists_altWord_of_mem_wordBall (r : ℕ) (g : G 0) (hg : g ∈ wordBall (S0 : Set (G 0)) r) :
    ∃ w : AltWord 0, evalAlt 0 w = g.1 ∧ syllables w ≤ r ∧ weight w ≤ r := by
  rcases hg with ⟨l, hlen, hmem, rfl⟩
  have haux : ∀ l : List (G 0), (∀ x ∈ l, x ∈ (S0 : Set (G 0)) ∨ x⁻¹ ∈ (S0 : Set (G 0))) →
      ∃ w : AltWord 0, evalAlt 0 w = l.prod.1 ∧ syllables w ≤ l.length ∧ weight w ≤ l.length := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨⟨0, []⟩, ?_, le_rfl, le_rfl⟩
      simp [evalAlt, evalPairs, aPerm_zero]
    | cons x xs ih =>
      intro hxs
      rcases ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) with ⟨w, hw_eval, hw_syl, hw_wt⟩
      have hx := hxs x (List.mem_cons_self ..)
      have hx_cases :
          x.1 = aPerm 0 1 ∨ x.1 = aPerm 0 (-1) ∨
          x.1 = bPerm 0 (1, 0) ∨ x.1 = bPerm 0 (-1, 0) ∨
          x.1 = bPerm 0 (0, 1) ∨ x.1 = bPerm 0 (0, -1) := by
        simp only [Finset.mem_coe, mem_S0] at hx
        rcases hx with (h | h | h) | (h | h | h)
        · left; exact congrArg Subtype.val h
        · right; right; left; exact congrArg Subtype.val h
        · right; right; right; right; left; exact congrArg Subtype.val h
        · right; left
          have h1 : x.1⁻¹ = aPerm 0 1 := congrArg Subtype.val h
          rw [← inv_inv x.1, h1, aPerm_inv]
        · right; right; right; left
          have h1 : x.1⁻¹ = bPerm 0 (1, 0) := congrArg Subtype.val h
          rw [← inv_inv x.1, h1, bPerm_inv]; rfl
        · right; right; right; right; right
          have h1 : x.1⁻¹ = bPerm 0 (0, 1) := congrArg Subtype.val h
          rw [← inv_inv x.1, h1, bPerm_inv]; rfl
      have hmul_a : ∀ t : ZMod (m 0), x.1 = aPerm 0 t →
          ∃ w' : AltWord 0, evalAlt 0 w' = (x :: xs).prod.1 ∧
            syllables w' ≤ (x :: xs).length ∧ weight w' ≤ (x :: xs).length := by
        intro t ht
        refine ⟨⟨t + w.a0, w.pairs⟩, ?_, by simp [syllables] at hw_syl ⊢; omega,
          by simp [weight] at hw_wt ⊢; omega⟩
        simp only [List.prod_cons, Subgroup.coe_mul, ht, ← hw_eval, evalAlt]
        rw [← mul_assoc, aPerm_add]
      have hmul_b : ∀ b : ℤ × ℤ, bNorm b = 1 → x.1 = bPerm 0 b →
          ∃ w' : AltWord 0, evalAlt 0 w' = (x :: xs).prod.1 ∧
            syllables w' ≤ (x :: xs).length ∧ weight w' ≤ (x :: xs).length := by
        intro b hbn hb
        refine ⟨⟨0, (b, w.a0) :: w.pairs⟩, ?_, by simp [syllables] at hw_syl ⊢; omega,
          by simp [weight, weightPairs, hbn] at hw_wt ⊢; omega⟩
        simp only [List.prod_cons, Subgroup.coe_mul, hb, ← hw_eval, evalAlt, evalPairs,
          aPerm_zero, one_mul, List.map_cons, List.prod_cons, mul_assoc]
      rcases hx_cases with h | h | h | h | h | h
      · exact hmul_a 1 h
      · exact hmul_a (-1) h
      · exact hmul_b (1, 0) (by decide) h
      · exact hmul_b (-1, 0) (by decide) h
      · exact hmul_b (0, 1) (by decide) h
      · exact hmul_b (0, -1) (by decide) h
  rcases haux l hmem with ⟨w, hw_eval, hw_syl, hw_wt⟩
  exact ⟨w, hw_eval, le_trans hw_syl hlen, le_trans hw_wt hlen⟩

/-! Merging consecutive B-syllables (reducePairs) and its 4 exact properties -/

def mergeStep (k : ℕ) (x : (ℤ × ℤ) × ZMod (m k)) :
    List ((ℤ × ℤ) × ZMod (m k)) → List ((ℤ × ℤ) × ZMod (m k))
  | [] => [x]
  | y :: ys =>
    if x.2 = 0 then (x.1 + y.1, y.2) :: ys else x :: y :: ys

def reducePairs (k : ℕ) : List ((ℤ × ℤ) × ZMod (m k)) → List ((ℤ × ℤ) × ZMod (m k))
  | [] => []
  | x :: xs => mergeStep k x (reducePairs k xs)

def reduceAlt (k : ℕ) (w : AltWord k) : AltWord k :=
  ⟨w.a0, reducePairs k w.pairs⟩

lemma evalPairs_mergeStep (k : ℕ) (x : (ℤ × ℤ) × ZMod (m k))
    (ys : List ((ℤ × ℤ) × ZMod (m k))) :
    evalPairs k (mergeStep k x ys) = bPerm k x.1 * aPerm k x.2 * evalPairs k ys := by
  cases ys with
  | nil => simp [mergeStep, evalPairs]
  | cons y ys =>
    unfold mergeStep
    split_ifs with hx
    · simp only [evalPairs_cons, hx, aPerm_zero, mul_one]
      rw [← mul_assoc, ← mul_assoc, bPerm_add]
    · simp [evalPairs_cons]

lemma evalPairs_reducePairs (k : ℕ) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    evalPairs k (reducePairs k ps) = evalPairs k ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [reducePairs, evalPairs_mergeStep, ih, evalPairs_cons]

lemma evalAlt_reduceAlt (k : ℕ) (w : AltWord k) :
    evalAlt k (reduceAlt k w) = evalAlt k w := by
  simp [reduceAlt, evalAlt, evalPairs_reducePairs]

lemma weightPairs_reducePairs_le (k : ℕ) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    weightPairs (reducePairs k ps) ≤ weightPairs ps := by
  induction ps with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [reducePairs]
    cases hr : reducePairs k xs with
    | nil =>
      rw [hr] at ih
      simp [mergeStep, weightPairs]
    | cons y ys =>
      rw [hr] at ih
      unfold mergeStep
      split_ifs
      · simp only [weightPairs, List.map_cons, List.sum_cons] at ih ⊢
        have hb := bNorm_add_le x.1 y.1
        omega
      · simp only [weightPairs, List.map_cons, List.sum_cons] at ih ⊢
        omega

lemma length_reducePairs_le (k : ℕ) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    (reducePairs k ps).length ≤ ps.length := by
  induction ps with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [reducePairs]
    cases hr : reducePairs k xs with
    | nil =>
      rw [hr] at ih
      simp [mergeStep]
    | cons y ys =>
      rw [hr] at ih
      unfold mergeStep
      split_ifs <;> simp at ih ⊢ <;> omega

lemma length_reducePairs_le_countP_ne_zero (k : ℕ) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    (reducePairs k ps).length ≤ ps.countP (fun p => decide (p.2 ≠ 0)) + 1 := by
  induction ps with
  | nil => simp [reducePairs]
  | cons x xs ih =>
    simp only [reducePairs, List.countP_cons]
    cases hr : reducePairs k xs with
    | nil =>
      simp [mergeStep]
    | cons y ys =>
      rw [hr] at ih
      dsimp only [mergeStep]
      by_cases hx : x.2 = 0
      · rw [if_pos hx]
        have hdec : decide (x.2 ≠ 0) = false := by simp [hx]
        rw [hdec]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      · rw [if_neg hx]
        have hdec : decide (x.2 ≠ 0) = true := by simp [hx]
        rw [hdec]
        simp only [↓reduceIte, List.length_cons] at ih ⊢
        omega

lemma countP_reducePairs_bound (k : ℕ) (P : (ℤ × ℤ) → Bool)
    (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    ps.countP (fun p => P p.1) + 2 * (reducePairs k ps).length ≤
      (reducePairs k ps).countP (fun p => P p.1) + 2 * ps.length := by
  induction ps with
  | nil => simp [reducePairs]
  | cons x xs ih =>
    simp only [reducePairs, List.countP_cons, List.length_cons]
    cases hr : reducePairs k xs with
    | nil =>
      rw [hr] at ih
      simp [mergeStep] at ih ⊢
      omega
    | cons y ys =>
      rw [hr] at ih
      dsimp only [mergeStep]
      by_cases hx : x.2 = 0
      · rw [if_pos hx]
        simp only [List.countP_cons, List.length_cons] at ih ⊢
        cases hPx : P x.1 <;> cases hPy : P y.1 <;> cases hPxy : P (x.1 + y.1) <;>
          simp_all <;> omega
      · rw [if_neg hx]
        simp only [List.countP_cons, List.length_cons] at ih ⊢
        omega

/-! Exact raw section builder for AltWord k -/

def addLastA {k : ℕ} (u : ZMod (m k)) :
    List ((ℤ × ℤ) × ZMod (m k)) → List ((ℤ × ℤ) × ZMod (m k))
  | [] => []
  | [(b, a)] => [(b, a + u)]
  | p :: q :: rest => p :: addLastA u (q :: rest)

def appendA {k : ℕ} (u : ZMod (m k)) (w : AltWord k) : AltWord k :=
  match w.pairs with
  | [] => ⟨w.a0 + u, []⟩
  | p :: ps => ⟨w.a0, addLastA u (p :: ps)⟩

def appendB {k : ℕ} (b : ℤ × ℤ) (w : AltWord k) : AltWord k :=
  ⟨w.a0, w.pairs ++ [(b, 0)]⟩

lemma evalPairs_addLastA (k : ℕ) (u : ZMod (m k)) (p : (ℤ × ℤ) × ZMod (m k))
    (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    evalPairs k (addLastA u (p :: ps)) = evalPairs k (p :: ps) * aPerm k u := by
  induction ps generalizing p with
  | nil =>
    simp [addLastA, evalPairs, mul_assoc, aPerm_add]
  | cons q rest ih =>
    simp only [addLastA, evalPairs_cons, ih q, mul_assoc]

lemma evalAlt_appendA (k : ℕ) (u : ZMod (m k)) (w : AltWord k) :
    evalAlt k (appendA u w) = evalAlt k w * aPerm k u := by
  cases hp : w.pairs with
  | nil =>
    simp [appendA, hp, evalAlt, evalPairs, aPerm_add]
  | cons p ps =>
    simp only [appendA, hp, evalAlt, evalPairs_addLastA, mul_assoc]

lemma evalAlt_appendB (k : ℕ) (b : ℤ × ℤ) (w : AltWord k) :
    evalAlt k (appendB b w) = evalAlt k w * bPerm k b := by
  simp [appendB, evalAlt, evalPairs_append, evalPairs, aPerm_zero, mul_assoc]

lemma map_fst_addLastA {k : ℕ} (u : ZMod (m k)) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    (addLastA u ps).map Prod.fst = ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q rest =>
      simp only [addLastA, List.map_cons]
      congr 1

lemma map_fst_appendA {k : ℕ} (u : ZMod (m k)) (w : AltWord k) :
    (appendA u w).pairs.map Prod.fst = w.pairs.map Prod.fst := by
  cases hp : w.pairs with
  | nil => simp [appendA, hp]
  | cons p ps => simp [appendA, hp, map_fst_addLastA]

lemma countP_fst_eq_of_map_fst {α β : Type*} (P : α → Bool) {l₁ l₂ : List (α × β)}
    (h : l₁.map Prod.fst = l₂.map Prod.fst) :
    l₁.countP (fun p => P p.1) = l₂.countP (fun p => P p.1) := by
  have h1 : l₁.countP (fun p => P p.1) = (l₁.map Prod.fst).countP P := by
    rw [List.countP_map]; rfl
  have h2 : l₂.countP (fun p => P p.1) = (l₂.map Prod.fst).countP P := by
    rw [List.countP_map]; rfl
  rw [h1, h2, h]

lemma addLastA_zero {k : ℕ} (ps : List ((ℤ × ℤ) × ZMod (m k))) : addLastA 0 ps = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [addLastA]
    | cons q rest =>
      simp only [addLastA]
      congr 1

lemma countP_snd_ne_zero_addLastA {k : ℕ} (u : ZMod (m k)) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    (addLastA u ps).countP (fun p => decide (p.2 ≠ 0)) ≤
      ps.countP (fun p => decide (p.2 ≠ 0)) + (if u ≠ 0 then 1 else 0) := by
  by_cases hu : u = 0
  · subst hu; rw [addLastA_zero]; simp
  · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte]
    induction ps with
    | nil => simp [addLastA]
    | cons p ps ih =>
      cases ps with
      | nil =>
        simp only [addLastA, List.countP_cons, List.countP_nil]
        split_ifs <;> omega
      | cons q rest =>
        simp only [addLastA, List.countP_cons] at ih ⊢
        omega

lemma countP_snd_ne_zero_appendA {k : ℕ} (u : ZMod (m k)) (w : AltWord k) :
    (appendA u w).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
      w.pairs.countP (fun p => decide (p.2 ≠ 0)) + (if u ≠ 0 then 1 else 0) := by
  cases hp : w.pairs with
  | nil => simp [appendA, hp]
  | cons p ps =>
    simpa [appendA, hp] using countP_snd_ne_zero_addLastA u (p :: ps)

lemma countP_snd_ne_zero_appendB {k : ℕ} (b : ℤ × ℤ) (w : AltWord k) :
    (appendB b w).pairs.countP (fun p => decide (p.2 ≠ 0)) =
      w.pairs.countP (fun p => decide (p.2 ≠ 0)) := by
  simp [appendB, List.countP_append]

def stepRaw (k : ℕ) (s : ZMod (m k)) (b : ℤ × ℤ)
    (st : Fin (m k) → AltWord (k + 1)) : Fin (m k) → AltWord (k + 1) :=
  fun c =>
    if c = shiftPerm k s ⟨0, m_pos k⟩ then appendB b (st c)
    else if c = shiftPerm k s ⟨1, lt_of_lt_of_le (by decide) (m_ge_three k)⟩ then
      appendA (omega k b) (st c)
    else st c

def buildRaw (k : ℕ) (s : ZMod (m k)) (st : Fin (m k) → AltWord (k + 1)) :
    List ((ℤ × ℤ) × ZMod (m k)) → (Fin (m k) → AltWord (k + 1)) × ZMod (m k)
  | [] => (st, s)
  | (b, r) :: rest => buildRaw k (s + r) (stepRaw k s b st) rest

def rawSections (k : ℕ) (w : AltWord k) : Fin (m k) → AltWord (k + 1) :=
  let res := buildRaw k w.a0 (fun _ => ⟨0, []⟩) w.pairs
  fun i => res.1 (shiftPerm k res.2 i)

def sectionsAlt (k : ℕ) (w : AltWord k) (i : Fin (m k)) : AltWord (k + 1) :=
  reduceAlt (k + 1) (rawSections k w i)

lemma buildRaw_snd (k : ℕ) (s : ZMod (m k)) (st : Fin (m k) → AltWord (k + 1))
    (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    (buildRaw k s st ps).2 = s + (ps.map Prod.snd).sum := by
  induction ps generalizing s st with
  | nil => simp [buildRaw]
  | cons p rest ih =>
    rcases p with ⟨b, r⟩
    simp only [buildRaw, ih, List.map_cons, List.sum_cons, add_assoc]

lemma rootPerm_evalPairs (k : ℕ) (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    rootPerm (isTreeAut_of_mem_G (by
      have := evalAlt_mem_G k ⟨0, ps⟩
      simpa [evalAlt, aPerm_zero] using this)) = shiftPerm k (ps.map Prod.snd).sum := by
  induction ps with
  | nil =>
    have htr := isTreeAut_of_mem_G (by
      have := evalAlt_mem_G k ⟨0, []⟩
      simpa [evalAlt, aPerm_zero] using this)
    rw [rootPerm_proof_irrel htr isTreeAut_one rfl, rootPerm_one, List.map_nil, List.sum_nil,
      shiftPerm_zero]
  | cons p rest ih =>
    have hp : IsTreeAut (bPerm k p.1 * aPerm k p.2) :=
      isTreeAut_mul (isTreeAut_bPerm k p.1) (isTreeAut_aPerm k p.2)
    have hrest : evalPairs k rest ∈ G k := by
      have := evalAlt_mem_G k ⟨0, rest⟩
      simpa [evalAlt, aPerm_zero] using this
    have htr := isTreeAut_of_mem_G (by
      have := evalAlt_mem_G k ⟨0, p :: rest⟩
      simpa [evalAlt, aPerm_zero] using this)
    rw [rootPerm_proof_irrel htr (isTreeAut_mul hp (isTreeAut_of_mem_G hrest)) rfl,
      rootPerm_mul hp (isTreeAut_of_mem_G hrest), ih,
      rootPerm_mul (isTreeAut_bPerm k p.1) (isTreeAut_aPerm k p.2),
      rootPerm_bPerm, rootPerm_aPerm, one_mul, shiftPerm_add,
      List.map_cons, List.sum_cons]

lemma rootPerm_evalAlt (k : ℕ) (w : AltWord k) :
    rootPerm (isTreeAut_of_mem_G (evalAlt_mem_G k w)) =
      shiftPerm k (w.a0 + (w.pairs.map Prod.snd).sum) := by
  have hrest : evalPairs k w.pairs ∈ G k := by
    have := evalAlt_mem_G k ⟨0, w.pairs⟩
    simpa [evalAlt, aPerm_zero] using this
  rw [rootPerm_proof_irrel (isTreeAut_of_mem_G (evalAlt_mem_G k w))
    (isTreeAut_mul (isTreeAut_aPerm k w.a0) (isTreeAut_of_mem_G hrest)) rfl,
    rootPerm_mul (isTreeAut_aPerm k w.a0) (isTreeAut_of_mem_G hrest),
    rootPerm_aPerm, rootPerm_evalPairs, shiftPerm_add]

lemma stepRaw_eval (k : ℕ) (s : ZMod (m k)) (b : ℤ × ℤ)
    (st : Fin (m k) → AltWord (k + 1)) (c : Fin (m k)) :
    evalAlt (k + 1) (stepRaw k s b st c) =
      evalAlt (k + 1) (st c) *
        sectionAt (bPerm k b) (isTreeAut_bPerm k b) (shiftPerm k (-s) c) := by
  have h1lt : 1 < m k := lt_of_lt_of_le (by decide) (m_ge_three k)
  have hc0_iff : c = shiftPerm k s ⟨0, m_pos k⟩ ↔ (shiftPerm k (-s) c).1 = 0 := by
    constructor
    · rintro rfl
      have : shiftPerm k (-s) (shiftPerm k s ⟨0, m_pos k⟩) = ⟨0, m_pos k⟩ := by
        change (shiftPerm k (-s) * shiftPerm k s) ⟨0, m_pos k⟩ = _
        rw [shiftPerm_add, neg_add_cancel, shiftPerm_zero, Equiv.Perm.one_apply]
      rw [this]
    · intro h
      have h' : shiftPerm k (-s) c = ⟨0, m_pos k⟩ := Fin.ext h
      calc c = (shiftPerm k s * shiftPerm k (-s)) c := by
              rw [shiftPerm_add, add_neg_cancel, shiftPerm_zero, Equiv.Perm.one_apply]
        _ = shiftPerm k s ⟨0, m_pos k⟩ := by simp [h']
  have hc1_iff : c = shiftPerm k s ⟨1, h1lt⟩ ↔ (shiftPerm k (-s) c).1 = 1 := by
    constructor
    · rintro rfl
      have : shiftPerm k (-s) (shiftPerm k s ⟨1, h1lt⟩) = ⟨1, h1lt⟩ := by
        change (shiftPerm k (-s) * shiftPerm k s) ⟨1, h1lt⟩ = _
        rw [shiftPerm_add, neg_add_cancel, shiftPerm_zero, Equiv.Perm.one_apply]
      rw [this]
    · intro h
      have h' : shiftPerm k (-s) c = ⟨1, h1lt⟩ := Fin.ext h
      calc c = (shiftPerm k s * shiftPerm k (-s)) c := by
              rw [shiftPerm_add, add_neg_cancel, shiftPerm_zero, Equiv.Perm.one_apply]
        _ = shiftPerm k s ⟨1, h1lt⟩ := by simp [h']
  rw [sectionAt_bPerm]
  unfold stepRaw
  by_cases h0 : c = shiftPerm k s ⟨0, m_pos k⟩
  · have h0' := hc0_iff.mp h0
    rw [if_pos h0, if_pos h0', evalAlt_appendB]
  · have h0' : (shiftPerm k (-s) c).1 ≠ 0 := fun h => h0 (hc0_iff.mpr h)
    by_cases h1 : c = shiftPerm k s ⟨1, h1lt⟩
    · have h1' := hc1_iff.mp h1
      rw [if_neg h0, if_neg h0', if_pos h1, if_pos h1', evalAlt_appendA]
    · have h1' : (shiftPerm k (-s) c).1 ≠ 1 := fun h => h1 (hc1_iff.mpr h)
      rw [if_neg h0, if_neg h0', if_neg h1, if_neg h1', mul_one]

lemma buildRaw_eval (k : ℕ) (s : ZMod (m k)) (st : Fin (m k) → AltWord (k + 1))
    (ps : List ((ℤ × ℤ) × ZMod (m k))) :
    let hps : IsTreeAut (aPerm k s * evalPairs k ps * aPerm k (-(s + (ps.map Prod.snd).sum))) :=
      isTreeAut_mul (isTreeAut_mul (isTreeAut_aPerm k s)
        (isTreeAut_of_mem_G (by
          have := evalAlt_mem_G k ⟨0, ps⟩
          simpa [evalAlt, aPerm_zero] using this)))
        (isTreeAut_aPerm k _)
    ∀ c : Fin (m k),
      evalAlt (k + 1) ((buildRaw k s st ps).1 c) =
        evalAlt (k + 1) (st c) * sectionAt _ hps c := by
  induction ps generalizing s st with
  | nil =>
    intro hps c
    simp only [buildRaw]
    have h1 : aPerm k s * evalPairs k [] * aPerm k (-(s + (List.map Prod.snd ([] : List ((ℤ × ℤ) × ZMod (m k)))).sum)) = 1 := by
      simp [evalPairs, aPerm_add, aPerm_zero]
    rw [sectionAt_proof_irrel hps isTreeAut_one h1, sectionAt_one, mul_one]
  | cons p rest ih =>
    rcases p with ⟨b, r⟩
    intro hps c
    simp only [buildRaw]
    have hih := ih (s + r) (stepRaw k s b st) c
    rw [hih, stepRaw_eval, mul_assoc]
    congr 1
    let S : ZMod (m k) := s + (r + (rest.map Prod.snd).sum)
    have hS : s + r + (rest.map Prod.snd).sum = S := by simp [S, add_assoc]
    have h1a := isTreeAut_mul (isTreeAut_aPerm k s) (isTreeAut_bPerm k b)
    have h1 : IsTreeAut (aPerm k s * bPerm k b * aPerm k (-s)) :=
      isTreeAut_mul h1a (isTreeAut_aPerm k (-s))
    have hrestG : evalPairs k rest ∈ G k := by
      have := evalAlt_mem_G k ⟨0, rest⟩
      simpa [evalAlt, aPerm_zero] using this
    have h2a := isTreeAut_mul (isTreeAut_aPerm k (s + r)) (isTreeAut_of_mem_G hrestG)
    have h2 : IsTreeAut (aPerm k (s + r) * evalPairs k rest * aPerm k (-S)) :=
      isTreeAut_mul h2a (isTreeAut_aPerm k (-S))
    have hroot2 : rootPerm h2 = 1 := by
      rw [rootPerm_mul h2a (isTreeAut_aPerm k (-S)),
        rootPerm_mul (isTreeAut_aPerm k (s + r)) (isTreeAut_of_mem_G hrestG),
        rootPerm_aPerm, rootPerm_aPerm, rootPerm_evalPairs,
        shiftPerm_add, shiftPerm_add]
      have : s + r + (rest.map Prod.snd).sum + -S = 0 := by simp [S]; ring
      rw [this, shiftPerm_zero]
    have hprod_eq : (aPerm k s * bPerm k b * aPerm k (-s)) *
        (aPerm k (s + r) * evalPairs k rest * aPerm k (-S)) =
        aPerm k s * evalPairs k ((b, r) :: rest) * aPerm k (-S) := by
      simp only [evalPairs_cons]
      have ha : aPerm k (-s) * aPerm k (s + r) = aPerm k r := by
        rw [aPerm_add]; congr 1; ring
      calc (aPerm k s * bPerm k b * aPerm k (-s)) *
              (aPerm k (s + r) * evalPairs k rest * aPerm k (-S))
          = aPerm k s * bPerm k b * (aPerm k (-s) * aPerm k (s + r)) *
              evalPairs k rest * aPerm k (-S) := by group
        _ = aPerm k s * bPerm k b * aPerm k r * evalPairs k rest * aPerm k (-S) := by rw [ha]
        _ = aPerm k s * (bPerm k b * aPerm k r * evalPairs k rest) * aPerm k (-S) := by group
    have hsec1 : sectionAt (aPerm k s * bPerm k b * aPerm k (-s)) h1 c =
        sectionAt (bPerm k b) (isTreeAut_bPerm k b) (shiftPerm k (-s) c) := by
      rw [sectionAt_mul h1a (isTreeAut_aPerm k (-s)),
        sectionAt_mul (isTreeAut_aPerm k s) (isTreeAut_bPerm k b),
        rootPerm_aPerm, sectionAt_aPerm, sectionAt_aPerm, one_mul, mul_one]
    have hmul := sectionAt_mul h1 h2 c
    rw [hroot2, Equiv.Perm.one_apply, hsec1] at hmul
    have hfinal : sectionAt _ (isTreeAut_mul h1 h2) c = sectionAt _ hps c :=
      sectionAt_proof_irrel (isTreeAut_mul h1 h2) hps (by
        simpa [S, List.map_cons, List.sum_cons] using hprod_eq) c
    have h2eq : sectionAt _ h2 c = sectionAt _
        (isTreeAut_mul (isTreeAut_mul (isTreeAut_aPerm k (s + r)) (isTreeAut_of_mem_G hrestG))
          (isTreeAut_aPerm k (-(s + r + (rest.map Prod.snd).sum)))) c :=
      sectionAt_proof_irrel _ _ (by rw [hS]) c
    rw [← h2eq, ← hmul, hfinal]

lemma evalAlt_rawSections (k : ℕ) (w : AltWord k) (i : Fin (m k)) :
    evalAlt (k + 1) (rawSections k w i) =
      sectionAt (evalAlt k w) (isTreeAut_of_mem_G (evalAlt_mem_G k w)) i := by
  unfold rawSections
  have hsnd := buildRaw_snd k w.a0 (fun _ => ⟨0, []⟩) w.pairs
  rw [hsnd]
  have hbr := buildRaw_eval k w.a0 (fun _ => ⟨0, []⟩) w.pairs
    (shiftPerm k (w.a0 + (w.pairs.map Prod.snd).sum) i)
  rw [hbr]
  have h1 : evalAlt (k + 1) ⟨0, []⟩ = 1 := by simp [evalAlt, evalPairs, aPerm_zero]
  rw [h1, one_mul]
  let S : ZMod (m k) := w.a0 + (w.pairs.map Prod.snd).sum
  have htr1 : IsTreeAut (evalAlt k w * aPerm k (-S)) :=
    isTreeAut_mul (isTreeAut_of_mem_G (evalAlt_mem_G k w)) (isTreeAut_aPerm k (-S))
  have htr : IsTreeAut ((evalAlt k w * aPerm k (-S)) * aPerm k S) :=
    isTreeAut_mul htr1 (isTreeAut_aPerm k S)
  have heq : (evalAlt k w * aPerm k (-S)) * aPerm k S = evalAlt k w := by
    rw [mul_assoc, aPerm_add, neg_add_cancel, aPerm_zero, mul_one]
  rw [sectionAt_proof_irrel (isTreeAut_of_mem_G (evalAlt_mem_G k w)) htr heq.symm i,
    sectionAt_mul htr1 (isTreeAut_aPerm k S) i, rootPerm_aPerm, sectionAt_aPerm, mul_one]
  exact sectionAt_proof_irrel _ htr1 (by simp [evalAlt, S]) _

lemma evalAlt_sectionsAlt (k : ℕ) (w : AltWord k) (i : Fin (m k)) :
    evalAlt (k + 1) (sectionsAlt k w i) =
      sectionAt (evalAlt k w) (isTreeAut_of_mem_G (evalAlt_mem_G k w)) i := by
  rw [sectionsAlt, evalAlt_reduceAlt, evalAlt_rawSections]

/-! Combinatorial invariants of rawSections and sectionsAlt -/

lemma sum_stepRaw_countP_fst (k : ℕ) (s : ZMod (m k)) (b : ℤ × ℤ)
    (st : Fin (m k) → AltWord (k + 1)) (P : (ℤ × ℤ) → Bool) :
    ∑ c : Fin (m k), (stepRaw k s b st c).pairs.countP (fun p => P p.1) =
      (∑ c : Fin (m k), (st c).pairs.countP (fun p => P p.1)) + (if P b then 1 else 0) := by
  let c0 : Fin (m k) := shiftPerm k s ⟨0, m_pos k⟩
  let c1 : Fin (m k) := shiftPerm k s ⟨1, lt_of_lt_of_le (by decide) (m_ge_three k)⟩
  have hpoint : ∀ c : Fin (m k),
      (stepRaw k s b st c).pairs.countP (fun p => P p.1) =
        (st c).pairs.countP (fun p => P p.1) + if c = c0 then (if P b then 1 else 0) else 0 := by
    intro c
    unfold stepRaw
    change (if c = c0 then appendB b (st c) else if c = c1 then appendA (omega k b) (st c) else st c).pairs.countP
        (fun p => P p.1) = _
    by_cases h0 : c = c0
    · simp only [h0, ↓reduceIte]
      simp [appendB, List.countP_append]
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      by_cases h1 : c = c1
      · subst h1
        simp only [↓reduceIte]
        exact countP_fst_eq_of_map_fst P (map_fst_appendA (omega k b) (st c1))
      · simp only [h1, ↓reduceIte]
  simp_rw [hpoint]
  simp [Finset.sum_add_distrib]

lemma sum_stepRaw_length (k : ℕ) (s : ZMod (m k)) (b : ℤ × ℤ)
    (st : Fin (m k) → AltWord (k + 1)) :
    ∑ c : Fin (m k), (stepRaw k s b st c).pairs.length =
      (∑ c : Fin (m k), (st c).pairs.length) + 1 := by
  have h := sum_stepRaw_countP_fst k s b st (fun _ => true)
  simpa [List.countP_true] using h

lemma sum_stepRaw_weight (k : ℕ) (s : ZMod (m k)) (b : ℤ × ℤ)
    (st : Fin (m k) → AltWord (k + 1)) :
    ∑ c : Fin (m k), weight (stepRaw k s b st c) =
      (∑ c : Fin (m k), weight (st c)) + bNorm b := by
  let c0 : Fin (m k) := shiftPerm k s ⟨0, m_pos k⟩
  let c1 : Fin (m k) := shiftPerm k s ⟨1, lt_of_lt_of_le (by decide) (m_ge_three k)⟩
  have hpoint : ∀ c : Fin (m k),
      weight (stepRaw k s b st c) =
        weight (st c) + if c = c0 then bNorm b else 0 := by
    intro c
    unfold stepRaw
    change weight (if c = c0 then appendB b (st c)
      else if c = c1 then appendA (omega k b) (st c) else st c) = _
    by_cases h0 : c = c0
    · simp only [h0, ↓reduceIte]
      simp [weight, weightPairs, appendB]
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      by_cases h1 : c = c1
      · subst h1
        simp only [↓reduceIte, weight, weightPairs]
        have hm := map_fst_appendA (omega k b) (st c1)
        have hmap : ((appendA (omega k b) (st c1)).pairs.map (fun p => bNorm p.1)) =
            ((st c1).pairs.map (fun p => bNorm p.1)) := by
          have hL : (appendA (omega k b) (st c1)).pairs.map (fun p => bNorm p.1) =
              ((appendA (omega k b) (st c1)).pairs.map Prod.fst).map bNorm := by
            rw [List.map_map]; rfl
          have hR : (st c1).pairs.map (fun p => bNorm p.1) =
              ((st c1).pairs.map Prod.fst).map bNorm := by
            rw [List.map_map]; rfl
          rw [hL, hR, hm]
        rw [hmap]
      · simp only [h1, ↓reduceIte]
  simp_rw [hpoint]
  simp [Finset.sum_add_distrib]

lemma sum_stepRaw_countP_snd_ne_zero (k : ℕ) (s : ZMod (m k)) (b : ℤ × ℤ)
    (st : Fin (m k) → AltWord (k + 1)) :
    ∑ c : Fin (m k), (stepRaw k s b st c).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
      (∑ c : Fin (m k), (st c).pairs.countP (fun p => decide (p.2 ≠ 0))) +
        (if omega k b ≠ 0 then 1 else 0) := by
  let c0 : Fin (m k) := shiftPerm k s ⟨0, m_pos k⟩
  let c1 : Fin (m k) := shiftPerm k s ⟨1, lt_of_lt_of_le (by decide) (m_ge_three k)⟩
  have hpoint : ∀ c : Fin (m k),
      (stepRaw k s b st c).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
        (st c).pairs.countP (fun p => decide (p.2 ≠ 0)) +
          if c = c1 then (if omega k b ≠ 0 then 1 else 0) else 0 := by
    intro c
    unfold stepRaw
    change (if c = c0 then appendB b (st c)
      else if c = c1 then appendA (omega k b) (st c) else st c).pairs.countP
        (fun p => decide (p.2 ≠ 0)) ≤ _
    by_cases h0 : c = c0
    · subst h0
      have hne : c0 ≠ c1 := by
        intro h1
        have := (shiftPerm k s).injective h1
        have := congrArg Fin.val this
        simp at this
      simp only [hne, ↓reduceIte, Nat.add_zero, countP_snd_ne_zero_appendB]
      exact le_rfl
    · simp only [h0, ↓reduceIte]
      by_cases h1 : c = c1
      · subst h1
        simp only [↓reduceIte]
        exact countP_snd_ne_zero_appendA (omega k b) (st c1)
      · simp only [h1, ↓reduceIte, Nat.add_zero]
        exact le_rfl
  calc ∑ c : Fin (m k), (stepRaw k s b st c).pairs.countP (fun p => decide (p.2 ≠ 0))
      ≤ ∑ c : Fin (m k), ((st c).pairs.countP (fun p => decide (p.2 ≠ 0)) +
          if c = c1 then (if omega k b ≠ 0 then 1 else 0) else 0) :=
        Finset.sum_le_sum (fun c _ => hpoint c)
    _ = (∑ c : Fin (m k), (st c).pairs.countP (fun p => decide (p.2 ≠ 0))) +
          (if omega k b ≠ 0 then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ c1)]

lemma sum_rawSections_countP_fst (k : ℕ) (w : AltWord k) (P : (ℤ × ℤ) → Bool) :
    ∑ i : Fin (m k), (rawSections k w i).pairs.countP (fun p => P p.1) =
      w.pairs.countP (fun p => P p.1) := by
  unfold rawSections
  rw [Equiv.sum_comp (shiftPerm k _) (fun c => ((buildRaw k w.a0 _ w.pairs).1 c).pairs.countP _)]
  have haux : ∀ (ps : List ((ℤ × ℤ) × ZMod (m k))) (s : ZMod (m k))
      (st : Fin (m k) → AltWord (k + 1)),
      ∑ c : Fin (m k), ((buildRaw k s st ps).1 c).pairs.countP (fun p => P p.1) =
        (∑ c : Fin (m k), (st c).pairs.countP (fun p => P p.1)) +
          ps.countP (fun p => P p.1) := by
    intro ps
    induction ps with
    | nil => intro s st; simp [buildRaw]
    | cons p rest ih =>
      rcases p with ⟨b, r⟩
      intro s st
      simp only [buildRaw, ih, sum_stepRaw_countP_fst, List.countP_cons]
      omega
  simpa using haux w.pairs w.a0 (fun _ => ⟨0, []⟩)

lemma sum_rawSections_length (k : ℕ) (w : AltWord k) :
    ∑ i : Fin (m k), (rawSections k w i).pairs.length = w.pairs.length := by
  have h := sum_rawSections_countP_fst k w (fun _ => true)
  simpa [List.countP_true] using h

lemma sum_rawSections_weight (k : ℕ) (w : AltWord k) :
    ∑ i : Fin (m k), weight (rawSections k w i) = weight w := by
  unfold rawSections
  rw [Equiv.sum_comp (shiftPerm k _) (fun c => weight ((buildRaw k w.a0 _ w.pairs).1 c))]
  have haux : ∀ (ps : List ((ℤ × ℤ) × ZMod (m k))) (s : ZMod (m k))
      (st : Fin (m k) → AltWord (k + 1)),
      ∑ c : Fin (m k), weight ((buildRaw k s st ps).1 c) =
        (∑ c : Fin (m k), weight (st c)) + weightPairs ps := by
    intro ps
    induction ps with
    | nil => intro s st; simp [buildRaw, weightPairs]
    | cons p rest ih =>
      rcases p with ⟨b, r⟩
      intro s st
      simp only [buildRaw, ih, sum_stepRaw_weight, weightPairs, List.map_cons, List.sum_cons]
      omega
  simpa [weight, weightPairs] using haux w.pairs w.a0 (fun _ => ⟨0, []⟩)

lemma sum_rawSections_countP_snd_ne_zero (k : ℕ) (w : AltWord k) :
    ∑ i : Fin (m k), (rawSections k w i).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
      w.pairs.countP (fun p => decide (omega k p.1 ≠ 0)) := by
  unfold rawSections
  rw [Equiv.sum_comp (shiftPerm k _) (fun c => ((buildRaw k w.a0 _ w.pairs).1 c).pairs.countP _)]
  have haux : ∀ (ps : List ((ℤ × ℤ) × ZMod (m k))) (s : ZMod (m k))
      (st : Fin (m k) → AltWord (k + 1)),
      ∑ c : Fin (m k), ((buildRaw k s st ps).1 c).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
        (∑ c : Fin (m k), (st c).pairs.countP (fun p => decide (p.2 ≠ 0))) +
          ps.countP (fun p => decide (omega k p.1 ≠ 0)) := by
    intro ps
    induction ps with
    | nil => intro s st; simp [buildRaw]
    | cons p rest ih =>
      rcases p with ⟨b, r⟩
      intro s st
      simp only [buildRaw, List.countP_cons]
      have h1 := ih (s + r) (stepRaw k s b st)
      have h2 := sum_stepRaw_countP_snd_ne_zero k s b st
      by_cases hb : omega k b = 0
      · have hdec : decide (omega k b ≠ 0) = false := by simp [hb]
        have hif : (if omega k b ≠ 0 then 1 else 0) = 0 := by simp [hb]
        have h2' : ∑ c : Fin (m k), (stepRaw k s b st c).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
            ∑ c : Fin (m k), (st c).pairs.countP (fun p => decide (p.2 ≠ 0)) := by
          linarith
        rw [hdec]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have hdec : decide (omega k b ≠ 0) = true := by simp [hb]
        have hif : (if omega k b ≠ 0 then 1 else 0) = 1 := by simp [hb]
        have h2' : ∑ c : Fin (m k), (stepRaw k s b st c).pairs.countP (fun p => decide (p.2 ≠ 0)) ≤
            (∑ c : Fin (m k), (st c).pairs.countP (fun p => decide (p.2 ≠ 0))) + 1 := by
          linarith
        rw [hdec]
        simp only [↓reduceIte]
        omega
  simpa using haux w.pairs w.a0 (fun _ => ⟨0, []⟩)

lemma sum_sectionsAlt_weight_le (k : ℕ) (w : AltWord k) :
    ∑ i : Fin (m k), weight (sectionsAlt k w i) ≤ weight w := by
  rw [← sum_rawSections_weight k w]
  exact Finset.sum_le_sum fun i _ => weightPairs_reducePairs_le (k + 1) (rawSections k w i).pairs

lemma sum_sectionsAlt_syllables_le (k : ℕ) (w : AltWord k) :
    ∑ i : Fin (m k), syllables (sectionsAlt k w i) ≤ syllables w := by
  change ∑ i : Fin (m k), (reducePairs (k + 1) (rawSections k w i).pairs).length ≤ w.pairs.length
  rw [← sum_rawSections_length k w]
  exact Finset.sum_le_sum fun i _ => length_reducePairs_le (k + 1) (rawSections k w i).pairs

lemma sum_sectionsAlt_zero_bound (k : ℕ) (w : AltWord k) :
    (∑ i : Fin (m k), syllables (sectionsAlt k w i)) +
        w.pairs.countP (fun p => decide (omega k p.1 = 0)) ≤
      syllables w + m k := by
  have h1 : ∑ i : Fin (m k), syllables (sectionsAlt k w i) ≤
      (∑ i : Fin (m k), (rawSections k w i).pairs.countP (fun p => decide (p.2 ≠ 0))) + m k := by
    calc ∑ i : Fin (m k), (reducePairs (k + 1) (rawSections k w i).pairs).length
        ≤ ∑ i : Fin (m k), ((rawSections k w i).pairs.countP (fun p => decide (p.2 ≠ 0)) + 1) :=
          Finset.sum_le_sum fun i _ => length_reducePairs_le_countP_ne_zero (k + 1) _
      _ = (∑ i : Fin (m k), (rawSections k w i).pairs.countP (fun p => decide (p.2 ≠ 0))) + m k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  have h2 := sum_rawSections_countP_snd_ne_zero k w
  have h3 : w.pairs.countP (fun p => decide (omega k p.1 ≠ 0)) +
      w.pairs.countP (fun p => decide (omega k p.1 = 0)) = w.pairs.length := by
    induction w.pairs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases h : omega k p.1 = 0
      · have h1 : decide (omega k p.1 ≠ 0) = false := by simp [h]
        have h2 : decide (omega k p.1 = 0) = true := by simp [h]
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have h1 : decide (omega k p.1 ≠ 0) = true := by simp [h]
        have h2 : decide (omega k p.1 = 0) = false := by simp [h]
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
  change (∑ i : Fin (m k), syllables (sectionsAlt k w i)) + _ ≤ w.pairs.length + m k
  omega

lemma sum_sectionsAlt_countP_bound (k : ℕ) (w : AltWord k) (P : (ℤ × ℤ) → Bool) :
    w.pairs.countP (fun p => P p.1) + 2 * (∑ i : Fin (m k), syllables (sectionsAlt k w i)) ≤
      (∑ i : Fin (m k), (sectionsAlt k w i).pairs.countP (fun p => P p.1)) + 2 * syllables w := by
  rw [← sum_rawSections_countP_fst k w P]
  change _ + 2 * (∑ i : Fin (m k), (reducePairs (k + 1) (rawSections k w i).pairs).length) ≤
    _ + 2 * w.pairs.length
  rw [← sum_rawSections_length k w, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => countP_reducePairs_bound (k + 1) P (rawSections k w i).pairs

/-! Iterated level words and 4-step syllable contraction -/

def levelWords : (n : ℕ) → AltWord 0 → List (AltWord n)
  | 0, w => [w]
  | n + 1, w => (levelWords n w).flatMap (fun u => (List.finRange (m n)).map (sectionsAlt n u))

def M : ℕ → ℕ
  | 0 => 1
  | n + 1 => M n * m n

lemma M_pos (n : ℕ) : 0 < M n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (m_pos n)

lemma list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

lemma list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

lemma list_sum_flatten (ls : List (List ℕ)) :
    ls.flatten.sum = (ls.map List.sum).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [ih]

lemma levelWords_length (n : ℕ) (w : AltWord 0) : (levelWords n w).length = M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [levelWords, List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.length_finRange, list_sum_map_const, ih, M]

def totalSyl (n : ℕ) (w : AltWord 0) : ℕ :=
  ((levelWords n w).map syllables).sum

def totalWeight (n : ℕ) (w : AltWord 0) : ℕ :=
  ((levelWords n w).map weight).sum

def totalCountP (n : ℕ) (w : AltWord 0) (P : (ℤ × ℤ) → Bool) : ℕ :=
  ((levelWords n w).map (fun u => u.pairs.countP (fun p => P p.1))).sum

lemma sum_finRange_eq {α : Type*} [AddCommMonoid α] (N : ℕ) (f : Fin N → α) :
    ((List.finRange N).map f).sum = ∑ i : Fin N, f i := by
  rw [← Fin.sum_univ_def]

lemma totalWeight_succ_le (n : ℕ) (w : AltWord 0) :
    totalWeight (n + 1) w ≤ totalWeight n w := by
  simp only [totalWeight, levelWords, list_sum_map_flatMap, List.map_map]
  induction levelWords n w with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    have hu : ((List.finRange (m n)).map (weight ∘ sectionsAlt n u)).sum ≤ weight u := by
      rw [sum_finRange_eq]
      exact sum_sectionsAlt_weight_le n u
    omega

lemma totalWeight_le (n : ℕ) (w : AltWord 0) : totalWeight n w ≤ weight w := by
  induction n with
  | zero => simp [totalWeight, levelWords]
  | succ n ih => exact le_trans (totalWeight_succ_le n w) ih

lemma totalSyl_succ_le (n : ℕ) (w : AltWord 0) :
    totalSyl (n + 1) w ≤ totalSyl n w := by
  simp only [totalSyl, levelWords, list_sum_map_flatMap, List.map_map]
  induction levelWords n w with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    have hu : ((List.finRange (m n)).map (syllables ∘ sectionsAlt n u)).sum ≤ syllables u := by
      rw [sum_finRange_eq]
      exact sum_sectionsAlt_syllables_le n u
    omega

lemma totalSyl_antitone {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (w : AltWord 0) :
    totalSyl n₂ w ≤ totalSyl n₁ w := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (totalSyl_succ_le _ w) ih

lemma totalSyl_zero_bound (n : ℕ) (w : AltWord 0) :
    totalSyl (n + 1) w + totalCountP n w (fun b => decide (omega n b = 0)) ≤
      totalSyl n w + M (n + 1) := by
  have hlen : (levelWords n w).length = M n := levelWords_length n w
  simp only [totalSyl, totalCountP, levelWords, list_sum_map_flatMap, List.map_map, M]
  rw [← hlen]
  induction levelWords n w with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hu : ((List.finRange (m n)).map (syllables ∘ sectionsAlt n u)).sum +
        u.pairs.countP (fun p => decide (omega n p.1 = 0)) ≤ syllables u + m n := by
      rw [sum_finRange_eq]
      exact sum_sectionsAlt_zero_bound n u
    have hmul : (us.length + 1) * m n = us.length * m n + m n := by ring
    omega

lemma totalCountP_succ_bound (n : ℕ) (w : AltWord 0) (P : (ℤ × ℤ) → Bool) :
    totalCountP n w P + 2 * totalSyl (n + 1) w ≤
      totalCountP (n + 1) w P + 2 * totalSyl n w := by
  simp only [totalSyl, totalCountP, levelWords, list_sum_map_flatMap, List.map_map]
  induction levelWords n w with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    have hu : u.pairs.countP (fun p => P p.1) +
        2 * ((List.finRange (m n)).map (syllables ∘ sectionsAlt n u)).sum ≤
        ((List.finRange (m n)).map
          ((fun v => v.pairs.countP (fun p => P p.1)) ∘ sectionsAlt n u)).sum +
        2 * syllables u := by
      rw [sum_finRange_eq, sum_finRange_eq]
      exact sum_sectionsAlt_countP_bound n u P
    omega

def badPred (q j : ℕ) (b : ℤ × ℤ) : Bool :=
  (List.range j).all (fun r => decide (omega (5 * q + r) b ≠ 0))

lemma badPred_zero (q : ℕ) (b : ℤ × ℤ) : badPred q 0 b = true := rfl

lemma badPred_four (q : ℕ) (b : ℤ × ℤ) : badPred q 4 b = false := by
  unfold badPred
  simp only [List.all_eq_false, List.mem_range, decide_eq_true_eq, not_not]
  rcases omega_four_cover q b with h | h | h | h
  · exact ⟨0, by decide, by simpa using h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩

lemma badPred_step (q j : ℕ) (b : ℤ × ℤ) :
    badPred q j b = true →
      badPred q (j + 1) b = true ∨ omega (5 * q + j) b = 0 := by
  intro h
  by_cases hz : omega (5 * q + j) b = 0
  · exact Or.inr hz
  · left
    simp only [badPred, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h ⊢
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact h r hlt
    · exact hz

lemma totalCountP_badPred_step (q j : ℕ) (w : AltWord 0) :
    totalCountP (5 * q + j) w (badPred q j) + 3 * totalSyl (5 * q + j + 1) w ≤
      totalCountP (5 * q + j + 1) w (badPred q (j + 1)) +
        3 * totalSyl (5 * q + j) w + M (5 * q + j + 1) := by
  let k : ℕ := 5 * q + j
  have hsplit : totalCountP k w (badPred q j) ≤
      totalCountP k w (badPred q (j + 1)) +
        totalCountP k w (fun b => decide (omega k b = 0)) := by
    simp only [totalCountP]
    induction levelWords k w with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons]
      have hu : u.pairs.countP (fun p => badPred q j p.1) ≤
          u.pairs.countP (fun p => badPred q (j + 1) p.1) +
            u.pairs.countP (fun p => decide (omega k p.1 = 0)) := by
        induction u.pairs with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.countP_cons]
          cases hb : badPred q j p.1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            split_ifs <;> omega
          | true =>
            rcases badPred_step q j p.1 hb with h1 | h2
            · simp only [h1, ↓reduceIte]
              split_ifs <;> omega
            · have hdec : decide (omega k p.1 = 0) = true := by simp [k, h2]
              rw [hdec]
              simp only [↓reduceIte]
              split_ifs <;> omega
      omega
  have h1 := totalCountP_succ_bound k w (badPred q (j + 1))
  have h2 := totalSyl_zero_bound k w
  dsimp only [k] at hsplit h1 h2
  omega

def C_step (q : ℕ) : ℕ :=
  M (5 * q + 1) + M (5 * q + 2) + M (5 * q + 3) + M (5 * q + 4)

lemma four_step_contraction (q : ℕ) (w : AltWord 0) :
    3 * totalSyl (5 * (q + 1)) w ≤ 2 * totalSyl (5 * q) w + C_step q := by
  have h0 := totalCountP_badPred_step q 0 w
  have h1 := totalCountP_badPred_step q 1 w
  have h2 := totalCountP_badPred_step q 2 w
  have h3 := totalCountP_badPred_step q 3 w
  have hb0 : totalCountP (5 * q) w (badPred q 0) = totalSyl (5 * q) w := by
    unfold totalCountP totalSyl syllables
    simp [badPred_zero, List.countP_true]
  have hb4 : totalCountP (5 * q + 4) w (badPred q 4) = 0 := by
    simp only [totalCountP, badPred_four, List.countP_false]
    induction levelWords (5 * q + 4) w with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  have h5 : totalSyl (5 * (q + 1)) w ≤ totalSyl (5 * q + 4) w :=
    totalSyl_antitone (by omega) w
  have heq0 : 5 * q + 0 = 5 * q := by omega
  have heq1 : 5 * q + 0 + 1 = 5 * q + 1 := by omega
  have heq2 : 5 * q + 1 + 1 = 5 * q + 2 := by omega
  have heq3 : 5 * q + 2 + 1 = 5 * q + 3 := by omega
  have heq4 : 5 * q + 3 + 1 = 5 * q + 4 := by omega
  rw [heq0, heq1, hb0] at h0
  rw [heq2] at h1
  rw [heq3] at h2
  rw [heq4, hb4] at h3
  change totalSyl (5 * q) w + 3 * totalSyl (5 * q + 1) w ≤
      totalCountP (5 * q + 1) w (badPred q 1) + 3 * totalSyl (5 * q) w + M (5 * q + 1) at h0
  change totalCountP (5 * q + 1) w (badPred q 1) + 3 * totalSyl (5 * q + 2) w ≤
      totalCountP (5 * q + 2) w (badPred q 2) + 3 * totalSyl (5 * q + 1) w + M (5 * q + 2) at h1
  change totalCountP (5 * q + 2) w (badPred q 2) + 3 * totalSyl (5 * q + 3) w ≤
      totalCountP (5 * q + 3) w (badPred q 3) + 3 * totalSyl (5 * q + 2) w + M (5 * q + 3) at h2
  change totalCountP (5 * q + 3) w (badPred q 3) + 3 * totalSyl (5 * q + 4) w ≤
      0 + 3 * totalSyl (5 * q + 3) w + M (5 * q + 4) at h3
  unfold C_step
  omega

def K_nat : ℕ → ℕ
  | 0 => 0
  | q + 1 => 2 * K_nat q + 3 ^ q * C_step q

lemma iterated_contraction (q : ℕ) (w : AltWord 0) :
    3 ^ q * totalSyl (5 * q) w ≤ 2 ^ q * syllables w + K_nat q := by
  induction q with
  | zero =>
    simp [totalSyl, levelWords, K_nat]
  | succ q ih =>
    have hc := four_step_contraction q w
    have hmul : 3 ^ (q + 1) * totalSyl (5 * (q + 1)) w =
        3 ^ q * (3 * totalSyl (5 * (q + 1)) w) := by ring
    rw [hmul]
    calc 3 ^ q * (3 * totalSyl (5 * (q + 1)) w)
        ≤ 3 ^ q * (2 * totalSyl (5 * q) w + C_step q) := Nat.mul_le_mul_left _ hc
      _ = 2 * (3 ^ q * totalSyl (5 * q) w) + 3 ^ q * C_step q := by ring
      _ ≤ 2 * (2 ^ q * syllables w + K_nat q) + 3 ^ q * C_step q := by omega
      _ = 2 ^ (q + 1) * syllables w + K_nat (q + 1) := by simp [K_nat]; ring

/-! ### Section 8: Finite encoding at level L = 5*q + 1 and subexponential growth -/

def appendVertex0 (n : ℕ) (v : Vertex (mShift 0)) (hv : v.1.length = n)
    (u : Vertex (mShift n)) : Vertex (mShift 0) :=
  ⟨v.1 ++ u.1, fun i hi => by
    by_cases hlt : i < v.1.length
    · rw [List.getElem_append_left hlt]
      exact v.2 i hlt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hlen : i - v.1.length < u.1.length := by
        simp only [List.length_append] at hi
        omega
      have hu := u.2 (i - v.1.length) hlen
      simp only [mShift] at hu ⊢
      have heq : i - v.1.length + n = i + 0 := by omega
      rwa [heq] at hu⟩

def snocVertex0 (n : ℕ) (v : Vertex (mShift 0)) (hv : v.1.length = n) (i : Fin (m n)) :
    Vertex (mShift 0) :=
  appendVertex0 n v hv (singletonVertex n i)

lemma snocVertex0_length (n : ℕ) (v : Vertex (mShift 0)) (hv : v.1.length = n) (i : Fin (m n)) :
    (snocVertex0 n v hv i).1.length = n + 1 := by
  simp [snocVertex0, appendVertex0, singletonVertex, hv]

lemma appendVertex0_snoc (n : ℕ) (v : Vertex (mShift 0)) (hv : v.1.length = n)
    (i : Fin (m n)) (u : Vertex (mShift (n + 1))) :
    appendVertex0 (n + 1) (snocVertex0 n v hv i) (snocVertex0_length n v hv i) u =
      appendVertex0 n v hv (consVertex n i u) := by
  apply Subtype.ext
  simp [appendVertex0, snocVertex0, singletonVertex, consVertex]

def vertexStep (n : ℕ) (v : LevelVertex 0 n) (i : Fin (m n)) : LevelVertex 0 (n + 1) :=
  ⟨snocVertex0 n v.1 v.2 i, snocVertex0_length n v.1 v.2 i⟩

def vertexList : (n : ℕ) → List (LevelVertex 0 n)
  | 0 => [⟨rootVertex 0, rfl⟩]
  | n + 1 => (vertexList n).flatMap fun v => (List.finRange (m n)).map (vertexStep n v)

lemma vertexList_length (n : ℕ) : (vertexList n).length = M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hflat : ∀ (xs : List (LevelVertex 0 n)),
        (xs.flatMap fun v => (List.finRange (m n)).map (vertexStep n v)).length =
          xs.length * m n := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as iha =>
        simp [List.flatMap_cons, iha, Nat.add_mul, Nat.add_comm]
    rw [vertexList, hflat, ih, M]

lemma mem_vertexList (n : ℕ) (v : LevelVertex 0 n) : v ∈ vertexList n := by
  induction n with
  | zero =>
    have hv_eq : v = ⟨rootVertex 0, rfl⟩ :=
      Subtype.ext (Subtype.ext (List.eq_nil_of_length_eq_zero v.2))
    rw [hv_eq, vertexList]
    exact List.mem_cons_self ..
  | succ n ih =>
    rw [vertexList]
    have hvlen : v.1.1.length = n + 1 := v.2
    let vp : LevelVertex 0 n := ⟨⟨v.1.1.take n, fun i hi => by
        have hlt : i < v.1.1.length := by simp only [List.length_take] at hi; omega
        rw [List.getElem_take]
        exact v.1.2 i hlt⟩, by simp [hvlen]⟩
    let ilast : Fin (m n) := ⟨v.1.1[n]'(by omega), by
        have h := v.1.2 n (by omega)
        simpa [mShift] using h⟩
    refine List.mem_flatMap.mpr ⟨vp, ih vp, List.mem_map.mpr ⟨ilast, List.mem_finRange ilast, ?_⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [vertexStep, snocVertex0, appendVertex0, singletonVertex, vp, ilast]
    have hdrop : v.1.1.drop n = [v.1.1[n]'(by omega)] := by
      have hlen : (v.1.1.drop n).length = 1 := by simp [hvlen]
      cases hd : v.1.1.drop n with
      | nil => simp [hd] at hlen
      | cons a rest =>
        have hrest : rest = [] := by simpa [hd] using hlen
        subst hrest
        have ha : a = v.1.1[n]'(by omega) := by
          have := congrArg (fun l => l[0]?) hd
          simp [hvlen] at this
          exact this.symm
        rw [ha]
    rw [← hdrop, List.take_append_drop]

lemma list_flatMap_getElem {α β : Type*} (xs : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = k) (i : ℕ) (hi : i < xs.length * k) (hk : 0 < k) :
    (xs.flatMap f)[i]'(by
      have hlen : (xs.flatMap f).length = xs.length * k := by
        clear hi
        induction xs with
        | nil => simp
        | cons a as iha =>
          simp [List.flatMap_cons, hf a (List.mem_cons_self ..),
            iha (fun x hx => hf x (List.mem_cons_of_mem a hx)), Nat.add_mul, Nat.add_comm]
      omega) =
    (f (xs[i / k]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))))[i % k]'(by
      rw [hf _ (List.getElem_mem _)]; exact Nat.mod_lt i hk) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as iha =>
    have hfa : (f a).length = k := hf a (List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by omega)]
      have hdiv : i / k = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % k = i := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · rw [List.getElem_append_right (by omega)]
      have hge : k ≤ i := Nat.le_of_not_lt hlt
      have hi' : i - k < as.length * k := by
        simp only [List.length_cons, Nat.add_mul, one_mul] at hi
        omega
      have hsub := iha (fun x hx => hf x (List.mem_cons_of_mem a hx)) (i - k) hi'
      have hdiv : i / k = (i - k) / k + 1 := by
        have := Nat.div_eq_sub_div hk hge
        omega
      have hmod : i % k = (i - k) % k := by
        have := Nat.mod_eq_sub_mod hge
        omega
      simpa [hfa, hdiv, hmod] using hsub

lemma evalAlt_levelWords_action :
    ∀ (n : ℕ) (w : AltWord 0) (idx : ℕ) (hidx : idx < M n) (u : Vertex (mShift n)),
      let v := (vertexList n)[idx]'(by rw [vertexList_length]; exact hidx)
      let g := evalAlt 0 w
      let gv : LevelVertex 0 n := levelActHom 0 n ⟨g, evalAlt_mem_G 0 w⟩ v
      let sec := (levelWords n w)[idx]'(by rw [levelWords_length]; exact hidx)
      g (appendVertex0 n v.1 v.2 u) = appendVertex0 n gv.1 gv.2 (evalAlt n sec u) := by
  intro n
  induction n with
  | zero =>
    intro w idx hidx u
    have h0 : idx = 0 := by simp [M] at hidx; omega
    subst h0
    dsimp only
    have hv0 : (vertexList 0)[0]'(by rw [vertexList_length]; exact hidx) = ⟨rootVertex 0, rfl⟩ := rfl
    have hw0 : (levelWords 0 w)[0]'(by rw [levelWords_length]; exact hidx) = w := rfl
    rw [hv0, hw0]
    have hgv : (levelActHom 0 0 ⟨evalAlt 0 w, evalAlt_mem_G 0 w⟩ ⟨rootVertex 0, rfl⟩).1.1 = [] :=
      List.eq_nil_of_length_eq_zero
        (levelActHom 0 0 ⟨evalAlt 0 w, evalAlt_mem_G 0 w⟩ ⟨rootVertex 0, rfl⟩).2
    have hu : appendVertex0 0 (rootVertex 0) rfl u = u := Subtype.ext rfl
    rw [hu]
    apply Subtype.ext
    simp [appendVertex0, hgv]
  | succ n ih =>
    intro w idx hidx u
    have hmn : 0 < m n := m_pos n
    let q : ℕ := idx / m n
    let r : ℕ := idx % m n
    have hq : q < M n := Nat.div_lt_of_lt_mul (by simpa [M, Nat.mul_comm] using hidx)
    have hr : r < m n := Nat.mod_lt idx hmn
    have hv_eq : (vertexList (n + 1))[idx]'(by rw [vertexList_length]; exact hidx) =
        vertexStep n ((vertexList n)[q]'(by rw [vertexList_length]; exact hq)) ⟨r, hr⟩ := by
      simp only [vertexList]
      have h1 := list_flatMap_getElem (vertexList n)
        (fun v => (List.finRange (m n)).map (vertexStep n v))
        (m n) (fun _ _ => by simp) idx (by rw [vertexList_length]; exact hidx) hmn
      simpa [q, r] using h1
    have hw_eq : (levelWords (n + 1) w)[idx]'(by rw [levelWords_length]; exact hidx) =
        sectionsAlt n ((levelWords n w)[q]'(by rw [levelWords_length]; exact hq)) ⟨r, hr⟩ := by
      simp only [levelWords]
      have h1 := list_flatMap_getElem (levelWords n w)
        (fun u => (List.finRange (m n)).map (sectionsAlt n u))
        (m n) (fun _ _ => by simp) idx (by rw [levelWords_length]; exact hidx) hmn
      simpa [q, r] using h1
    set vq := (vertexList n)[q]'(by rw [vertexList_length]; exact hq)
    set secq := (levelWords n w)[q]'(by rw [levelWords_length]; exact hq)
    set gvq : LevelVertex 0 n := levelActHom 0 n ⟨evalAlt 0 w, evalAlt_mem_G 0 w⟩ vq
    rw [hv_eq, hw_eq]
    dsimp only [vertexStep]
    rw [appendVertex0_snoc, ih w q hq (consVertex n ⟨r, hr⟩ u),
      g_consVertex (isTreeAut_of_mem_G (evalAlt_mem_G n secq)),
      ← evalAlt_sectionsAlt n secq ⟨r, hr⟩]
    have hgv_snoc : (levelActHom 0 (n + 1) ⟨evalAlt 0 w, evalAlt_mem_G 0 w⟩
        ⟨snocVertex0 n vq.1 vq.2 ⟨r, hr⟩, snocVertex0_length n vq.1 vq.2 ⟨r, hr⟩⟩).1 =
        snocVertex0 n gvq.1 gvq.2 (rootPerm (isTreeAut_of_mem_G (evalAlt_mem_G n secq)) ⟨r, hr⟩) := by
      change evalAlt 0 w (appendVertex0 n vq.1 vq.2 (singletonVertex n ⟨r, hr⟩)) = _
      rw [ih w q hq (singletonVertex n ⟨r, hr⟩),
        g_singletonVertex (isTreeAut_of_mem_G (evalAlt_mem_G n secq)) ⟨r, hr⟩]
      rfl
    apply Subtype.ext
    simp only [hgv_snoc, appendVertex0_snoc]
    rfl

lemma evalAlt_eq_of_top_and_levelWords (n : ℕ) (w₁ w₂ : AltWord 0)
    (htop : levelActHom 0 n ⟨evalAlt 0 w₁, evalAlt_mem_G 0 w₁⟩ =
            levelActHom 0 n ⟨evalAlt 0 w₂, evalAlt_mem_G 0 w₂⟩)
    (hsec : levelWords n w₁ = levelWords n w₂) :
    evalAlt 0 w₁ = evalAlt 0 w₂ := by
  ext x : 1
  by_cases hlt : x.1.length < n
  · rcases exists_extension_of_le 0 n x (le_of_lt hlt) with ⟨v, hv, hpref⟩
    have hv_eq : evalAlt 0 w₁ v = evalAlt 0 w₂ v := by
      have := congrArg (fun p : Equiv.Perm (LevelVertex 0 n) => (p ⟨v, hv⟩).1) htop
      exact this
    have hp1 := (isTreeAut_of_mem_G (evalAlt_mem_G 0 w₁) x v).2.mp hpref
    have hp2 := (isTreeAut_of_mem_G (evalAlt_mem_G 0 w₂) x v).2.mp hpref
    rw [hv_eq] at hp1
    have hl1 := (isTreeAut_of_mem_G (evalAlt_mem_G 0 w₁) x v).1
    have hl2 := (isTreeAut_of_mem_G (evalAlt_mem_G 0 w₂) x v).1
    apply Subtype.ext
    rcases hp1 with ⟨t₁, ht₁⟩
    rcases hp2 with ⟨t₂, ht₂⟩
    have htake1 : (evalAlt 0 w₂ v).1.take x.1.length = (evalAlt 0 w₁ x).1 := by
      rw [← ht₁, List.take_left' hl1]
    have htake2 : (evalAlt 0 w₂ v).1.take x.1.length = (evalAlt 0 w₂ x).1 := by
      rw [← ht₂, List.take_left' hl2]
    rw [← htake1, htake2]
  · have hge : n ≤ x.1.length := Nat.le_of_not_lt hlt
    let v : LevelVertex 0 n := ⟨⟨x.1.take n, fun i hi => by
        have hi' : i < x.1.length := by simp only [List.length_take] at hi; omega
        rw [List.getElem_take]; exact x.2 i hi'⟩, by simp [hge]⟩
    let u : Vertex (mShift n) := ⟨x.1.drop n, fun i hi => by
        have hi' : n + i < x.1.length := by simp only [List.length_drop] at hi; omega
        rw [List.getElem_drop]
        have hx2 := x.2 (n + i) hi'
        simp only [mShift] at hx2 ⊢
        have heq : i + n = n + i := by omega
        rwa [heq]⟩
    have hx_eq : x = appendVertex0 n v.1 v.2 u := by
      apply Subtype.ext
      simp [appendVertex0, v, u, List.take_append_drop]
    have hmem : v ∈ vertexList n := mem_vertexList n v
    rcases List.getElem_of_mem hmem with ⟨idx, hidx_len, hidx_eq⟩
    have hidx : idx < M n := by rwa [vertexList_length] at hidx_len
    rw [hx_eq, ← hidx_eq]
    have h1 := evalAlt_levelWords_action n w₁ idx hidx u
    have h2 := evalAlt_levelWords_action n w₂ idx hidx u
    dsimp only at h1 h2
    rw [h1, h2]
    have hgv : levelActHom 0 n ⟨evalAlt 0 w₁, evalAlt_mem_G 0 w₁⟩
        ((vertexList n)[idx]'(by rw [vertexList_length]; exact hidx)) =
        levelActHom 0 n ⟨evalAlt 0 w₂, evalAlt_mem_G 0 w₂⟩
        ((vertexList n)[idx]'(by rw [vertexList_length]; exact hidx)) := by
      rw [htop]
    have hsec_eq : (levelWords n w₁)[idx]'(by rw [levelWords_length]; exact hidx) =
        (levelWords n w₂)[idx]'(by rw [levelWords_length]; exact hidx) := by
      simp [hsec]
    rw [hsec_eq]
    apply Subtype.ext
    simp [appendVertex0, hgv]

/-! Generating-function bound on L1-ball in ℕ^D -/

def natL1Ball (D r : ℕ) : Finset (Fin D → Fin (r + 1)) :=
  Finset.univ.filter (fun f => ∑ i : Fin D, (f i).1 ≤ r)

lemma card_natL1Ball_le (D r : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ((natL1Ball D r).card : ℝ) ≤ (1 + θ) ^ r * ((1 + θ) / θ) ^ D := by
  have h1θ : 0 < 1 + θ := by linarith
  let u : ℝ := (1 + θ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr h1θ
  have hu_lt1 : u < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1mu : 1 - u = θ / (1 + θ) := by
    dsimp only [u]
    field_simp [ne_of_gt h1θ]
    ring
  have h1mu_pos : 0 < 1 - u := by linarith
  have hsum_single : ∑ k : Fin (r + 1), u ^ k.1 ≤ (1 + θ) / θ := by
    rw [Fin.sum_univ_eq_sum_range (fun k => u ^ k) (r + 1), geom_sum_eq (ne_of_lt hu_lt1)]
    have hnum : u ^ (r + 1) - 1 ≤ 0 := by
      have : u ^ (r + 1) ≤ 1 := pow_le_one₀ (le_of_lt hu_pos) (le_of_lt hu_lt1)
      linarith
    have hden : u - 1 < 0 := by linarith
    calc (u ^ (r + 1) - 1) / (u - 1)
        = (1 - u ^ (r + 1)) / (1 - u) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
      _ ≤ 1 / (1 - u) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt h1mu_pos)
          have : 0 ≤ u ^ (r + 1) := pow_nonneg (le_of_lt hu_pos) _
          linarith
      _ = (1 + θ) / θ := by
          rw [h1mu, one_div_div]
  have hweighted : ((natL1Ball D r).card : ℝ) * u ^ r ≤ ((1 + θ) / θ) ^ D := by
    calc ((natL1Ball D r).card : ℝ) * u ^ r
        = ∑ _f ∈ natL1Ball D r, u ^ r := by simp
      _ ≤ ∑ f ∈ natL1Ball D r, u ^ (∑ i : Fin D, (f i).1) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hle : ∑ i : Fin D, (f i).1 ≤ r := (Finset.mem_filter.mp hf).2
          exact pow_le_pow_of_le_one (le_of_lt hu_pos) (le_of_lt hu_lt1) hle
      _ ≤ ∑ f : Fin D → Fin (r + 1), u ^ (∑ i : Fin D, (f i).1) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun f => pow_nonneg (le_of_lt hu_pos) _
      _ = ∑ f : Fin D → Fin (r + 1), ∏ i : Fin D, u ^ (f i).1 := by
          congr 1; funext f; rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ _i : Fin D, ∑ k : Fin (r + 1), u ^ k.1 := by
          rw [Fintype.prod_sum]
      _ ≤ ∏ _i : Fin D, ((1 + θ) / θ) := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ =>
            pow_nonneg (le_of_lt hu_pos) _) (fun _ _ => hsum_single)
      _ = ((1 + θ) / θ) ^ D := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hur_pos : 0 < u ^ r := pow_pos hu_pos r
  have hur_inv : (u ^ r)⁻¹ = (1 + θ) ^ r := by
    simp [u, inv_pow]
  calc ((natL1Ball D r).card : ℝ)
      = ((natL1Ball D r).card : ℝ) * u ^ r * (u ^ r)⁻¹ := by
        field_simp [ne_of_gt hur_pos]
    _ ≤ ((1 + θ) / θ) ^ D * (u ^ r)⁻¹ :=
        mul_le_mul_of_nonneg_right hweighted (inv_nonneg.mpr (le_of_lt hur_pos))
    _ = (1 + θ) ^ r * ((1 + θ) / θ) ^ D := by
        rw [hur_inv, mul_comm]

/-! Decoding lists of AltWord L from fixed-size codes (with L = 5*q + 1, m L = 3) -/

def splitByLens {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | len :: lens, xs => xs.take len :: splitByLens lens (xs.drop len)

lemma splitByLens_flatMap {α : Type*} (ls : List (List α)) (pad : List α) :
    splitByLens (ls.map List.length) (ls.flatten ++ pad) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, splitByLens,
      List.take_left, List.drop_left, ih]

lemma int_eq_of_sign_natAbs {z₁ z₂ : ℤ}
    (hs : decide (z₁ < 0) = decide (z₂ < 0)) (ha : z₁.natAbs = z₂.natAbs) : z₁ = z₂ := by
  by_cases h1 : z₁ < 0
  · have h2 : z₂ < 0 := by simpa [h1] using hs.symm
    omega
  · have h2 : ¬ z₂ < 0 := by simpa [h1] using hs.symm
    omega

lemma wordBall_ncard_level_bound (q r : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    let L : ℕ := 5 * q + 1
    let T : ℕ := (2 ^ q * r + K_nat q) / 3 ^ q
    let P : ℕ := Nat.card (Equiv.Perm (LevelVertex 0 L))
    ((wordBall (S0 : Set (G 0)) r).ncard : ℝ) ≤
      (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L *
        (1 + θ) ^ r * (12 * ((1 + θ) / θ) ^ 2) ^ T := by
  intro L T P
  have hmL : m L = 3 := m_mul_five_add_one q
  letI : Fintype (Equiv.Perm (LevelVertex 0 L)) := Fintype.ofFinite _
  let Code : Type :=
    Equiv.Perm (LevelVertex 0 L) ×
    (Fin (M L) → ZMod (m L)) ×
    (Fin (M L) → Fin (T + 1)) ×
    (Fin T → ZMod (m L)) ×
    (Fin T → Bool × Bool) ×
    {f : Fin (2 * T) → Fin (r + 1) // f ∈ natL1Ball (2 * T) r}
  -- Map each g ∈ wordBall S0 r to Code
  have hex : ∀ g : G 0, g ∈ wordBall (S0 : Set (G 0)) r →
      ∃ w : AltWord 0, evalAlt 0 w = g.1 ∧ syllables w ≤ r ∧ weight w ≤ r :=
    fun g hg => exists_altWord_of_mem_wordBall r g hg
  let encode : {g : G 0 // g ∈ wordBall (S0 : Set (G 0)) r} → Code := fun ⟨g, hg⟩ =>
    let w := Classical.choose (hex g hg)
    let hw := Classical.choose_spec (hex g hg)
    let ws := levelWords L w
    have hws_len : ws.length = M L := levelWords_length L w
    have htotSyl : totalSyl L w ≤ T := by
      have h1 : totalSyl L w ≤ totalSyl (5 * q) w := totalSyl_antitone (by dsimp only [L]; omega) w
      have h2 := iterated_contraction q w
      have hwsyl : syllables w ≤ r := hw.2.1
      have h3 : 3 ^ q * totalSyl L w ≤ 2 ^ q * r + K_nat q := by
        calc 3 ^ q * totalSyl L w ≤ 3 ^ q * totalSyl (5 * q) w := Nat.mul_le_mul_left _ h1
          _ ≤ 2 ^ q * syllables w + K_nat q := h2
          _ ≤ 2 ^ q * r + K_nat q := Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ q) hwsyl) _
      dsimp only [T]
      exact (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 3) q)).mpr (by rwa [Nat.mul_comm])
    have htotWt : totalWeight L w ≤ r := le_trans (totalWeight_le L w) hw.2.2
    let top := levelActHom 0 L g
    let a0s : Fin (M L) → ZMod (m L) := fun i => (ws[i.1]'(by omega)).a0
    let lens : Fin (M L) → Fin (T + 1) := fun i =>
      ⟨(ws[i.1]'(by omega)).pairs.length, by
        have hle : (ws[i.1]'(by omega)).pairs.length ≤ totalSyl L w := by
          have hmem : syllables (ws[i.1]'(by omega)) ∈ ws.map syllables :=
            List.mem_map_of_mem (List.getElem_mem _)
          exact List.le_sum_of_mem hmem
        exact Nat.lt_succ_of_le (le_trans hle htotSyl)⟩
    let flat := (ws.map (fun u => u.pairs)).flatten
    have hflat_len : flat.length ≤ T := by
      have : flat.length = totalSyl L w := by
        dsimp only [flat, ws, totalSyl]
        rw [List.length_flatten, List.map_map]
        rfl
      omega
    let pad : List ((ℤ × ℤ) × ZMod (m L)) := List.replicate (T - flat.length) ((0, 0), 0)
    let padded := flat ++ pad
    have hpadded_len : padded.length = T := by
      simp [padded, pad, hflat_len]
    let asVec : Fin T → ZMod (m L) := fun j => (padded[j.1]'(by omega)).2
    let signsVec : Fin T → Bool × Bool := fun j =>
      let b := (padded[j.1]'(by omega)).1
      (decide (b.1 < 0), decide (b.2 < 0))
    have hpad_wt : (padded.map (fun p => bNorm p.1)).sum ≤ r := by
      have h1 : (pad.map (fun p => bNorm p.1)).sum = 0 := by
        simp [pad, bNorm]
      have h2 : (flat.map (fun p => bNorm p.1)).sum = totalWeight L w := by
        dsimp only [flat, ws, totalWeight]
        rw [List.map_flatten, list_sum_flatten, List.map_map, List.map_map]
        rfl
      simp [padded, h1, h2, htotWt]
    let magNat : Fin (2 * T) → ℕ := fun idx =>
      let j : ℕ := idx.1 / 2
      have hj : j < T := Nat.div_lt_of_lt_mul (by omega)
      let b := (padded[j]'(by omega)).1
      if idx.1 % 2 = 0 then b.1.natAbs else b.2.natAbs
    have hmag_sum : ∑ idx : Fin (2 * T), magNat idx ≤ r := by
      have hsum_eq : ∑ idx : Fin (2 * T), magNat idx =
          ∑ j : Fin T, bNorm (padded[j.1]'(by omega)).1 := by
        have hpair : ∀ k : ℕ, (hk : k ≤ T) →
            ∑ idx ∈ Finset.range (2 * k),
              (if h : idx / 2 < T then
                if idx % 2 = 0 then (padded[idx / 2]'(by omega)).1.1.natAbs
                else (padded[idx / 2]'(by omega)).1.2.natAbs
              else 0) =
            ∑ j ∈ Finset.range k,
              (if hj : j < T then bNorm (padded[j]'(by omega)).1 else 0) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
            rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              ih (by omega)]
            have hk_lt : k < T := hk
            have hd1 : (2 * k) / 2 = k := by omega
            have hm1 : (2 * k) % 2 = 0 := by omega
            have hd2 : (2 * k + 1) / 2 = k := by omega
            have hm2 : (2 * k + 1) % 2 = 1 := by omega
            simp only [hd1, hm1, hd2, hm2, hk_lt, ↓reduceDIte, ↓reduceIte,
              show (1 : ℕ) ≠ 0 by decide, bNorm]
            omega
        have h1 := hpair T le_rfl
        have hL : ∑ idx : Fin (2 * T), magNat idx =
            ∑ idx ∈ Finset.range (2 * T),
              (if h : idx / 2 < T then
                if idx % 2 = 0 then (padded[idx / 2]'(by omega)).1.1.natAbs
                else (padded[idx / 2]'(by omega)).1.2.natAbs
              else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hlt : idx.1 / 2 < T := Nat.div_lt_of_lt_mul (by omega)
          simp [magNat, hlt]
        have hR : ∑ j : Fin T, bNorm (padded[j.1]'(by omega)).1 =
            ∑ j ∈ Finset.range T,
              (if hj : j < T then bNorm (padded[j]'(by omega)).1 else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => by simp [j.2]
        rw [hL, hR, h1]
      rw [hsum_eq]
      have hlist_sum : (padded.map (fun p => bNorm p.1)).sum =
          ∑ j : Fin T, bNorm (padded[j.1]'(by omega)).1 := by
        have hfn : padded = List.ofFn (fun j : Fin T => padded[j.1]'(by omega)) := by
          apply List.ext_getElem
          · simp [hpadded_len]
          · intro i h₁ h₂; simp
        conv_lhs => rw [hfn, List.map_ofFn, List.sum_ofFn]
        rfl
      omega
    let magsVec : Fin (2 * T) → Fin (r + 1) := fun idx =>
      ⟨magNat idx, by
        have hle : magNat idx ≤ ∑ i : Fin (2 * T), magNat i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
        omega⟩
    have hmags_mem : magsVec ∈ natL1Ball (2 * T) r := by
      simp only [natL1Ball, Finset.mem_filter, Finset.mem_univ, true_and, magsVec]
      exact hmag_sum
    (top, a0s, lens, asVec, signsVec, ⟨magsVec, hmags_mem⟩)
  have hencode_inj : Function.Injective encode := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    apply Subtype.ext
    apply Subtype.ext
    set w₁ := Classical.choose (hex g₁ hg₁)
    set w₂ := Classical.choose (hex g₂ hg₂)
    have hw₁ := Classical.choose_spec (hex g₁ hg₁)
    have hw₂ := Classical.choose_spec (hex g₂ hg₂)
    have htop : levelActHom 0 L g₁ = levelActHom 0 L g₂ := congrArg Prod.fst heq
    have ha0s : (encode ⟨g₁, hg₁⟩).2.1 = (encode ⟨g₂, hg₂⟩).2.1 :=
      congrArg (fun x => x.2.1) heq
    have hlens : (encode ⟨g₁, hg₁⟩).2.2.1 = (encode ⟨g₂, hg₂⟩).2.2.1 :=
      congrArg (fun x => x.2.2.1) heq
    have has : (encode ⟨g₁, hg₁⟩).2.2.2.1 = (encode ⟨g₂, hg₂⟩).2.2.2.1 :=
      congrArg (fun x => x.2.2.2.1) heq
    have hsigns : (encode ⟨g₁, hg₁⟩).2.2.2.2.1 = (encode ⟨g₂, hg₂⟩).2.2.2.2.1 :=
      congrArg (fun x => x.2.2.2.2.1) heq
    have hmags : (encode ⟨g₁, hg₁⟩).2.2.2.2.2.1 = (encode ⟨g₂, hg₂⟩).2.2.2.2.2.1 :=
      congrArg (fun x => x.2.2.2.2.2.1) heq
    -- Recover padded₁ = padded₂
    set ws₁ := levelWords L w₁
    set ws₂ := levelWords L w₂
    have hws₁_len : ws₁.length = M L := levelWords_length L w₁
    have hws₂_len : ws₂.length = M L := levelWords_length L w₂
    set flat₁ := (ws₁.map (fun u => u.pairs)).flatten
    set flat₂ := (ws₂.map (fun u => u.pairs)).flatten
    have hflat₁_len : flat₁.length ≤ T := by
      have hfl : flat₁.length = totalSyl L w₁ := by
        dsimp only [flat₁, ws₁, totalSyl]
        rw [List.length_flatten, List.map_map]
        rfl
      have h1 : totalSyl L w₁ ≤ totalSyl (5 * q) w₁ := totalSyl_antitone (by dsimp only [L]; omega) w₁
      have h2 := iterated_contraction q w₁
      have hw1syl : syllables w₁ ≤ r := hw₁.2.1
      have h3 : 3 ^ q * totalSyl L w₁ ≤ 2 ^ q * r + K_nat q := by
        calc 3 ^ q * totalSyl L w₁ ≤ 3 ^ q * totalSyl (5 * q) w₁ := Nat.mul_le_mul_left _ h1
          _ ≤ 2 ^ q * syllables w₁ + K_nat q := h2
          _ ≤ 2 ^ q * r + K_nat q := Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ q) hw1syl) _
      have h4 : totalSyl L w₁ ≤ T :=
        (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 3) q)).mpr (by rwa [Nat.mul_comm])
      omega
    have hflat₂_len : flat₂.length ≤ T := by
      have hfl : flat₂.length = totalSyl L w₂ := by
        dsimp only [flat₂, ws₂, totalSyl]
        rw [List.length_flatten, List.map_map]
        rfl
      have h1 : totalSyl L w₂ ≤ totalSyl (5 * q) w₂ := totalSyl_antitone (by dsimp only [L]; omega) w₂
      have h2 := iterated_contraction q w₂
      have hw2syl : syllables w₂ ≤ r := hw₂.2.1
      have h3 : 3 ^ q * totalSyl L w₂ ≤ 2 ^ q * r + K_nat q := by
        calc 3 ^ q * totalSyl L w₂ ≤ 3 ^ q * totalSyl (5 * q) w₂ := Nat.mul_le_mul_left _ h1
          _ ≤ 2 ^ q * syllables w₂ + K_nat q := h2
          _ ≤ 2 ^ q * r + K_nat q := Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ q) hw2syl) _
      have h4 : totalSyl L w₂ ≤ T :=
        (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 3) q)).mpr (by rwa [Nat.mul_comm])
      omega
    let pad₁ := List.replicate (T - flat₁.length) (((0 : ℤ), (0 : ℤ)), (0 : ZMod (m L)))
    let pad₂ := List.replicate (T - flat₂.length) (((0 : ℤ), (0 : ℤ)), (0 : ZMod (m L)))
    have hpadded_eq : flat₁ ++ pad₁ = flat₂ ++ pad₂ := by
      apply List.ext_getElem
      · simp [pad₁, pad₂, hflat₁_len, hflat₂_len]
      · intro j hj₁ hj₂
        have hjT : j < T := by simp [pad₁, hflat₁_len] at hj₁; omega
        have ha_j := congrFun has ⟨j, hjT⟩
        have hs_j := congrFun hsigns ⟨j, hjT⟩
        have hm0 := congrArg Fin.val (congrFun hmags ⟨2 * j, by omega⟩)
        have hm1 := congrArg Fin.val (congrFun hmags ⟨2 * j + 1, by omega⟩)
        dsimp only [encode] at ha_j hs_j hm0 hm1
        have hd0 : (2 * j) / 2 = j := by omega
        have hr0 : (2 * j) % 2 = 0 := by omega
        have hd1 : (2 * j + 1) / 2 = j := by omega
        have hr1 : (2 * j + 1) % 2 = 1 := by omega
        simp only [hd0, hr0, ↓reduceIte] at hm0
        simp only [hd1, hr1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hm1
        have hs1 : decide ((flat₁ ++ pad₁)[j].1.1 < 0) = decide ((flat₂ ++ pad₂)[j].1.1 < 0) :=
          congrArg Prod.fst hs_j
        have hs2 : decide ((flat₁ ++ pad₁)[j].1.2 < 0) = decide ((flat₂ ++ pad₂)[j].1.2 < 0) :=
          congrArg Prod.snd hs_j
        have hb1 := int_eq_of_sign_natAbs hs1 hm0
        have hb2 := int_eq_of_sign_natAbs hs2 hm1
        exact Prod.ext (Prod.ext hb1 hb2) ha_j
    -- Recover ws₁.map (·.pairs.length) = ws₂.map (·.pairs.length)
    have hmap_len_eq : (ws₁.map (fun u => u.pairs)).map List.length =
        (ws₂.map (fun u => u.pairs)).map List.length := by
      apply List.ext_getElem
      · simp [hws₁_len, hws₂_len]
      · intro i hi₁ hi₂
        have hiM : i < M L := by simp [hws₁_len] at hi₁; omega
        have hli := congrArg Fin.val (congrFun hlens ⟨i, hiM⟩)
        simpa [encode] using hli
    have hmap_pairs_eq : ws₁.map (fun u => u.pairs) = ws₂.map (fun u => u.pairs) := by
      rw [← splitByLens_flatMap (ws₁.map (fun u => u.pairs)) pad₁,
          ← splitByLens_flatMap (ws₂.map (fun u => u.pairs)) pad₂,
          hmap_len_eq, hpadded_eq]
    have hws_eq : ws₁ = ws₂ := by
      apply List.ext_getElem
      · rw [hws₁_len, hws₂_len]
      · intro i hi₁ hi₂
        have hiM : i < M L := by rwa [hws₁_len] at hi₁
        have ha0_i := congrFun ha0s ⟨i, hiM⟩
        dsimp only [encode] at ha0_i
        have hp_i : (ws₁[i]'hi₁).pairs = (ws₂[i]'hi₂).pairs := by
          have := congrArg (fun l => l[i]?) hmap_pairs_eq
          simp [hi₁, hi₂] at this
          exact this
        cases hw1i : ws₁[i]'hi₁
        cases hw2i : ws₂[i]'hi₂
        rw [hw1i, hw2i] at ha0_i hp_i
        simp only at ha0_i hp_i
        rw [ha0_i, hp_i]
    have htop' : levelActHom 0 L ⟨evalAlt 0 w₁, evalAlt_mem_G 0 w₁⟩ =
        levelActHom 0 L ⟨evalAlt 0 w₂, evalAlt_mem_G 0 w₂⟩ := by
      have hg1 : (⟨evalAlt 0 w₁, evalAlt_mem_G 0 w₁⟩ : G 0) = g₁ := Subtype.ext hw₁.1
      have hg2 : (⟨evalAlt 0 w₂, evalAlt_mem_G 0 w₂⟩ : G 0) = g₂ := Subtype.ext hw₂.1
      rw [hg1, hg2, htop]
    rw [← hw₁.1, ← hw₂.1]
    exact evalAlt_eq_of_top_and_levelWords L w₁ w₂ htop' hws_eq
  -- Bound ncard by Fintype.card Code
  have hncard_le : (wordBall (S0 : Set (G 0)) r).ncard ≤ Fintype.card Code := by
    have h1 : (wordBall (S0 : Set (G 0)) r).ncard =
        Nat.card {g : G 0 // g ∈ wordBall (S0 : Set (G 0)) r} :=
      (Nat.card_coe_set_eq _).symm
    rw [h1, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective encode hencode_inj
  have hcard_code : (Fintype.card Code : ℝ) =
      (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L * 3 ^ T * 4 ^ T *
        ((natL1Ball (2 * T) r).card : ℝ) := by
    have hcard_perm : Fintype.card (Equiv.Perm (LevelVertex 0 L)) = P :=
      (Nat.card_eq_fintype_card).symm
    have hcard_zmod : Fintype.card (ZMod (m L)) = 3 := by
      rw [ZMod.card, hmL]
    have hcard_bool2 : Fintype.card (Bool × Bool) = 4 := by decide
    have hcard_ball : Fintype.card {f : Fin (2 * T) → Fin (r + 1) // f ∈ natL1Ball (2 * T) r} =
        (natL1Ball (2 * T) r).card := Fintype.card_coe (natL1Ball (2 * T) r)
    have hnat : Fintype.card Code =
        P * 3 ^ M L * (T + 1) ^ M L * 3 ^ T * 4 ^ T * (natL1Ball (2 * T) r).card := by
      simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        hcard_perm, hcard_zmod, hcard_bool2, hcard_ball]
      ring
    rw [hnat]
    push_cast
    ring
  have hball := card_natL1Ball_le (2 * T) r hθ
  have hpow2 : ((1 + θ) / θ) ^ (2 * T) = (((1 + θ) / θ) ^ 2) ^ T := by rw [pow_mul]
  calc ((wordBall (S0 : Set (G 0)) r).ncard : ℝ)
      ≤ (Fintype.card Code : ℝ) := by exact_mod_cast hncard_le
    _ = (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L * 3 ^ T * 4 ^ T *
          ((natL1Ball (2 * T) r).card : ℝ) := hcard_code
    _ ≤ (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L * 3 ^ T * 4 ^ T *
          ((1 + θ) ^ r * ((1 + θ) / θ) ^ (2 * T)) := by
        apply mul_le_mul_of_nonneg_left hball
        positivity
    _ = (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L *
          (1 + θ) ^ r * (12 * ((1 + θ) / θ) ^ 2) ^ T := by
        rw [hpow2]
        have h12 : (3 : ℝ) ^ T * (4 : ℝ) ^ T * (((1 + θ) / θ) ^ 2) ^ T =
            (12 * ((1 + θ) / θ) ^ 2) ^ T := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        calc (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L * 3 ^ T * 4 ^ T *
              ((1 + θ) ^ r * (((1 + θ) / θ) ^ 2) ^ T)
            = (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L * (1 + θ) ^ r *
              (3 ^ T * 4 ^ T * (((1 + θ) / θ) ^ 2) ^ T) := by ring
          _ = (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L *
              (1 + θ) ^ r * (12 * ((1 + θ) / θ) ^ 2) ^ T := by rw [h12]

lemma poly_le_exp_eventually (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (mDeg : ℕ)
    {a : ℝ} (ha : 1 < a) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → B * ((r : ℝ) + D) ^ mDeg ≤ a ^ r := by
  let δ : ℝ := a - 1
  have hδ : 0 < δ := by linarith
  let k : ℕ := mDeg + 1
  -- Lower bound: for r ≥ 2*k, a^r = (1+δ)^r ≥ choose r k * δ^k ≥ (r/2)^k / k! * δ^k
  have hchoose_lb : ∀ r : ℕ, 2 * k ≤ r →
      (((r : ℝ) / 2) ^ k / (Nat.factorial k : ℝ)) * δ ^ k ≤ a ^ r := by
    intro r hr
    have hbin : (Nat.choose r k : ℝ) * δ ^ k ≤ a ^ r := by
      have ha_eq : a = δ + 1 := by simp [δ]
      rw [ha_eq, add_pow]
      have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i => δ ^ i * 1 ^ (r - i) * (Nat.choose r i : ℝ))
        (fun i _ => by positivity) hmem
      simp only [one_pow, mul_one] at hle ⊢
      linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hdesc : (r - k) ^ k ≤ Nat.descFactorial r k := by
      have haux : ∀ j : ℕ, j ≤ k → (r - k) ^ j ≤ Nat.descFactorial r j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Nat.descFactorial_succ]
          exact Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.le_of_succ_le hj) r)
            (ih (Nat.le_of_succ_le hj))
      exact haux k le_rfl
    have hch : (r - k) ^ k ≤ Nat.choose r k * Nat.factorial k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact hdesc
    have hhalf : (r : ℝ) / 2 ≤ ((r - k : ℕ) : ℝ) := by
      have hkr : k ≤ r := by omega
      rw [Nat.cast_sub hkr]
      have : (2 * k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hpow_le : ((r : ℝ) / 2) ^ k ≤ ((r - k : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hhalf k
    have hch_r : ((r - k : ℕ) : ℝ) ^ k ≤ (Nat.choose r k : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast hch
    have hdiv : ((r : ℝ) / 2) ^ k / (Nat.factorial k : ℝ) ≤ (Nat.choose r k : ℝ) :=
      (div_le_iff₀ hfac_pos).mpr (le_trans hpow_le hch_r)
    have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg (le_of_lt hδ) k)
    exact le_trans hmul hbin
  let coeff : ℝ := (1 / 2) ^ k / (Nat.factorial k : ℝ) * δ ^ k
  have hcoeff_pos : 0 < coeff := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B * 2 ^ mDeg / coeff)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt D
  refine ⟨max (max (2 * k) (max N₁ N₂)) 1, fun r hr => ?_⟩
  have hr2k : 2 * k ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hrN1 : N₁ ≤ r := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr
  have hrN2 : N₂ ≤ r := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hD_le : D ≤ (r : ℝ) := le_trans (le_of_lt hN₂) (by exact_mod_cast hrN2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr1)
  have h1 : B * ((r : ℝ) + D) ^ mDeg ≤ B * (2 * (r : ℝ)) ^ mDeg := by
    apply mul_le_mul_of_nonneg_left _ hB
    exact pow_le_pow_left₀ (by linarith) (by linarith) mDeg
  have h2 : B * (2 * (r : ℝ)) ^ mDeg = (B * 2 ^ mDeg) * (r : ℝ) ^ mDeg := by
    rw [mul_pow]; ring
  have h3 : B * 2 ^ mDeg ≤ coeff * (r : ℝ) := by
    have hrN1' : B * 2 ^ mDeg / coeff < (r : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast hrN1)
    have := (div_lt_iff₀ hcoeff_pos).mp hrN1'
    linarith
  have h4 : (B * 2 ^ mDeg) * (r : ℝ) ^ mDeg ≤ coeff * (r : ℝ) ^ k := by
    calc (B * 2 ^ mDeg) * (r : ℝ) ^ mDeg
        ≤ (coeff * (r : ℝ)) * (r : ℝ) ^ mDeg :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg (le_of_lt hr_pos) mDeg)
      _ = coeff * (r : ℝ) ^ k := by simp [k, pow_succ']; ring
  have h5 : coeff * (r : ℝ) ^ k = (((r : ℝ) / 2) ^ k / (Nat.factorial k : ℝ)) * δ ^ k := by
    simp only [coeff, div_eq_mul_inv, mul_pow]
    ring
  calc B * ((r : ℝ) + D) ^ mDeg
      ≤ B * (2 * (r : ℝ)) ^ mDeg := h1
    _ = (B * 2 ^ mDeg) * (r : ℝ) ^ mDeg := h2
    _ ≤ coeff * (r : ℝ) ^ k := h4
    _ = (((r : ℝ) / 2) ^ k / (Nat.factorial k : ℝ)) * δ ^ k := h5
    _ ≤ a ^ r := hchoose_lb r hr2k

lemma subexp_growth_S0 :
    ∀ c : ℝ, 1 < c → ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      ((wordBall (S0 : Set (G 0)) r).ncard : ℝ) ≤ c ^ r := by
  intro c hc
  let θ : ℝ := min 1 ((c - 1) / 8)
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by linarith)
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθ_le8 : θ ≤ (c - 1) / 8 := min_le_right _ _
  let a : ℝ := 1 + θ
  have ha_gt1 : 1 < a := by linarith
  have ha3_le : a ^ 3 ≤ c := by
    have hθ2 : θ ^ 2 ≤ θ := by nlinarith
    have hθ3 : θ ^ 3 ≤ θ := by nlinarith
    calc a ^ 3 = 1 + 3 * θ + 3 * θ ^ 2 + θ ^ 3 := by simp [a]; ring
      _ ≤ 1 + 3 * θ + 3 * θ + θ := by linarith
      _ = 1 + 7 * θ := by ring
      _ ≤ c := by linarith
  let Q : ℝ := 12 * ((1 + θ) / θ) ^ 2
  have hQ_ge1 : 1 ≤ Q := by
    have h1 : 1 ≤ (1 + θ) / θ := by
      rw [le_div_iff₀ hθ_pos]; linarith
    have h2 : 1 ≤ ((1 + θ) / θ) ^ 2 := by nlinarith
    linarith
  -- Find n with Q ≤ a^n, then q with n * 2^q ≤ 3^q
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q ≤ a ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((Q - 1) / θ)
    refine ⟨n, ?_⟩
    have hbern : 1 + (n : ℝ) * θ ≤ a ^ n := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ θ) n
      simpa [a] using this
    have : Q - 1 < (n : ℝ) * θ := (div_lt_iff₀ hθ_pos).mp hn
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n * 2 ^ q ≤ 3 ^ q := by
    obtain ⟨q, hq⟩ := exists_nat_gt (2 * (n : ℝ))
    refine ⟨q, ?_⟩
    have hbern : 1 + (q : ℝ) * (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ q := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 / 2 : ℝ)) q
      have h2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rwa [h2] at h1
    have hn_le : (n : ℝ) ≤ (3 / 2 : ℝ) ^ q := by linarith
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)] at hn_le
    exact_mod_cast hn_le
  have hQ_pow : Q ^ (2 ^ q) ≤ a ^ (3 ^ q) := by
    calc Q ^ (2 ^ q) ≤ (a ^ n) ^ (2 ^ q) := pow_le_pow_left₀ (by linarith) hn _
      _ = a ^ (n * 2 ^ q) := by rw [← pow_mul]
      _ ≤ a ^ (3 ^ q) := pow_le_pow_right₀ (le_of_lt ha_gt1) hq
  let L : ℕ := 5 * q + 1
  let P : ℕ := Nat.card (Equiv.Perm (LevelVertex 0 L))
  let B : ℝ := (P : ℝ) * 3 ^ M L * Q ^ K_nat q
  have hB_nn : 0 ≤ B := by positivity
  let D : ℝ := (K_nat q + 1 : ℕ)
  obtain ⟨N, hN⟩ := poly_le_exp_eventually B D hB_nn (by positivity) (M L) ha_gt1
  refine ⟨N, fun r hr => ?_⟩
  let T : ℕ := (2 ^ q * r + K_nat q) / 3 ^ q
  have h3q_pos : 0 < 3 ^ q := pow_pos (by decide) q
  have hT_mul : 3 ^ q * T ≤ 2 ^ q * r + K_nat q := Nat.mul_div_le _ _
  have hT_le : T ≤ r + K_nat q := by
    have h23 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by decide) q
    have h1 : 2 ^ q * r ≤ 3 ^ q * r := Nat.mul_le_mul_right r h23
    have h2 : K_nat q ≤ 3 ^ q * K_nat q := Nat.le_mul_of_pos_left _ h3q_pos
    have h3 : 3 ^ q * T ≤ 3 ^ q * (r + K_nat q) := by
      calc 3 ^ q * T ≤ 2 ^ q * r + K_nat q := hT_mul
        _ ≤ 3 ^ q * r + 3 ^ q * K_nat q := Nat.add_le_add h1 h2
        _ = 3 ^ q * (r + K_nat q) := by ring
    exact Nat.le_of_mul_le_mul_left h3 h3q_pos
  have hQT : Q ^ T ≤ Q ^ K_nat q * a ^ r := by
    have hpow : (Q ^ T) ^ (3 ^ q) ≤ (Q ^ K_nat q * a ^ r) ^ (3 ^ q) := by
      calc (Q ^ T) ^ (3 ^ q) = Q ^ (3 ^ q * T) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ Q ^ (2 ^ q * r + K_nat q) := pow_le_pow_right₀ hQ_ge1 hT_mul
        _ = Q ^ K_nat q * (Q ^ (2 ^ q)) ^ r := by rw [pow_add, pow_mul, mul_comm]
        _ ≤ (Q ^ K_nat q) ^ (3 ^ q) * (a ^ (3 ^ q)) ^ r := by
            apply mul_le_mul
            · exact le_self_pow₀ (one_le_pow₀ hQ_ge1) (Nat.ne_of_gt h3q_pos)
            · exact pow_le_pow_left₀ (by positivity) hQ_pow r
            · positivity
            · positivity
        _ = (Q ^ K_nat q * a ^ r) ^ (3 ^ q) := by
            rw [mul_pow (Q ^ K_nat q) (a ^ r) (3 ^ q)]
            congr 1
            rw [← pow_mul a (3 ^ q) r, ← pow_mul a r (3 ^ q), Nat.mul_comm]
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt h3q_pos) (by positivity) hpow
  have hball := wordBall_ncard_level_bound q r hθ_pos
  dsimp only at hball
  have hTp1 : ((T + 1 : ℕ) : ℝ) ^ M L ≤ ((r : ℝ) + D) ^ M L := by
    apply pow_le_pow_left₀ (by positivity)
    have : T + 1 ≤ r + (K_nat q + 1) := by omega
    have hcast : ((T + 1 : ℕ) : ℝ) ≤ ((r + (K_nat q + 1) : ℕ) : ℝ) := by exact_mod_cast this
    simpa [D] using hcast
  have hpoly := hN r hr
  calc ((wordBall (S0 : Set (G 0)) r).ncard : ℝ)
      ≤ (P : ℝ) * 3 ^ M L * ((T + 1 : ℕ) : ℝ) ^ M L * a ^ r * Q ^ T := hball
    _ ≤ (P : ℝ) * 3 ^ M L * ((r : ℝ) + D) ^ M L * a ^ r * (Q ^ K_nat q * a ^ r) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left hTp1 (by positivity)
        · exact hQT
        · positivity
        · positivity
    _ = (B * ((r : ℝ) + D) ^ M L) * a ^ r * a ^ r := by
        simp only [B]; ring
    _ ≤ a ^ r * a ^ r * a ^ r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (a ^ 3) ^ r := by
        rw [← pow_add, ← pow_add, ← pow_mul]
        congr 1
        ring
    _ ≤ c ^ r := pow_le_pow_left₀ (by positivity) ha3_le r

lemma hasIntermediateGrowth_S0 : HasIntermediateGrowth (S0 : Set (G 0)) :=
  ⟨subexp_growth_S0, not_poly_growth_S0⟩

end MO363419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363419.main) := by
  intro hmain
  have hji := hmain MO363419.m MO363419.m_ge_two (MO363419.G 0)
    MO363419.isBranchGroup_G0 MO363419.S0 MO363419.closure_S0 MO363419.hasIntermediateGrowth_S0
  exact MO363419.not_isJustInfinite_G0 hji
