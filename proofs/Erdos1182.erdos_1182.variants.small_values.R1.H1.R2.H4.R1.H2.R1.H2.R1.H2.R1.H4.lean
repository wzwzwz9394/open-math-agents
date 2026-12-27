import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1_H4

open SimpleGraph Finset

private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private theorem edgeBit_symm (p i j : ℕ) : edgeBit p i j = edgeBit p j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [edgeBit, max_comm i j, min_comm i j, h1, h2]

private theorem edgeBit_self (p i : ℕ) : edgeBit p i i = false := by simp [edgeBit]

private def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

private theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have e : tb m n = Nat.beq (m >>> n % 2) 1 := rfl
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

private noncomputable def lorB (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.lor (f n) ih) N

private noncomputable def allB (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) N

private noncomputable def lorL (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

private noncomputable def fc {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

private theorem fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

private theorem lorb {a b s : ℕ} (h : (Nat.lor a b).testBit s = true) :
    a.testBit s = true ∨ b.testBit s = true := by
  have h' : (a ||| b).testBit s = true := h
  rwa [Nat.testBit_or, Bool.or_eq_true] at h'

private theorem landb {a b s : ℕ} (h : (Nat.land a b).testBit s = true) :
    a.testBit s = true ∧ b.testBit s = true := by
  have h' : (a &&& b).testBit s = true := h
  rwa [Nat.testBit_and, Bool.and_eq_true] at h'

private theorem lorB_spec {f : ℕ → ℕ} {N s : ℕ} :
    (lorB f N).testBit s = true ↔ ∃ n < N, (f n).testBit s = true := by
  induction N with
  | zero => simp [lorB]
  | succ n ih =>
    have e : lorB f (n + 1) = f n ||| lorB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases h : a = n
      · exact Or.inl (h ▸ c)
      · exact Or.inr ⟨a, by omega, c⟩

private theorem allB_spec {f : ℕ → Bool} {N : ℕ} (h : allB f N = true) : ∀ n < N, f n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ n ih =>
    have e : allB f (n + 1) = (f n && allB f n) := rfl
    rw [e, Bool.and_eq_true] at h
    intro a ha
    by_cases h' : a = n
    · exact h' ▸ h.1
    · exact ih h.2 a (by omega)

private theorem lorL_spec {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : (lorL f l).testBit s = true) :
    ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons a t ih =>
    rcases lorb (show (Nat.lor (f a) (lorL f t)).testBit s = true from h) with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hh⟩ := ih h
      exact ⟨b, by simp [hb], hh⟩

private theorem condb {c : Bool} {x s : ℕ} (h : (cond c x 0).testBit s = true) :
    c = true ∧ x.testBit s = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem one_bit (u v : ℕ) : (Nat.shiftLeft 1 u).testBit v = decide (u = v) := by
  change (1 <<< u).testBit v = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

/-- Force the values `f 0, ..., f (k-1)` to literals and pass their list on. -/
private noncomputable def mk (f : ℕ → ℕ) (k : ℕ) (c : List ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) c (fun n ih l => fc (f n) (fun x => ih (x :: l))) k []

private theorem mk_eq (f : ℕ → ℕ) (k : ℕ) (c : List ℕ → Bool) : mk f k c = c ((List.range k).map f) := by
  have go : ∀ (k : ℕ) (l : List ℕ),
      Nat.rec (motive := fun _ => List ℕ → Bool) c (fun n ih l => fc (f n) (fun x => ih (x :: l))) k l =
        c ((List.range k).map f ++ l) := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      change fc (f k) _ = _
      rw [fc_eq, ih, List.range_succ, List.map_append, List.append_assoc]
      rfl
  have := go k []
  rw [List.append_nil] at this
  exact this

private theorem getD_map {f : ℕ → ℕ} {k u : ℕ} (h : u < k) : ((List.range k).map f).getD u 0 = f u := by
  simp [List.getD_eq_getElem?_getD, h]

private def full (k : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1

private theorem full_bit (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  have e : full k = 2 ^ (2 ^ k) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]

private noncomputable def fX (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
      (fc (ih u) (fun x => Nat.lor x (Nat.shiftLeft x (Nat.pow 2 k))))) k

private noncomputable def fY (k u : ℕ) : ℕ := Nat.xor (full k) (fX k u)

/-- Sets whose part inside `M` has at least `t` elements. -/
private noncomputable def fC (M k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun t => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) t)
    (fun k ih t => cond (tb M k)
      (Nat.rec (motive := fun _ => ℕ) (full (Nat.succ k))
        (fun a _ => Nat.lor (ih (Nat.succ a)) (Nat.shiftLeft (ih a) (Nat.pow 2 k))) t)
      (fc (ih t) (fun x => Nat.lor x (Nat.shiftLeft x (Nat.pow 2 k))))) k

private theorem shl_bit {x k s : ℕ} (h : (Nat.shiftLeft x (Nat.pow 2 k)).testBit s = true) :
    ∃ d, s = 2 ^ k + d ∧ x.testBit d = true := by
  change (x <<< (2 ^ k)).testBit s = true at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨s - 2 ^ k, by omega, h.2⟩

private theorem lt_of_bit {d k u : ℕ} (hd : d < 2 ^ k) (h : d.testBit u = true) : u < k := by
  by_contra hh
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (not_lt.mp hh)))
  rw [this] at h
  exact Bool.noConfusion h

private theorem fX_succ (k u : ℕ) : fX (k + 1) u = cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
    (Nat.lor (fX k u) (Nat.shiftLeft (fX k u) (Nat.pow 2 k))) := by
  change cond _ _ (fc (fX k u) _) = _
  rw [fc_eq]

private theorem fX_bit (k : ℕ) : ∀ u < k, ∀ s, (fX k u).testBit s = true ↔ s < 2 ^ k ∧ s.testBit u = true := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu s
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [fX_succ]
    cases hb : Nat.beq u k with
    | true =>
      have := Nat.eq_of_beq_eq_true hb
      subst this
      constructor
      · intro h
        obtain ⟨d, rfl, hd⟩ := shl_bit h
        rw [full_bit, decide_eq_true_eq] at hd
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
        rfl
      · rintro ⟨h1, h2⟩
        have ge : 2 ^ u ≤ s := Nat.ge_two_pow_of_testBit h2
        change (full u <<< (2 ^ u)).testBit s = true
        rw [Nat.testBit_shiftLeft, full_bit]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    | false =>
      have ne := Nat.ne_of_beq_eq_false hb
      have lt : u < k := by omega
      change (Nat.lor _ _).testBit s = true ↔ _
      constructor
      · intro h
        rcases lorb h with h | h
        · obtain ⟨a, c⟩ := (ih u lt s).mp h
          exact ⟨by omega, c⟩
        · obtain ⟨d, rfl, hd⟩ := shl_bit h
          obtain ⟨a, c⟩ := (ih u lt d).mp hd
          exact ⟨by omega, by rw [Nat.testBit_two_pow_add_gt lt]; exact c⟩
      · rintro ⟨h1, h2⟩
        change (fX k u ||| fX k u <<< (2 ^ k)).testBit s = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        by_cases hs : s < 2 ^ k
        · exact Or.inl ((ih u lt s).mpr ⟨hs, h2⟩)
        · right
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, (ih u lt _).mpr ⟨by omega, ?_⟩⟩
          have e : s = 2 ^ k + (s - 2 ^ k) := by omega
          rw [e, Nat.testBit_two_pow_add_gt lt] at h2
          exact h2

private theorem fY_bit {k u s : ℕ} (hu : u < k) (h : (fY k u).testBit s = true) : s.testBit u = false := by
  have h' : (full k ^^^ fX k u).testBit s = true := h
  rw [Nat.testBit_xor, full_bit] at h'
  by_contra hh
  rw [Bool.not_eq_false] at hh
  by_cases hs : s < 2 ^ k
  · rw [(fX_bit k u hu s).mpr ⟨hs, hh⟩] at h'
    simp [hs] at h'
  · have : (fX k u).testBit s = false := by
      by_contra h2
      rw [Bool.not_eq_false] at h2
      exact hs ((fX_bit k u hu s).mp h2).1
    rw [this] at h'
    simp [hs] at h'

/-- Number of elements below `k` of the set `f` that lie in `M`. -/
private def cn (M : ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cn M f k + (if (M.testBit k && f k) = true then 1 else 0)

private theorem cn_congr {M : ℕ} {f g : ℕ → Bool} {k : ℕ} (h : ∀ i < k, f i = g i) : cn M f k = cn M g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cn]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem fC_spec (M k : ℕ) : ∀ t s, (fC M k t).testBit s = true → s < 2 ^ k ∧ t ≤ cn M s.testBit k := by
  induction k with
  | zero =>
    intro t s h
    cases t with
    | zero =>
      have e : fC M 0 0 = full 0 := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC M 0 (t + 1) = 0 := rfl
      simp [e] at h
  | succ k ih =>
    intro t s h
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have up : ∀ d, cn M (2 ^ k + d).testBit k = cn M d.testBit k := fun d =>
      cn_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
    have top : ∀ d, d < 2 ^ k → (2 ^ k + d).testBit k = true := fun d hd => by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]; rfl
    cases hM : tb M k with
    | false =>
      have e : fC M (k + 1) t = Nat.lor (fC M k t) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
        change cond (tb M k) _ (fc (fC M k t) _) = _
        rw [hM, fc_eq]
        rfl
      rw [e] at h
      rcases lorb h with h | h
      · obtain ⟨a, c⟩ := ih _ _ h
        exact ⟨by omega, by simp only [cn]; omega⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, c⟩ := ih _ _ hd
        exact ⟨by omega, by simp only [cn, up]; omega⟩
    | true =>
      cases t with
      | zero =>
        have e : fC M (k + 1) 0 = full (k + 1) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e, full_bit, decide_eq_true_eq] at h
        exact ⟨h, by omega⟩
      | succ t =>
        have e : fC M (k + 1) (t + 1) = Nat.lor (fC M k (t + 1)) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e] at h
        rcases lorb h with h | h
        · obtain ⟨a, c⟩ := ih _ _ h
          exact ⟨by omega, by simp only [cn]; omega⟩
        · obtain ⟨d, rfl, hd⟩ := shl_bit h
          obtain ⟨a, c⟩ := ih _ _ hd
          refine ⟨by omega, ?_⟩
          simp only [cn, up, top d a, ← tb_eq M k, hM]
          simp only [Bool.and_self, if_true]
          omega

/-- Intersect `acc` with the members of `T` selected by the bits of `a`. -/
private noncomputable def sel (T : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun x _ ih a acc => fc (Nat.div a 2) (fun a' =>
      cond (Nat.beq (Nat.mod a 2) 1) (fc (Nat.land x acc) (fun z => ih a' z)) (ih a' acc))) T

private theorem sel_spec {s : ℕ} (T : List ℕ) : ∀ a acc, (sel T a acc).testBit s = true →
    acc.testBit s = true ∧ ∀ u < T.length, a.testBit u = true → (T.getD u 0).testBit s = true := by
  induction T with
  | nil => intro a acc h; exact ⟨h, fun u hu => absurd hu (by simp)⟩
  | cons x T ih =>
    intro a acc h
    have e : sel (x :: T) a acc =
        cond (Nat.beq (a % 2) 1) (sel T (a / 2) (Nat.land x acc)) (sel T (a / 2) acc) := by
      change fc (Nat.div a 2) (fun a' => cond (Nat.beq (Nat.mod a 2) 1)
        (fc (Nat.land x acc) (fun z => sel T a' z)) (sel T a' acc)) = _
      rw [fc_eq, fc_eq]
      rfl
    rw [e] at h
    have b0 : a.testBit 0 = Nat.beq (a % 2) 1 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> rfl
    have rest : ∀ {P : Prop} {acc' : ℕ}, (sel T (a / 2) acc').testBit s = true →
        (acc'.testBit s = true → acc.testBit s = true ∧ (a.testBit 0 = true → x.testBit s = true)) →
        acc.testBit s = true ∧ ∀ u < (x :: T).length, a.testBit u = true →
          ((x :: T).getD u 0).testBit s = true := by
      intro _ acc' h1 h2
      obtain ⟨c, d⟩ := ih _ _ h1
      refine ⟨(h2 c).1, fun u hu hh => ?_⟩
      cases u with
      | zero => exact (h2 c).2 hh
      | succ u =>
        rw [List.getD_cons_succ]
        refine d u (by simpa using hu) ?_
        rwa [Nat.testBit_succ] at hh
    cases hb : Nat.beq (a % 2) 1 with
    | true =>
      rw [hb] at h
      exact rest (P := True) h (fun c => ⟨(landb c).2, fun _ => (landb c).1⟩)
    | false =>
      rw [hb] at h
      exact rest (P := True) h (fun c => ⟨c, fun hh => by rw [b0, hb] at hh; exact Bool.noConfusion hh⟩)

/-- The graph `p` with a new vertex `k` joined to `s`; the edges inside `s` are removed. -/
private def exb (p s k i j : ℕ) : Bool :=
  if i = j then false else if i = k then s.testBit j else if j = k then s.testBit i
  else edgeBit p i j && !(s.testBit i && s.testBit j)

private noncomputable def mat (k p : ℕ) : ℕ :=
  lorB (fun i => lorB (fun j => cond (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j))
    (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 i) j)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 j) i))) 0) i) k

private theorem tri_bit {p i j : ℕ} (h : j < i) :
    tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j) = edgeBit p i j := by
  have ne : (i != j) = true := bne_iff_ne.mpr (by omega)
  rw [tb_eq, edgeBit, ne, Nat.max_eq_left h.le, Nat.min_eq_right h.le, Bool.true_and]
  rfl

private theorem mat_bit {k p i j : ℕ} (hi : i < k) (hj : j < k) (hk : k ≤ 32) :
    (mat k p).testBit (32 * i + j) = edgeBit p i j := by
  apply Bool.eq_iff_iff.mpr
  unfold mat
  rw [lorB_spec]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨c, hc, h⟩ := lorB_spec.mp h
    obtain ⟨h1, h2⟩ := condb h
    rw [tri_bit hc] at h1
    rcases lorb h2 with h | h
    · rw [one_bit, decide_eq_true_eq] at h
      change 32 * a + c = _ at h
      have e1 : a = i := by omega
      have e2 : c = j := by omega
      rwa [e1, e2] at h1
    · rw [one_bit, decide_eq_true_eq] at h
      change 32 * c + a = _ at h
      have e1 : c = i := by omega
      have e2 : a = j := by omega
      rw [e1, e2, edgeBit_symm] at h1
      exact h1
  · intro h
    rcases lt_trichotomy i j with lt | e | lt
    · refine ⟨j, hj, lorB_spec.mpr ⟨i, lt, ?_⟩⟩
      change (cond (tb p (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i)) _ 0).testBit _ = true
      rw [tri_bit lt, edgeBit_symm, h]
      change (_ ||| Nat.shiftLeft 1 (32 * i + j)).testBit _ = true
      rw [Nat.testBit_or, one_bit, one_bit]
      simp
    · rw [e, edgeBit_self] at h
      exact Bool.noConfusion h
    · refine ⟨i, hi, lorB_spec.mpr ⟨j, lt, ?_⟩⟩
      change (cond (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) _ 0).testBit _ = true
      rw [tri_bit lt, h]
      change (Nat.shiftLeft 1 (32 * i + j) ||| _).testBit _ = true
      rw [Nat.testBit_or, one_bit]
      simp

private def rr (m v : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 32 v)) 4294967296

private theorem rr_bit {k p i j : ℕ} (hi : i < k) (hj : j < k) (hk : k ≤ 32) :
    (rr (mat k p) i).testBit j = edgeBit p i j := by
  have e : rr (mat k p) i = (mat k p >>> (32 * i)) % 2 ^ 32 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mat_bit hi hj hk]
  have : j < 32 := by omega
  simp [this]

private noncomputable def cr (M w k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => cond (and (tb M i) (tb w i)) (Nat.succ ih) ih) k

private theorem cr_eq (M w k : ℕ) : cr M w k = cn M w.testBit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : cr M w (k + 1) = cond (tb M k && tb w k) (cr M w k + 1) (cr M w k) := rfl
    rw [e, ih, tb_eq, tb_eq, cn]
    cases (M.testBit k && w.testBit k) <;> simp

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 5 i)) 32

private noncomputable def okF (k w N : ℕ) : Bool :=
  allB (fun i => and (Nat.ble (nib w i) k) (allB (fun j => not (Nat.beq (nib w i) (nib w j))) i)) N

private theorem okF_spec {k w N : ℕ} (h : okF k w N = true) :
    ∃ f : Fin N ↪ Fin (k + 1), ∀ i, (f i).val = nib w i.val := by
  have hh := allB_spec h
  have le (i : Fin N) : nib w i.val < k + 1 := by
    have := hh i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1)
  have ne (i j : ℕ) (hi : i < N) (hj : j < i) : nib w i ≠ nib w j := by
    have := hh i hi
    rw [Bool.and_eq_true] at this
    have := allB_spec this.2 j hj
    intro e
    rw [e] at this
    simp at this
  refine ⟨⟨fun i => ⟨nib w i.val, le i⟩, ?_⟩, fun _ => rfl⟩
  intro i j e
  have e' : nib w i.val = nib w j.val := congrArg Fin.val e
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact (ne _ _ j.isLt h1 e'.symm).elim
  · exact Fin.ext h1
  · exact (ne _ _ i.isLt h1 e').elim

private def con (m k x y : ℕ) : ℕ :=
  cond (Nat.beq x k) (Nat.shiftLeft 1 (Nat.add 32 y)) (cond (Nat.beq y k) (Nat.shiftLeft 1 (Nat.add 32 x))
    (cond (tb m (Nat.add (Nat.mul 32 x) y)) (Nat.lor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)) 0))

private def g0 (X : List ℕ) (u : ℕ) : ℕ := X.getD u 0

private noncomputable def pE (F : List (ℕ × ℕ)) (k m : ℕ) (X Y : List ℕ) (U t : ℕ) : ℕ :=
  fc (Nat.mod t 32) (fun x => fc (Nat.div t 32) (fun w =>
    fc (F.getD x (0, 0)).1 (fun n => fc (F.getD x (0, 0)).2 (fun q =>
    cond (and (Nat.ble (Nat.succ x) F.length) (okF k w n))
      (fc (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) 0
          (con m k (nib w i) (nib w j))) i) n)
        (fun c => sel X (Nat.mod c 4294967296) (sel Y (Nat.shiftRight c 32) U))) 0))))

private def bq (a b : Bool) : Bool := cond a b (not b)

private theorem bq_eq {a b : Bool} (h : bq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- An edge of the extended graph for positions `j < i`. -/
private def ex (m s k i j : ℕ) : Bool :=
  cond (Nat.beq i k) (tb s j) (and (tb m (Nat.add (Nat.mul 32 i) j)) (not (and (tb s i) (tb s j))))

private noncomputable def pI (b k m : ℕ) (A : List ℕ) (len t : ℕ) : ℕ :=
  fc (Nat.mod t 2097152) (fun s => fc (Nat.mod (Nat.div t 2097152) 8192) (fun x =>
    fc (Nat.div (Nat.div t 2097152) 8192) (fun w => fc (g0 A x) (fun c =>
      cond (and (Nat.ble (Nat.succ x) len) (and (okF k w (Nat.succ k))
        (allB (fun i => and (bq (Nat.ble (Nat.succ (nib w i)) b) (Nat.ble (Nat.succ i) b))
          (allB (fun j => bq (ex m s k i j) (edgeBit c (nib w i) (nib w j))) i)) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private theorem exb_symm (p s k i j : ℕ) : exb p s k i j = exb p s k j i := by
  unfold exb
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), edgeBit_symm p i j, Bool.and_comm (s.testBit i)]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]

private theorem ex_eq {k p s i j : ℕ} (hk : k ≤ 32) (hi : i < k + 1) (hj : j < i) :
    exb p s k i j = ex (mat k p) s k i j := by
  unfold exb ex
  rw [if_neg (by omega : i ≠ j), if_neg (by omega : j ≠ k)]
  cases hb : Nat.beq i k with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true hb), cond_true, tb_eq]
  | false =>
    have := Nat.ne_of_beq_eq_false hb
    rw [if_neg this, cond_false, tb_eq, tb_eq, tb_eq]
    change _ = ((mat k p).testBit (32 * i + j) && _)
    rw [mat_bit (by omega) (by omega) hk]

private theorem g0_spec {f : ℕ → ℕ} {n u s : ℕ} (h : (g0 ((List.range n).map f) u).testBit s = true) :
    u < n ∧ (f u).testBit s = true := by
  by_cases hu : u < n
  · rw [g0, getD_map hu] at h; exact ⟨hu, h⟩
  · rw [g0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hu)] at h
    simp at h

private theorem pE_sound {F : List (ℕ × ℕ)} {k p s t : ℕ} (hk : k ≤ 31)
    (h : (pE F k (mat k p) ((List.range k).map (fX k)) ((List.range k).map (fY k)) (full k) t).testBit s = true) :
    ∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false := by
  unfold pE at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := condb h
  rw [Bool.and_eq_true] at h1
  obtain ⟨hx, hf⟩ := h1
  generalize Nat.mod t 32 = x at *
  generalize Nat.div t 32 = w at *
  have hx' : x < F.length := Nat.le_of_ble_eq_true hx
  have mem : F.getD x (0, 0) ∈ F := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  generalize F.getD x (0, 0) = c at *
  obtain ⟨n, q⟩ := c
  obtain ⟨f, ff⟩ := okF_spec hf
  refine ⟨(n, q), mem, f, ?_⟩
  obtain ⟨h3, sX⟩ := sel_spec _ _ _ h2
  obtain ⟨_, sY⟩ := sel_spec _ _ _ h3
  have key : ∀ i j : Fin n, j.val < i.val → edgeBit q i.val j.val = false →
      exb p s k (f i).val (f j).val = false := by
    intro i j lt hq
    have use (u : ℕ) (hu : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit u = true) :
        (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) 0
          (con (mat k p) k (nib w i) (nib w j))) i) n).testBit u = true := by
      refine lorB_spec.mpr ⟨i.val, i.isLt, lorB_spec.mpr ⟨j.val, lt, ?_⟩⟩
      change (cond (tb q (Nat.add (Nat.div (Nat.mul i.val (Nat.sub i.val 1)) 2) j.val)) 0 _).testBit u = true
      rw [tri_bit lt, hq]
      exact hu
    have out (u : ℕ) (hu : u < k)
        (h : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit (32 + u) = true) : s.testBit u = false := by
      have := sY u (by simpa using hu) (by
        change (_ >>> 32).testBit u = true
        rw [Nat.testBit_shiftRight]
        exact use _ h)
      rw [getD_map hu] at this
      exact fY_bit hu this
    have inn (u : ℕ) (hu : u < k)
        (h : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit u = true) : s.testBit u = true := by
      have := sX u (by simpa using hu) (by
        change (_ % 2 ^ 32).testBit u = true
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, use _ h⟩)
      rw [getD_map hu] at this
      exact ((fX_bit k u hu s).mp this).2
    have ne : nib w i.val ≠ nib w j.val := by
      rw [← ff i, ← ff j]
      intro e
      have := f.injective (Fin.ext e)
      rw [this] at lt
      omega
    have xi : nib w i.val < k + 1 := ff i ▸ (f i).isLt
    have xj : nib w j.val < k + 1 := ff j ▸ (f j).isLt
    rw [ff i, ff j]
    generalize nib w i.val = x at *
    generalize nib w j.val = y at *
    unfold exb
    rw [if_neg ne]
    by_cases hx : x = k
    · rw [if_pos hx]
      refine out y (by omega) ?_
      unfold con
      rw [hx, Nat.beq_refl, cond_true, one_bit]
      exact decide_eq_true rfl
    · have bx : Nat.beq x k = false := by
        cases h : Nat.beq x k
        · rfl
        · exact (hx (Nat.eq_of_beq_eq_true h)).elim
      rw [if_neg hx]
      by_cases hy : y = k
      · rw [if_pos hy]
        refine out x (by omega) ?_
        unfold con
        rw [bx, cond_false, hy, Nat.beq_refl, cond_true, one_bit]
        exact decide_eq_true rfl
      · have yx : Nat.beq y k = false := by
          cases h : Nat.beq y k
          · rfl
          · exact (hy (Nat.eq_of_beq_eq_true h)).elim
        rw [if_neg hy]
        cases he : edgeBit p x y with
        | false => rfl
        | true =>
          have e : tb (mat k p) (Nat.add (Nat.mul 32 x) y) = true := by
            rw [tb_eq]
            change (mat k p).testBit (32 * x + y) = true
            rw [mat_bit (by omega) (by omega) (by omega)]
            exact he
          have c : con (mat k p) k x y = Nat.shiftLeft 1 x ||| Nat.shiftLeft 1 y := by
            unfold con
            rw [bx, yx, e]
            rfl
          rw [inn x (by omega) (by rw [c, Nat.testBit_or, one_bit]; simp),
            inn y (by omega) (by rw [c, Nat.testBit_or, one_bit, one_bit]; simp)]
          rfl
  intro i j ne hq
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [exb_symm]
    exact key j i lt (by rw [edgeBit_symm]; exact hq)
  · exact key i j lt hq

private theorem pI_sound {b k p s t : ℕ} {A : List ℕ} (hk : k ≤ 31)
    (h : (pI b k (mat k p) A A.length t).testBit s = true) :
    ∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < b ↔ x.val < b) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val := by
  unfold pI at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := condb h
  rw [one_bit, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 2097152) 8192 = x at *
  generalize Nat.div (Nat.div t 2097152) 8192 = w at *
  have hx' : x < A.length := Nat.le_of_ble_eq_true hx
  obtain ⟨f, ff⟩ := okF_spec hf
  have hb' : ∀ i : Fin (k + 1), _ := fun i => (Bool.and_eq_true _ _).mp (allB_spec hb i.val i.isLt)
  refine ⟨g0 A x, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_, ?_⟩
  · rw [g0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  · intro i
    change (f i).val < b ↔ _
    have := bq_eq (hb' i).1
    rw [ff i]
    constructor
    · intro h; exact Nat.le_of_ble_eq_true (this ▸ Nat.ble_eq_true_of_le h)
    · intro h; exact Nat.le_of_ble_eq_true (this.symm ▸ Nat.ble_eq_true_of_le h)
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        exb p s k i.val j.val = edgeBit (g0 A x) (f i).val (f j).val := by
      rw [ex_eq (by omega) i.isLt lt, ff i, ff j]
      exact bq_eq (allB_spec (hb' i).2 j.val lt)
    intro i j
    change _ = edgeBit (g0 A x) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [exb_symm, edgeBit_symm]
      exact key j i lt
    · rw [Fin.ext e, edgeBit_self]
      simp [exb]
    · exact key i j lt

private theorem fC_rev (M k : ℕ) : ∀ t s, s < 2 ^ k → t ≤ cn M s.testBit k → (fC M k t).testBit s = true := by
  have orl : ∀ {a b s : ℕ}, a.testBit s = true → (Nat.lor a b).testBit s = true := fun {a b s} h => by
    change (a ||| b).testBit s = true
    rw [Nat.testBit_or, h]; rfl
  have orr : ∀ {a b s : ℕ}, b.testBit s = true → (Nat.lor a b).testBit s = true := fun {a b s} h => by
    change (a ||| b).testBit s = true
    rw [Nat.testBit_or, h, Bool.or_true]
  have shl : ∀ {x p d : ℕ}, x.testBit d = true → (Nat.shiftLeft x p).testBit (p + d) = true := fun {x p d} h => by
    change (x <<< p).testBit (p + d) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  induction k with
  | zero =>
    intro t s hs ht
    obtain rfl : t = 0 := by simpa [cn] using ht
    have e : fC M 0 0 = full 0 := rfl
    rw [e, full_bit, decide_eq_true_eq]; exact hs
  | succ k ih =>
    intro t s hs ht
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have up : ∀ d, cn M (2 ^ k + d).testBit k = cn M d.testBit k := fun d =>
      cn_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
    have low : s < 2 ^ k → t ≤ cn M s.testBit k := fun h => by
      simp only [cn, Nat.testBit_lt_two_pow h, Bool.and_false] at ht
      simpa using ht
    cases hM : tb M k with
    | false =>
      have e : fC M (k + 1) t = Nat.lor (fC M k t) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
        change cond (tb M k) _ (fc (fC M k t) _) = _
        rw [hM, fc_eq]
        rfl
      rw [e]
      by_cases h : s < 2 ^ k
      · exact orl (ih _ _ h (low h))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
        refine orr (shl (ih _ _ (by omega) ?_))
        simp only [cn, up, ← tb_eq M k, hM, Bool.false_and] at ht
        simpa using ht
    | true =>
      cases t with
      | zero =>
        have e : fC M (k + 1) 0 = full (k + 1) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e, full_bit, decide_eq_true_eq]; exact hs
      | succ t =>
        have e : fC M (k + 1) (t + 1) = Nat.lor (fC M k (t + 1)) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e]
        by_cases h : s < 2 ^ k
        · exact orl (ih _ _ h (low h))
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
          refine orr (shl (ih _ _ (by omega) ?_))
          simp only [cn, up] at ht
          split at ht <;> omega

private theorem cnt_eq (f : ℕ → Bool) : ∀ k ≤ 32, cn (2 ^ 32 - 1) f k = (Finset.univ.filter fun i : Fin k => f i.val = true).card := by
  intro k
  induction k with
  | zero => intro _; simp [cn]
  | succ k ih =>
    intro hk
    have h : (2 ^ 32 - 1).testBit k = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    rw [cn, ih (by omega), h, Bool.true_and, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp

/-- Unpack `n` numbers of `w` bits. -/
private noncomputable def up (w : ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih q => fc (Nat.mod q (Nat.pow 2 w)) (fun x => x :: fc (Nat.div q (Nat.pow 2 w)) ih)) n

/-- One packed certificate: three counts, then embeddings, refutations and isomorphisms. -/
private noncomputable def un (wi : ℕ) (d : ℕ × ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  (d.1, fc (Nat.mod d.2 256) (fun a => fc (Nat.mod (Nat.div d.2 256) 256) (fun b => fc (Nat.mod (Nat.div d.2 65536) 256) (fun c =>
    fc (Nat.div d.2 16777216) (fun q => (List.map (Nat.mul 32) (up 55 a q),
      up 12 b (Nat.div q (Nat.pow 2 (Nat.mul 55 a))), up wi c (Nat.div q (Nat.pow 2 (Nat.add (Nat.mul 55 a) (Nat.mul 12 b))))))))))

private def StV (Dg : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true) →
    s.testBit 0 = true → (∀ u < k, edgeBit p 0 u = true → s.testBit u = false) →
    Dg ≤ cn (2 ^ 32 - 1) s.testBit k →
    (∀ u < k, edgeBit p 0 u = true → cn (2 ^ 32 - 1) s.testBit k ≤ cn (2 ^ 32 - 1) (edgeBit p u) k) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) →
    (∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < 1 ↔ x.val < 1) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val)

private noncomputable def pMv (k m lowS : ℕ) (X Y HS : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 4) (fun a => fc (Nat.mod (Nat.div t 4) 32) (fun i => fc (Nat.div (Nat.div t 4) 32) (fun j =>
    cond (Nat.ble (Nat.succ i) k)
      (cond (Nat.beq a 0)
        (cond (and (Nat.ble (Nat.succ j) k) (and (not (Nat.beq i j))
            (and (and (Nat.ble 1 i) (Nat.ble 1 j))
              (not (tb m (Nat.add (Nat.mul 32 i) j))))))
          (Nat.land (g0 X i) (sel X (Nat.land (rr m i) (rr m j)) (g0 Y j))) 0)
      (cond (Nat.beq a 1) (cond (Nat.ble 1 i) (sel Y (rr m i) (g0 Y i)) 0)
      (cond (Nat.beq a 2)
        (cond (and (Nat.ble (Nat.succ (Nat.succ i)) k) (and (Nat.ble 1 i)
            (Nat.beq (rr m i) (rr m (Nat.succ i)))))
          (Nat.land (g0 X (Nat.succ i)) (g0 Y i)) 0)
        (cond (Nat.beq i 0) (cond (Nat.beq j 0) (g0 Y 0) (cond (Nat.beq j 31) lowS
          (cond (and (Nat.ble (Nat.succ j) k) (tb m j)) (g0 HS (Nat.succ (cr 4294967295 (rr m j) k))) 0))) (cond (tb m i) (g0 X i) 0)))) ) 0)))

private theorem pMv_sound {k p s t Dg lowS : ℕ} (hl : lowS.testBit s = true → ¬ Dg ≤ cn (2 ^ 32 - 1) s.testBit k) (hk : k ≤ 31)
    (h : (pMv k (mat k p) lowS ((List.range k).map (fX k)) ((List.range k).map (fY k))
      ((List.range 22).map (fC 4294967295 k)) t).testBit s = true)
    (ord : ∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true)
    (z0 : s.testBit 0 = true) (zu : ∀ u < k, edgeBit p 0 u = true → s.testBit u = false)
    (dgs : Dg ≤ cn (2 ^ 32 - 1) s.testBit k)
    (hi0 : ∀ u < k, edgeBit p 0 u = true → cn (2 ^ 32 - 1) s.testBit k ≤ cn (2 ^ 32 - 1) (edgeBit p u) k)
    (mx : ∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) : False := by
  unfold pMv at h
  rw [fc_eq, fc_eq, fc_eq] at h
  generalize Nat.mod t 4 = a at *
  generalize Nat.mod (Nat.div t 4) 32 = i at *
  generalize Nat.div (Nat.div t 4) 32 = j at *
  obtain ⟨hi, h⟩ := condb h
  replace hi : i < k := Nat.le_of_ble_eq_true hi
  have xx : ∀ {u}, (g0 ((List.range k).map (fX k)) u).testBit s = true → s.testBit u = true := fun h =>
    ((fX_bit k _ (g0_spec h).1 s).mp (g0_spec h).2).2
  have yy : ∀ {u}, (g0 ((List.range k).map (fY k)) u).testBit s = true → s.testBit u = false := fun h =>
    fY_bit (g0_spec h).1 (g0_spec h).2
  have old : ∀ {u v}, u < k → v < k →
      exb p s k u v = (edgeBit p u v && !(s.testBit u && s.testBit v)) := by
    intro u v hu hv
    unfold exb
    by_cases e : u = v
    · subst e; simp [edgeBit_self]
    · rw [if_neg e, if_neg hu.ne, if_neg hv.ne]
  have new : ∀ {u}, u < k → exb p s k u k = s.testBit u := by
    intro u hu
    unfold exb
    rw [if_neg hu.ne, if_neg hu.ne, if_pos rfl]
  cases h0 : Nat.beq a 0 with
  | true =>
    rw [h0, cond_true] at h
    obtain ⟨c, h⟩ := condb h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have hj : j < k := Nat.le_of_ble_eq_true c1
    have ne : i ≠ j := Nat.ne_of_beq_eq_false c2
    have ni : i ≠ 0 := by have := Nat.le_of_ble_eq_true c3.1; omega
    have nj : j ≠ 0 := by have := Nat.le_of_ble_eq_true c3.2; omega
    have no : edgeBit p i j = false := by
      rw [← mat_bit hi hj (by omega), ← tb_eq]; exact c4
    obtain ⟨h1, h2⟩ := landb h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h2
    have si := xx h1
    have sj := yy h3
    obtain ⟨c, hc, e1, e2⟩ := mx i j hi.le hj.le ne ni nj (by rw [old hi hj, no]; rfl)
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · rw [old hi hc, si, Bool.and_eq_true] at e1
      rw [old hj hc, Bool.and_eq_true] at e2
      have := h4 c (by simpa using hc) (by
        change (rr (mat k p) i &&& rr (mat k p) j).testBit c = true
        rw [Nat.testBit_and, rr_bit hi hc (by omega), rr_bit hj hc (by omega), e1.1, e2.1]; rfl)
      rw [xx this] at e1
      exact Bool.noConfusion e1.2
    · rw [new hj, sj] at e2
      exact Bool.noConfusion e2
  | false =>
  rw [h0, cond_false] at h
  cases h1 : Nat.beq a 1 with
  | true =>
    rw [h1, cond_true] at h
    obtain ⟨ci, h⟩ := condb h
    have ni : i ≠ 0 := by have := Nat.le_of_ble_eq_true ci; omega
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h
    obtain ⟨c, hc, e1, e2⟩ := mx i k hi.le le_rfl hi.ne ni (by omega) (by rw [new hi]; exact yy h3)
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · rw [old hi hc, Bool.and_eq_true] at e1
      rw [exb_symm, new hc] at e2
      have := yy (h4 c (by simpa using hc) (by rw [rr_bit hi hc (by omega)]; exact e1.1))
      rw [this] at e2
      exact Bool.noConfusion e2
    · simp [exb] at e2
  | false =>
  rw [h1, cond_false] at h
  cases h2 : Nat.beq a 2 with
  | true =>
    rw [h2, cond_true] at h
    obtain ⟨c, h⟩ := condb h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨c1, c2, c3⟩ := c
    have hj : i + 1 < k := Nat.le_of_ble_eq_true c1
    have nb : 1 ≤ i := Nat.le_of_ble_eq_true c2
    have eq := Nat.eq_of_beq_eq_true c3
    obtain ⟨u, v⟩ := landb h
    have := ord i (i + 1) (by omega) hj (by omega) (fun c hc => by
      rw [← rr_bit hi hc (by omega), ← rr_bit hj hc (by omega), eq]) (xx u)
    rw [yy v] at this
    exact Bool.noConfusion this
  | false =>
  rw [h2, cond_false] at h
  cases h3 : Nat.beq i 0 with
  | true =>
    rw [h3, cond_true] at h
    cases h5 : Nat.beq j 0 with
    | true =>
      rw [h5, cond_true] at h
      rw [yy h] at z0
      exact Bool.noConfusion z0
    | false =>
      rw [h5, cond_false] at h
      cases h6 : Nat.beq j 31 with
      | true =>
        rw [h6, cond_true] at h
        exact hl h dgs
      | false =>
        rw [h6, cond_false] at h
        obtain ⟨c0, h⟩ := condb h
        obtain ⟨c1, c⟩ := (Bool.and_eq_true _ _).mp c0
        have hj : j < k := Nat.le_of_ble_eq_true c1
        obtain ⟨_, h⟩ := g0_spec h
        have h7 := (fC_spec _ _ _ _ h).2
        rw [cr_eq] at h7
        have e0 : (mat k p).testBit j = true := by rw [← tb_eq]; exact c
        have e1 : edgeBit p 0 j = true := by
          rw [← mat_bit (by omega) hj (by omega), Nat.mul_zero, Nat.zero_add]; exact e0
        have h8 := hi0 j hj e1
        rw [cn_congr (f := (rr (mat k p) j).testBit) (g := edgeBit p j) (fun c hc => rr_bit hj hc (by omega))] at h7
        change cn (2 ^ 32 - 1) _ _ + 1 ≤ cn (2 ^ 32 - 1) _ _ at h7
        omega
  | false =>
  rw [h3, cond_false] at h
  obtain ⟨c, h⟩ := condb h
  have e : edgeBit p 0 i = true := by
    rw [← mat_bit (by omega) hi (by omega), Nat.mul_zero, Nat.zero_add, ← tb_eq]; exact c
  have h6 := xx h
  rw [zu i hi e] at h6
  exact Bool.noConfusion h6

private noncomputable def oneV (k lowS : ℕ) (F : List (ℕ × ℕ)) (A : List ℕ) (len : ℕ) (X Y HS : List ℕ)
    (U : ℕ) (d : ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  fc (mat k d.1) (fun m => Nat.beq (Nat.lor (lorL (pE F k m X Y U) d.2.1)
    (Nat.lor (lorL (pMv k m lowS X Y HS) d.2.2.1) (lorL (pI 1 k m A len) d.2.2.2))) U)

private noncomputable def batV (Dg : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) : Bool :=
  mk (fX k) k (fun X => mk (fY k) k (fun Y => mk (fC 4294967295 k) 22 (fun HS => fc (full k) (fun U => fc (Nat.xor U (fC 4294967295 k Dg)) (fun lowS => fc A.length (fun len =>
    List.rec (motive := fun _ => Bool) true (fun d _ ih => and (oneV k lowS F A len X Y HS U d) ih) ds))))))

private theorem batV_ok {k Dg : ℕ} {F : List (ℕ × ℕ)} {A : List ℕ} (hk : k ≤ 31)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) (h : batV Dg F k A ds = true) :
    ∀ p ∈ ds.map (fun d => d.1), StV Dg F k A p := by
  unfold batV at h
  rw [mk_eq, mk_eq, mk_eq, fc_eq, fc_eq, fc_eq] at h
  induction ds with
  | nil => intro p hp; simp at hp
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    intro p hp
    rw [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro s hs ord z0 zu dgs hi0 mx
      unfold oneV at h1
      rw [fc_eq] at h1
      have hU := congrArg (fun x => x.testBit s) (Nat.eq_of_beq_eq_true h1)
      rw [full_bit, decide_eq_true hs] at hU
      rcases lorb hU with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inl (pE_sound hk h)
      rcases lorb h with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact (pMv_sound (Dg := Dg) (fun hh hd => by
          change (full k ^^^ fC (2 ^ 32 - 1) k Dg).testBit s = true at hh
          rw [Nat.testBit_xor, full_bit, decide_eq_true hs, fC_rev _ _ _ _ hs hd] at hh
          exact Bool.noConfusion hh) hk h ord z0 zu dgs hi0 mx).elim
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inr (pI_sound hk h)
    · exact ih h2 p hp

private theorem stV_append {k Dg : ℕ} {F : List (ℕ × ℕ)} {A l m : List ℕ} (h : ∀ p ∈ l, StV Dg F k A p)
    (g : ∀ p ∈ m, StV Dg F k A p) : ∀ p ∈ l ++ m, StV Dg F k A p := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a



private def StQ (k q : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, (i != c && p.testBit (max i c * (max i c - 1) / 2 + min i c)) = (j != c && p.testBit (max j c * (max j c - 1) / 2 + min j c))) →
      s.testBit j = true → s.testBit i = true) →
    s.testBit 0 = true → (∀ u < k, (0 != u && p.testBit (max 0 u * (max 0 u - 1) / 2 + min 0 u)) = true → s.testBit u = false) →
    5 ≤ (Finset.univ.filter fun i : Fin k => s.testBit i.val = true).card →
    (∀ u < k, (0 != u && p.testBit (max 0 u * (max 0 u - 1) / 2 + min 0 u)) = true → (Finset.univ.filter fun i : Fin k => s.testBit i.val = true).card ≤
      (Finset.univ.filter fun i : Fin k => (u != i.val && p.testBit (max u i.val * (max u i.val - 1) / 2 + min u i.val)) = true).card) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → (if i = j then false else if i = k then s.testBit j else if j = k then s.testBit i
        else (i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)) && !(s.testBit i && s.testBit j)) = false →
      ∃ c ≤ k, (if i = c then false else if i = k then s.testBit c else if c = k then s.testBit i
        else (i != c && p.testBit (max i c * (max i c - 1) / 2 + min i c)) && !(s.testBit i && s.testBit c)) = true ∧ (if j = c then false else if j = k then s.testBit c else if c = k then s.testBit j
        else (j != c && p.testBit (max j c * (max j c - 1) / 2 + min j c)) && !(s.testBit j && s.testBit c)) = true) →
    (∃ f : Fin 11 ↪ Fin (k + 1), ∀ i j : Fin 11, i ≠ j → (i.val != j.val && q.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = false →
      (if (f i).val = (f j).val then false else if (f i).val = k then s.testBit (f j).val else if (f j).val = k then s.testBit (f i).val
        else ((f i).val != (f j).val && p.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) && !(s.testBit (f i).val && s.testBit (f j).val)) = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < 1 ↔ x.val < 1) ∧
      ∀ i j, (if i.val = j.val then false else if i.val = k then s.testBit j.val else if j.val = k then s.testBit i.val
        else (i.val != j.val && p.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) && !(s.testBit i.val && s.testBit j.val)) = ((g i).val != (g j).val && c.testBit (max (g i).val (g j).val * (max (g i).val (g j).val - 1) / 2 + min (g i).val (g j).val)))

private theorem stQ {k q p : ℕ} {A : List ℕ} (hk : k ≤ 31) : StQ k q A p ↔ StV 5 [(11, q)] k A p := by
  have c1 : ∀ f, cn (2 ^ 32 - 1) f k = (Finset.univ.filter fun i : Fin k => f i.val = true).card := fun f => cnt_eq f k (by omega)
  unfold StQ StV
  simp only [c1]
  constructor
  · intro h s h1 h2 h3 h4 h5 h6 h7
    rcases h s h1 h2 h3 h4 h5 h6 h7 with h | h
    · exact Or.inl ⟨(11, q), List.mem_singleton.mpr rfl, h⟩
    · exact Or.inr h
  · intro h s h1 h2 h3 h4 h5 h6 h7
    rcases h s h1 h2 h3 h4 h5 h6 h7 with ⟨c, hc, h⟩ | h
    · rw [List.mem_singleton] at hc
      subst hc
      exact Or.inl h
    · exact Or.inr h

private theorem batP {k w : ℕ} {F : List (ℕ × ℕ)} {A : List ℕ} (hk : k ≤ 31) (ds : List (ℕ × ℕ))
    (h : batV 5 F k A (ds.map (un w)) = true) : ∀ p ∈ ds.map Prod.fst, StV 5 F k A p := by
  have := batV_ok hk (ds.map (un w)) h
  rw [List.map_map] at this
  exact this

private abbrev Ds := List (ℕ × ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map Prod.fst

set_option maxRecDepth 9999 in
private def T18 : List ℕ := [0x1ff01ff03fc0ff07f87f8ff3fdfe000000000, 0xf0017f811f0003f01f81f83f0fc7e7efc00000, 0x87817f81f00003f01f81f83f0fc7e7efc00000, 0x8f817f81e00003f01f81f83f0fc7e7efc00000, 0x807f607fc000fc07e001f83f0fc7e7efc00000, 0x80ff40ff8001f8003f83f87f1fcfefe0000000, 0xf001307f00fc03f3e03e003f0fc7e7efc00000, 0xf801383f007c01f1f01f03e007c3e3e7df0000, 0xf00180ff1e0007f03f83f87f1fcfefe0000000, 0xf801c07f0f003c001f81f83f0fc7e7efc00000, 0xfc011c3f007c01f00f8f01e07803e3e7df0000, 0x8f0180ffe00007f03f83f87f1fcfefe0000000, 0x9f0180ffc00007f03f83f87f1fcfefe0000000, 0x7f0140ff81fc00003f83f87f1fcfefe0000000, 0xfe0101ff03fc0ff07f87f8ff3fdfe000000000, 0xff0180ff000007f03f83f87f1fcfefe0000000, 0x41c18e016381f0000f80f81f07c3e3e7df0000, 0x6601d8010f8001f67000f81f07c3e3e7df0000, 0x3c01cc01478081f00f8f001f07c3e3e7df0000, 0x66019e01838001f67000f81f07c3e3e7df0000, 0x4f01bc0181c000f0c78c780f03ce0e03cf7800, 0x51c1a1c19c0001f40fb8001f07c3e3e7df0000, 0x6601c1c13c0001f67000f81f07c3e3e7df0000, 0x4cc183c1780198000f80f81f07c3e3e7df0000, 0x3c0183c1b80101f0f000f81f07c3e3e7df0000, 0x3e0181e19c0180f07807800f03c1e1e3cf7800, 0x3e01a1c19c0081f00f87001f07c3e3e7df0000, 0xf001ce0103c000f3f83f800f03c1e1e3cf7800, 0xc0e1f801003c3801f81f83f003c1e1e3cf7800, 0xcc01bc0107819e000f80f81f07c3e3e7df0000, 0x9e01f80103c030f18780780f3c1e01e3cf7800, 0xbc01dc01078101f0f000f81f07c3e3e7df0000, 0x1f80007810f0203f01f81f83f0fc7e7efc00000, 0xc1c1b1c11c01f0000f80f81f07c3e3e7df0000, 0x98e1e0e10e00c0f6079c038003c1e1e3cf7800, 0x1f0000f811f0203f01f81f83f0fc7e7efc00000, 0x1e000007f00fefc07e001f83f0fc7e7efc00000, 0xc1c18fc16001f0000f80f81f07c3e3e7df0000, 0x1c0003f0001fe07f83f83f87f1fcfefe0000000, 0xbc019fc1800101f0f000f81f07c3e3e7df0000, 0x80e167013e00c7063800780f03c1e1e3cf7800, 0x300fc381181c6073e03e00380e07070e073b80, 0x66019e0183c000f67800780f3c1e01e3cf7800, 0x4f01bc0107c18700078078701c01e1e3cf7800, 0x60e1c70131c0c007c000780f03c1e1e3cf7800, 0x7301ec0107c0070007b3800f03c1e1e3cf7800, 0x5e01e601103c00f4780078f03c1e01e3cf7800, 0x300f03f118fc63f31c31c1c07000e0e1c00000, 0x7f1f81c71ce3871c00380701c7070e000000, 0xce01be01003d8f00078078f03c1e01e3cf7800, 0xce01c1e1600000f387b878f03c1e01e3cf7800, 0x7c01603fbf800000f000f81f07c3e3e7df0000, 0x8781807ff00003f01f81f83f0fc7e7efc00000, 0x5f81207fc00003f7e001f83f0fc7e7efc00000, 0x91c1303fc00081f3f038001f07c3e3e7df0000, 0x9f81207fc00003f7e001f83f0fc7e7efc00000, 0x91c1903fc00081f3f038001f07c3e3e7df0000, 0x9f81807fc00003f7e001f83f0fc7e7efc00000, 0x99819e01c00073846381c00731d8e70e073b80, 0x8c319b01c000e070fc03c0607800e0e1c73b80, 0x8b819e01c00034765c0238072e0700ee073b80, 0x407f3f81e0007c001f81f83f0fc7e7efc00000, 0x51c1303fe00001f3f038001f07c3e3e7df0000, 0x807f3f81e0007c001f81f83f0fc7e7efc00000, 0xa0e1381fb00100f1c01f83f003c1e1e3cf7800, 0xa1c1603fb0003e078000f81f07c3e3e7df0000, 0x8f81407fe0007c001f81f83f0fc7e7efc00000, 0x60c15c01e00001f3c00f001f07c3e3e7df0000, 0x660151c1e00001f27038001f07c3e3e7df0000, 0x6e0151c1e00001f07038001f07c3e3e7df0000, 0xa1c1a03fb0003e078000f81f07c3e3e7df0000, 0x83e1831fe0006700c78c798f63c00003cf7800, 0x8f81807fe0007c001f81f83f0fc7e7efc00000, 0x2e01a581b00110701c17c0f801df00e1c73b80, 0xb031b3019801078003b3018761cf0f01c73b80, 0xa067a01fb0010f0180187b0f3c1e01e3cc6000, 0x9431b0c186004782cc2c02077800e0e1c73b80, 0x9807b1818c01c300078060cc33d9e60c0f7800, 0x9701bc0181819180438039781e00ef01c73b80, 0xb0c1a0f19801198003bcc06719ccece0003b80, 0xa0e1a01fb00100f1c01f83f003c1e1e3cf7800, 0x8c312cc1c600a6000fa0f98001c3e3e7df0000, 0x8c313831c600c601039038077803e3e7df0000, 0x67c1183ff00001f00f9f03e007c3e3e7df0000, 0x3e01603ff0003e007000f81f07c3e3e7df0000, 0x94311f01c60066040f83001f01c3e3e7df0000, 0xc0e14c1f78019800078079f07c01e1e3cf7800, 0x87c1183ff00001f00f9f03e007c3e3e7df0000, 0x51812e01f00010702391c0b811d700ee073b80, 0x59012e01f00017007810780f3c01e1e3cf7800, 0x78012e01f00010f0079780f003de01e3cf7800, 0x407f3f81f0003c001f81f83f0fc7e7efc00000, 0x60e1381ff00000f1c01f83f003c1e1e3cf7800, 0x807f3f81f0003c001f81f83f0fc7e7efc00000, 0xa00f3f81b8011c001c01f83f0fc7e7efc00000, 0x91c1503f9c010e040fb8001f07c3e3e7df0000, 0x98e1581f8e010706079c038003c1e1e3cf7800, 0x8781407ff0003c001f81f83f0fc7e7efc00000, 0x48616601f00000f0781f83c003c1e1e3cf7800, 0x4b016601f00000f0781f827003c1e1e3cf7800, 0x2e016581f00010701c17c0f801df00e1c73b80, 0x4e016261f00000f1601f80f003c1e1e3cf7800, 0x4c616261f00000f1601f81c003c1e1e3cf7800, 0x4b0160e1f00000f1c01f827003c1e1e3cf7800, 0x4b816261f00000f1601f823003c1e1e3cf7800, 0x4f0160e1f00000f1c01f807003c1e1e3cf7800, 0x6c016701f00000f0381f81f003c1e1e3cf7800, 0x6b016701f00000f0381f827003c1e1e3cf7800, 0x780160e1f00000f1c01f83f003c1e1e3cf7800, 0x686161e1f00000f1801f83c003c1e1e3cf7800, 0x670163e1d80000f4003079f01c01e1e3cf7800, 0x30c1903fd8001e000fbc001f07c3e3e7df0000, 0x21e1807ff0003c000781f83f0fc7e1e3c00000, 0x29c1883fcc008e000fa0fb0007c3e3e7df0000, 0x1e01883fcc008e020f80f8e007c3e3e7df0000, 0x1cc1903fd8001e040f8c001f07c3e3e7df0000, 0x3e01903f9c010e000f87001f07c3e3e7df0000, 0x68615e01f00000f1e00780c003c1e1e3cf7800, 0x7801807ff0003c001f81f83f0fc7e7efc00000, 0x7c01a03fb8001e00f000f81f07c3e3e7df0000, 0x7e01b01f9c000f007807800f03c1e1e3cf7800, 0xa601a03f8380f0067000f81f07c3e3e7df0000, 0x8f01831f81c1e000c78c780f03ce0e03cf7800, 0x91c1903f9c010e040fb8001f07c3e3e7df0000, 0x98e1981f8e010706079c038003c1e1e3cf7800, 0x8781807ff0003c001f81f83f0fc7e7efc00000, 0x9031ac01801d98003c33018761cf0f01c73b80, 0x8e01b80180e12c008397c0f801df00e1c73b80, 0x3c01a431a60146000380f81f7803e3e7df0000, 0x2e01a981ac01038003a6383831d8e70e073b80, 0x3381bc01870103800381c1f87e00e0e1c73b80, 0x9c01a431801d98023003c18761cf0f01c73b80, 0x9831a431801d98023013018761cf0f01c73b80, 0x9181a00f80e1b00260203b3831d8e70e073b80, 0x94c1a431801d98023020c18761cf0f01c73b80, 0x9071a00f8701e0001c00383f0fc7e7efc00000, 0x8f01a431801d98023033c00701cf0f01c73b80, 0xb801a98180e1b00003863b3831d8e70e073b80, 0xb181a98180e1b00003a03b3831d8e70e073b80, 0xae01a98180e1b00003a6383831d8e70e073b80, 0xa381a00fb8011c001c01f83f0fc7e7efc00000, 0xa981a18f80e170040039c00731d8e70e073b80, 0xb031a0f1801d98030033018761cf0f01c73b80, 0xa331a0f1801d98030033c18761cc0c01c73b80, 0x4e013601cc008e027000f81f07c3e3e7df0000, 0x66013c01d8008f007808790f03de01e3cf7800, 0x6c013c01d8009e00f000f81f07c3e3e7df0000, 0x5c012f01d8001e043000f81f07c3e3e7df0000, 0x4cc12f01d80098043000f81f07c3e3e7df0000, 0x6c013b01f0001f003810780f7c01e1e3cf7800, 0x69813e01f00033801c06380731d8e70e073b80, 0x78013e01f0003e007000f81f07c3e3e7df0000, 0x96018d8180e18c0383a038380e1f00e1c73b80, 0x94318f01801de000fc0f00781800e0e1c73b80, 0x95818f0180e1e000e388384701c7070e073b80, 0x4e0127c1cc008e060000f81f07c3e3e7df0000, 0x78007801f00201f00f9f03e007c3e3e7df0000, 0xc0e1c01f78019800078079f07c01e1e3cf7800, 0x81f1818ff0000c706399c33831d8e000073b80, 0x87c1803ff00001f00f9f03e007c3e3e7df0000, 0x900fc0710f018c0383b800f80e0700e1c73b80, 0xc067c01f3c0130067800780f3c1e01e3cc6000, 0xe007e0613c003c06060780f003c1e1e3cf7800, 0x43318c0fa60100733c33c180600c0c01c73b80, 0x9e01978180e18c03838038f80e0700e1c73b80, 0x801f81e13c0133366601983333198060cc6000, 0xa819e0610f00b0c580261b3000c0678f0319b0, 0xae01f80103c01330199660cc0cd98060cc61b0, 0xe181a1873c003336060198333319860c0c61b0, 0xc187a1873c013306060198333319860c0c61b0, 0x1f800007f00fe0c706399c33831d8e70e000000, 0x818f807ff0000c706399c33831d8e70e000000, 0x603f1fc1f8001e00f000f81f07c3e3e7df0000, 0x73014c1ff8000700078079f07c01e1e3cf7800, 0x61813c01e60043801c0238476e08e0ee073b80, 0x62c13981ec0040700381c0383e1300e1c73b80, 0x72813981ec0043801c00380731d0e70e073b80, 0x53812d81e30043009810780f4c01e1e3cf7800, 0x65812f01e60043801c1238470e08e0ee073b80, 0x67012f01e60047003810780f1c01e1e3cf7800, 0x72012d81e30043801c1039070e1f00e1c73b80, 0x71812f01e60043801c1038470e08e0ee073b80, 0x73012f01e60047003810780f1c01e1e3cf7800, 0x49c131c1c380b0038000f81f07c3e3e7df0000, 0x6c013b01d60087003810780f7c01e1e3cf7800, 0x49c127c1c380b0060000f81f07c3e3e7df0000, 0x69813e01dc0083801c06380731d8e70e073b80, 0x59c127c1c38030060000f81f07c3e3e7df0000, 0x67013b01d600870038107a0f1c01e1e3cf7800, 0x6e013e01dc008e007000f81f07c3e3e7df0000, 0x686131e1e0c03c0180207bc003c1e1e3cf7800, 0x61c127c1c380f0060000f81f07c3e3e7df0000, 0x5e012fc1dc000e040000f81f07c3e3e7df0000, 0x67012be1d600870400107a0f1c01e1e3cf7800, 0x6e012fc1dc008e040000f81f07c3e3e7df0000, 0xf016301b60027060793807003c1e1e3cf7800, 0x3e01603fdc008e007000f81f07c3e3e7df0000, 0xa0e1381f3e01c0f1c003807003c1e1e3cf7800, 0x8c713c0f6701e0701c01c1c07000e0e1c73b80, 0x807f3c0f6701e0701c01c1f87e00e0e1c00000, 0x83c1603ff8001e00f000f81f07c3e3e7df0000, 0x1e014781ec0043027807800f03c1e1e3cf7800, 0x16614781ec0043027826000f03c1e1e3cf7800, 0x17814d81e30013039821800f03c1e1e3cf7800, 0x3e015981bc0103000780780f3c1e01e3cf7800, 0x170143e1e60060033823800f03c1e1e3cf7800, 0x56014d81e30003831c21c10701df00e1c73b80, 0x5e014e61ec000c027807800f03c1e1e3cf7800, 0x57014f01e60007033823800f03c1e1e3cf7800, 0x7c017301f8000700078079f07c01e1e3cf7800, 0xb813e01bc0104705c05c03811c0e0ee073b80, 0x4f0147e1b60100060793807003c1e1e3cf7800, 0x11e00801ec3c0f00f804780f003c1e1e3cf7800, 0x5c012f019e010700078c780f03ce0e03cf7800, 0x4f013b01b60107000793807003c1e1e3cf7800, 0x5e013e01bc0100f0780780f003c1e1e3cf7800, 0x3c017301e60047003800780f7c01e1e3cf7800, 0x78015e01bc0000f1f80780f003c1e1e3cf7800, 0x7c007c01f8021e00f000f81f07c3e3e7df0000, 0x47c133c1c780c0030000f81f07c3e3e7df0000, 0x686131e1c3c0b00180207bc003c1e1e3cf7800, 0x64e138e1d1c09800c0107a0f6001e1e3cf7800, 0x63c133c1c780e0030000f81f07c3e3e7df0000, 0xb3019331181ce7833c003980600c0c01c73b80, 0xa3319331181ce78730003980600c0c01c73b80, 0x9e01860fc0e0f007800638c73018070e073b80, 0xa83198c1061c3f81f01cc38001c00001c73b80, 0xab019e01019c3f813c07c07801c0e0e0003b80, 0x8c3183c1601c7873c03c006018030301c73b80, 0x1cc1830f5980f984cc00380701cc0c06183b80, 0xf3803c0e00fe03f81c01c1f87e00e0e1c00000, 0xc071807f6701e0701c01c1f87e00e0e1c00000, 0x53c12fc1c78060040000f81f07c3e3e7df0000, 0x686127e1c3c0b00400207bc003c1e1e3cf7800, 0x63c12fc1c780e0040000f81f07c3e3e7df0000, 0x17814d817b0183808380390701c7070e073b80, 0x3e0159813f0033807c01c03801c0e0e1c73b80, 0x118e0801ece00c70e385c038003c1e1e3cf7800, 0x3f00cce0660398083803800f03c1e1e3cf7800, 0x58e138e1b1c100f1c01c038003c1e1e3cf7800, 0x73013f017e0067003803800f03c1e1e3cf7800, 0x63c063c1c782e0070000f81f07c3e3e7df0000, 0xd061b1810c3c7c039838000f000001e3cf7800, 0x283f603fc07cc004001f03e007c3e3e7df0000, 0x603e603fc07ec006001f03e007c3e3e7df0000, 0x730133e167c067030030000f03c1e1e3cf7800, 0x503f283fc07c4004001f03e007c3e3e7df0000, 0x67012be1c7c0c00400107a0f1c01e1e3cf7800, 0x1c314cc159e11984038f01806000e0e1c73b80, 0x1f01730176604781038038071e0c0c01c73b80, 0x71e10e1ffc0000f0078078f03c1e01e3cf7800, 0x6701581fbe0007060783807003c1e1e3cf7800, 0x8c0f3c7107e1e380e38e39c070000000073b80, 0x807f238f3f011c771c00380701c7070e000000, 0xa1f601fb03c3006781802003c1e01e3cf7800, 0xce160e1b1c03806079c018003c1e1e3cf7800, 0x5e017181af000383838038f80e0700e1c73b80, 0x14e143e1e1c06003c02c000f03c1e1e3cf7800, 0x15e143e1e1c06003c028000f03c1e1e3cf7800, 0x54e14ce1e1c01803c02c000f03c1e1e3cf7800, 0x70e143e1e1c06003c03c000f03c1e1e3cf7800, 0x601f581fb03c3006781803003c1e01e3cf7800, 0x701e701fe03e7003803800f03c1e01e3cf7800, 0x67015f01be0007060783807003c1e1e3cf7800, 0x3f015f01be0107000783807003c1e1e3cf7800, 0x7e007e01fc0200f0078078f03c1e01e3cf7800, 0x9981007f00fc3c71e3983b070e07070e000000, 0x8c0f03f107e1fc001f81f8380e00e0e1c00000, 0x11f0080e0c03cf80fc043807003c1e1e3cf7800, 0x50e12ce199c1180007b079806001e1e3cf7800, 0x4f813781af01038203a038380e0700e1c73b80, 0x1f81807f3f011c771c00380701c7070e000000, 0x7f80838e38e003f81fc0380701c7070e000000, 0x307e3f8060ff83f80000003f0fc7e7efc00000, 0x3e011e1f3c3dcf00078000003c1e01e3cf7800, 0x1c312f011fe1e0703c0f00000000e0e1c73b80, 0xf813981371d2f808391c03801c70000073b80, 0xc107c2611801800139ac607363086e030c61b0, 0xc0e1c3811801800169a960d34b0265830361b0, 0x4b811d819b0180017c08383841c700e1c73b80, 0x48e118e191c18001f8007b8003c1e1e3cf7800, 0x48e128e191c18001c0207b8003c1e1e3cf7800, 0x4d813b019e0180011c02383801c8e0ee073b80, 0x4f013b019e0180013800787003c1e1e3cf7800, 0x4931453194618001bc243a6001d0ec01c73b80, 0x4a6145c195818001b6249a0c04d06184c361b0, 0x4a31453194618001bc243a6001d0ec01c73b80, 0x18e147e191c18001f8007b8003c1e1e3cf7800, 0x28e147e191c18001c0207b8003c1e1e3cf7800, 0x3b0147e19e0180013800787003c1e1e3cf7800, 0x4b8145f19b0180017c28383841c700e1c73b80, 0x4b31470f9e018001c3a3c0071e0c0c01c73b80, 0x48e147e191c18001f8207b8003c1e1e3cf7800, 0x40e14b819b0180017628982c44c58260c361b0, 0x4cc14b819b01800163a9c0074600e706073b80, 0x4d814b819b0180017c28383841c700e1c73b80, 0x4d81498f9b0180017c28383841df0000073b80, 0x47014a3194618001bc243a6001c0ef01c73b80, 0x120e0d8000fc100f7c003847083c1e1e3cf7800, 0x41e14b6198c1800139ac6043630860630c61b0, 0x4f014b319e018001c3a3c0071e0c0c01c73b80, 0xc4c1c381101d800163a9c2c04600e706073b80, 0x481f181f903d8001878783003c1e01e3cf7800, 0x4c3118f191e18000fc1039807800e0e1c73b80, 0x181f461f903d8001878783003c1e01e3cf7800, 0x386147e193c18001e0007b0003c1e1e3cf7800, 0x481f461f903d800187a783003c1e01e3cf7800, 0x4c3143f191e18000fc3039807800e0e1c73b80, 0x4867461f903d800187a783003c1e01e3cc6000, 0x386149e193c18001e0007b0003c1e1e3cf7800, 0x1201ed8000c3d0f0780007c0fbc1e01e3cf7800, 0x4c3148f191e18000fc3039807800e0e1c73b80, 0x4ac139819f0180018c01381809c0e4e1d83b80, 0x4867481f903d800187a783003c1e01e3cc6000, 0x49614cc197818000f630980c63026064c361b0, 0x4a614c1990f180007e3818c03c198060c319b0, 0xc161c4c110318000f63099e063026064c361b0, 0xc261c419130180007e38183c3c198060c319b0, 0x4b81498f9c0180026399c03831c0e70e073b80, 0x4c314ac19c0180027c183807381300e1c73b80, 0xc107c41910c18002279d838010c9e98c0f7800, 0xc161c4c110318002399c638004ce68630c61b0, 0x4781438f9b018000e3b1c10701c7070e073b80, 0x4c31183f998180020f9f018001c3e3e7df0000, 0x13180c600131d838203983b383038170e073b80, 0x49c146c199818000fc3039182600e0e1c73b80, 0x4c31483f998180020f9f018001c3e3e7df0000, 0x49074c199e018002279d803010c9e98c0f7800, 0x49614cc19e018002399c600c04ce68630c61b0, 0xc431c2c1101d80027c183b00381300e1c73b80, 0xc4c1c381101d80027c183b00260700e1c73b80, 0x4cc144cf91e1800133acc007660cece0003b80, 0x41994c199631800127ad80436c08606c0f7800, 0x120f0cc00219d198303bcc060982cece0003b80, 0x443f143f8f8180010faf021f0003e3e7df0000, 0x4781158f8ce1800163a9c2c70000e70e073b80, 0xc03f143f0f8180010faf021f0003e3e7df0000, 0xcb0117e1083d8001f8207a700001e1e3cf7800, 0x113c0cc00207d1e040fb0001f87e3e3e7df0000, 0x4781458f8ce1800163a9c2c70000e70e073b80, 0xc03f443f0f8180010faf021f0003e3e7df0000, 0xcb0147e1083d8001f8207a700001e1e3cf7800, 0x450746618e31800139ac627300086e030c61b0, 0x44e147818cb1800169a962d3000265830361b0, 0xc8c147810c1d80017c283a98000700e1c73b80, 0x4781c18f0ce1800163a9c2c70000e70e073b80, 0x13000007e60ff83fbe03e003f0fc7e7efc00000, 0x807f307fe00003f3e03e003f0fc7e7efc00000, 0xa0e11fe1b0003f07c000780f03c1e1e3cf7800, 0x7c018fc1e0001e000f80f81f07c3e3e7df0000, 0x1f000007e00fe03fbe03e003f0fc7e7efc00000, 0xa0e187e1b0003f07c000780f03c1e1e3cf7800, 0x4f01b301980087033800780f03c1e1e3cf7800, 0x9431a8318600c784f0003a077800e0e1c73b80, 0x8cc1a8318600c784f01038076600e0e1c73b80, 0x9381a07198001f83e031c00701c0e0e1c73b80, 0xc059c1311c01c000bc1438871e10ec01c33980, 0xc0e1c1191c01c0009e1618c30f1866030319b0, 0x170143e1a6016000f823800f03c1e1e3cf7800, 0xc981c70120310302c62d82030f08606f0319b0, 0x481f121fa03d300207b000f03c1e01e3cf7800, 0x501f121fa03d300207b000f03c1e01e3cf7800, 0x513112f1a1e130023c30008721d0ec01c73b80, 0x510f128fa11d300223b000b82e17080e073b80, 0x417114b1a1616000ec2c002709c4e0e9c03b80, 0x51311631a4616000bc23008721d0ec01c73b80, 0x50e114e1a1c16000f82c000f03c1e1e3cf7800, 0x5067481fa03d300207b800f03c1e01e3cc6000, 0x52a14661a70100c3e030603300c06668cc61b0, 0x5067501fa03d300207b800f03c1e01e3cc6000, 0x516154c1a78100c2f020621363026064c361b0, 0x52615419a0f10c021e2603033c198060c319b0, 0x55075487a50d0302a1a1828c4c118e030c61b0, 0x526145c1a58100c3b030609304d06184c361b0, 0x14e143e1a1c16000f82c000f03c1e1e3cf7800, 0x506749e1b0c13002781e000f03c1e1e3cc6000, 0x416154c1b18100c2f00c621363026064c361b0, 0x59815701b6010302c601e2030f08606f0319b0, 0x5831503fb06118023c0f02077e00e0e1c70000, 0xae015861a0c13000781e000f03c1e1e3cf7800, 0x42995199b0310303861980c330d0660c0319b0, 0x58615067b0c13002781e000f03c1e1e3cc6000, 0x15810b818f01c0006389c23801c0e70e073b80, 0x58c15431b80118043c0039987800e0e1c73b80, 0xa1c15701b80106048c0039f81e00e0e1c73b80, 0x53318cf1a60160043c00398761cc0c01c73b80, 0xc2a1c861200d00c4783800cc3f158060c319b0, 0xc219c80720c10c0407b800cc33d8660c0f7800, 0x140f0a0f8c1dc0006389c2383018070e073b80, 0x140f0a8f8c1dc0006389c2383010070e073b80, 0x418f0a8f8c1dc0006399c2383010070e073b80, 0x428f0a8f8c1dc0006399c2383010070e073b80, 0x460f0a8f8c1dc0006399c2383010070e073b80, 0xb81418f8f01c0006399c23801c0e70e073b80, 0xa0f418f8c1dc0006399c2383018070e073b80, 0x108f4a0fb01d0c01839c02c00e07070e073b80, 0x460f418f8c1dc0006399c3383018070e073b80, 0x51874867930d300219b9800c3319860c0c61b0, 0x580f4a0fb01d0c01839e02c00e07070e073b80, 0x59074a87b10d0301a199823023118e030c61b0, 0x11c14cc1b18118013c18c19801c0e0e1c73b80, 0xa0f460f8c1dc0006399c2383018070e073b80, 0x51314c31b0610601cc1b01e001c0e0e1c73b80, 0x1060ef800031c307983d9c3383018070e073b80, 0x51874987930d300219b9800c3319860c0c61b0, 0x5807161fb0c130040786030c3c1e01e3cf7800, 0x5067161fb0c130040786030f3c1e01e3cc6000, 0x5807501fb0c130040786030c3c1e01e3cf7800, 0x5067501fb0c130040786030f3c1e01e3cc6000, 0x52a15861bc0100c4780018cc3f158060c319b0, 0x52195807bc010c04078180cc33d8660c0f7800, 0x5067861fb0c130040786030f3c1e01e3cc6000, 0xa1c1c701201d06048c3001f81e00e0e1c73b80, 0xc941c4c1201d0184f03001586600e0e1c73b80, 0xc8c1c431201d18043c3001987800e0e1c73b80, 0x13800003e707fc1f9f01f03e007c3e3e7df0000, 0x803f383ff00001f1f01f03e007c3e3e7df0000, 0xa0e11fe18e00c707c000780f03c1e1e3cf7800, 0xb00f0f8f87006073e03e00380e07070e073b80, 0x58614867a0f13002199818cc3319866cc001b0, 0x48794867a0f1300219b818c03319866cc001b0, 0x7c01a3c1b8001e000f80f81f07c3e3e7df0000, 0x1f800003e007e01f9f01f03e007c3e3e7df0000, 0xa0e198e18e00c707c000780f03c1e1e3cf7800, 0xb00f8c0f87006073e03e00380e07070e073b80, 0x42875807ac0d03026187830c3c1601830c61b0, 0x140789e0040ccf03666018430b319866cc001b0, 0x50e1b30181c078033800780f03c1e1e3cf7800, 0x8b81a58180e0ec061c08380741c700e1c73b80, 0x9e01b18180e0bc019c0038f801c0e0e1c73b80, 0x8c0f807f87006073e3be38380e07070e000000, 0x140789e0040cd30366001e43cb319866cc001b0, 0xc261c1c1380180c2b00498935b106184c361b0, 0xc05902f13301b0006c013b1809c0e4e1c03980, 0xc09912b130c1b00078003bc003c0e1e0cf3800, 0xc01f17e130c1b00078007bc003c1e1e3cf7800, 0xc20717e130c18c0198007bc003c181e3cf7800, 0xc16119c1183180c2b010981358126184c361b0, 0xc01f1be11e0198023810780f1c01e1e3cf7800, 0xc2071be11b018c029810780f4c0181e3cf7800, 0xc16149c1183180c2b014981358126184c361b0, 0x1f1c10f198186028c1438874610e001c73b80, 0xc2074a611b018c029810780f4c0181e3cf7800, 0xf01c01f1e0198023810780f1c01e1e3cf7800, 0x1931c10f198186028c1038074610ec01c73b80, 0x4931c10f198186028c1438074610ec01c73b80, 0x48e1c01f1e0198023810780f1c01e1e3cf7800, 0xc0e1c01f1e0198023810780f1c01e1e3cf7800, 0xc271c20f1b018c021c1839070e1800e1c73b80, 0xc231c20f198186028c14388746100f01c73b80, 0xc299c28718c18302861618c34310078c0319b0, 0xc099c20718c18302861618c34318078c0319b0, 0xc261c2071b018c029810780f4c0181e3cf7800, 0x2701c0e11e0198023810780f1c01e1e3cf7800, 0xc281c11918c18302861618c34310660f0319b0, 0xc261c1c1183180c2b014989358106184c361b0, 0xa0f118cfa60146040390c39819ccece0003b80, 0x25c1c20f19818602039cc19801cc00e6183b80, 0x18511701b80116044c0039d01e00e0e1c73b80, 0x1a411701b8011184700038d81e00e0e1c73b80, 0xc381c31918c18302461a19432306006f0319b0, 0x1a811581b8011c041c0038b84e00e0e1c73b80, 0x185115c1b80116044c0039d04600e0e1c73b80, 0x1a4115c1b80116044c0038d84600e0e1c73b80, 0x1a5115c1b80116044c0038d04600e0e1c73b80, 0xa1c126c1b80116040384c16701d300e6183b80, 0x3a813581b8011c001c0038b84e00e0e1c73b80, 0xa0995461b80108c4980219bc6308686c0319b0, 0xa0715581b8010384e00039f84e00e0e1c73b80, 0x89418701a0610076c013025801cf0b01c73b80, 0x80a98e01a00d4c051808600f03de01e2cf5800, 0x84a18e01a0314c050189803c0b18678b0319b0, 0x80a98a61a00d4c051808600f43d801e2cf5800, 0x331c10f3061b0003c043b6021c0ec01c73b80, 0x2b1c01f30c1b00078007bc003c0e1e1cf3800, 0x731c40f306198003c1039e01800e0e1c73b80, 0x84a18b81a03140356009803c4b00678b0319b0, 0x12c1c04f33018181e0003b1809c0e4e1d83b80, 0x84a98a61a00d4c051808600f42d801e2cf5800, 0x14c1c40f306198003c0039e06600e0e1c73b80, 0x1331c10f3c0186018c00387821c0ec01c73b80, 0x12c1c04f3301b0006c003b1809c0e4e1d83b80, 0x1331c10f3061b0003c003b6021c0ec01c73b80, 0x12b1c01f30c1b00078003bc003c0e1e1cf3800, 0xc481c3013031830186061b3020c8678f0319b0, 0x2a9c21930c18c0198007bc003c061e2cf5800, 0xc501c20f306186018c043b6001d00f01c73b80, 0xc601c20f306186018c043b6021d00f01c73b80, 0xc681c2873031830186061b3020d0078f0319b0, 0xc481c2073031830186061b3020d8078f0319b0, 0xc4a1c261300d80c18187830c281801e3cf7800, 0xc419c20730c18c0198007bc000c181e3cf7800, 0xc601c20730c18c0198007bc003c181e3cf7800, 0xc681c3813031830186061b3020c0678f0319b0, 0x80a98781a00d4c051808610f03c601e2cf5800, 0x80a78607a03140356009813c0f18078b0301b0, 0x88a98781a00d4c051808610b03c601e2cf5800, 0x578189f1ac01038660003b070e0700e1c73b80, 0xa8a18781a0314c050189812c0f00678b0319b0, 0xa8618661a3014305060819c330c1878f0319b0, 0xa4c188cfa60146040390c39801ccece6183b80, 0xa0f188cfa60146040390c39819ccece0003b80, 0x5107a079a60143042190638c1cce6e030001b0, 0xa8c1a0f1a60146040390c39819ccece0003b80, 0xa941a701a06158040393025801cf0b01c73b80, 0xa8c1a4c1a60146040390c39801ccece6183b80, 0x8e01a861a3014305060818c330c7878f0319b0, 0xc941c70120610076c013025801cf0b01c73b80, 0x4710b318c610e060c183a07300c00e1c73b80, 0x14710b318c610e060c083a07300c00e1c73b80, 0x54c10bc18d81098630083a07260300e1c73b80, 0x281f17e191c1380438207b8003c1e1e3cf7800, 0xc01f17e111c1380438207b8003c1e1e3cf7800, 0xd181107f101d038403b800380fc7e7efc00000, 0xa01f179983c180c1e0219bcc0cc66060cc6000, 0x50e1281f91c1380438207b8003c1e1e3cf7800, 0x31312c31b0613800301b01e001c0e0e1c73b80, 0x50c14b819b0100756028c0074e00e706073b80, 0x54c14b819b0100756028c0074600e706073b80, 0x51c14bc1998100753028c0076600e0e6183b80, 0x57014b319e010075c023c0071e0c0c01c73b80, 0x4d81498f9b0103856028383841df0000073b80, 0xa70148e191c1380438207b8003c1e1e3cf7800, 0x4c914ac18f0100778007c0900c0300e1c73b80, 0x57014ac18f0100778003c0980e0300e1c73b80, 0x5c114ac18f010077800780900c0300e1c73b80, 0x55814b818f01038660083a070e0700e1c73b80, 0xa0994a618cc108c6181a1a432311886c0319b0, 0x1f1c10f146126048c243a6021d0e001c73b80, 0x48e1c01f11c1380438207b8003c1e1e3cf7800, 0x4c71c40f10e11c041c3039c07000e0e1c73b80, 0x50e1c01f11c1380438207b8003c1e1e3cf7800, 0xa03f423f1c01c0017008f81f07dc03e7df0000, 0xb181438f1c01c0011c0838c731c7070e073b80, 0xc03f423f1c01c0017008f81f07dc03e7df0000, 0xc131423f1c01c0017008f81f07dc00e7df0000, 0xb0c147811c01c001038cc0f80e00e0e1c73b80, 0xc0e147811c01c001160e98d304c585830361b0, 0xc1c146c11c01c0014c0b386701d300e6183b80, 0x42e1a01f83c180c198261b3c30d06183031800, 0x4781c18f1c01c0011c0e38c701c7070e073b80, 0x3e00e600238041f00f80f8e007e3f3e7df0000, 0xc131c03f1c01c0017008f81f07dc00e7df0000, 0x6780607fc0fec0060001f83f0fc7e7efc00000, 0x7301331fe1c000f30030018f63ce0e03cf7800, 0xc047c1191c01c0017008f81f07dc0267dc0000, 0xc059c1311c01c0017008f81f07dc00e7d30000, 0x38075981f0c000f06618030033d9e60c0f7800, 0x1f017301966020723c03c0071e0c0c01c73b80, 0xc701a0e1303cc707c000000003c1e1e3cf7800, 0x58075419b8010c031807810c40de01e3cf7800, 0xa1075419b8011803180d804f10c9e98c0f7800, 0xa16154c1b8011803060c607304ce68630c61b0, 0x70c0bc00078078000fc0fc1f07c3e3e7df0000, 0xc431c03f21811803303c001f01c3e3e7df0000, 0xc807c41920c10c031836010c40de01e3cf7800, 0xc981c701203103030631810310c7878f0319b0, 0x483f283f938130047020fb0007c3e3e7df0000, 0x4c31283f998118053020f98001c3e3e7df0000, 0xb807407f83c1c001e001e03c0fc7e1e3c00000, 0xc03f283f138130047020fb0007c3e3e7df0000, 0xd181298f10e130041c203b0031d8e70e073b80, 0x52194c19b0310c06181019033c1e01e3cf7800, 0xa1074c19b0311806181218436c09e98c0f7800, 0xa5814c19b0311806181218434c09e1ec0f7800, 0xc03f483f138130047020fb0007c3e3e7df0000, 0xd181498f10e130041c203b0031d8e70e073b80, 0x49074c199e010305c022783010c9e98c0f7800, 0x49614cc19e0100c5c023980c04ce68630c61b0, 0xd1814f01183103050628183010c7878f0319b0, 0xa431a2c1901d300403a7c300381300e1c73b80, 0xd0c1a381101d300403a4c3003e0700e1c73b80, 0x4c31c03f198118053020f98001c3e3e7df0000, 0x7800607fc0fe3c01e001f83f0fc7e7efc00000, 0x3e011e1ff00030f0078780f03c1e01e3cf7800, 0x807f607ff0003c01e001f83f0fc7e7efc00000, 0xc00f307f78018380e00e003f0fc7e7efc00000, 0x58613e01f0003c007800780f03c1e1e3cf7800, 0x900f2781cc004c7203be00380e07070e073b80, 0x8c313b01c600c7803c1038077800e0e1c73b80, 0x99812781cc004c72039838380e07070e073b80, 0x3e01861ff00030f0078780f03c1e01e3cf7800, 0xb007c8070f00b0c3860780f00c0601e3cf7800, 0xa819c8070f00b0c5818780f00c0601e3cf7800, 0xa071c00f3c00c386038600c00fc7e7efc00000, 0xc01f0e1f30c1b002078078c03c1e01e3cf7800, 0xc207099f30c18c0207807b0033d9860c0f7800, 0xa3811d8130318c03018818300f07878f0319b0, 0xc5811c613031830321821980430e66630c61b0, 0xc0874a073c018302078078c00fc787ef000000, 0xc0a94a193c0180321e01e0c00fc667eac00000, 0xc0994a073c018302078078c00fc787ecc00000, 0xa7014c0f30619802039038601e0f0f01c73b80, 0x866147817301c3000798030003c1e1e3cf7800, 0xa03f503f38016000f00f001f07c3e3e7df0000, 0xc03f503f78016000f00f001f07c3e3e7df0000, 0xc981518f6c0130021c21c00731d8e70e073b80, 0x881f411f2e01e000478079701c01ee03cf7800, 0x58079861430d0f01861e03c00cc661830c61b0, 0x3e01e60110cc8cc0660198cc3c1e0060cc61b0, 0xc02bc0872e01e000478079701c01ee030f5000, 0xc039c0872e01e000478079701c01ee030f1800, 0x501f131fa1c07804c7b0000f03ce0e03cf7800, 0x5807119fb0c03c04679800cc03c1e60c0f7800, 0x5067119fb0c03c04679800cf03c1e60c0c6000, 0xc01f131f21c07804c7b0000f03ce0e03cf7800, 0xbe01601f80f0f0007800780f3c1e01e3c31800, 0x82e15807e00c33027807830c30d061830c61b0, 0x8b815819e0303c0261861a3003c1e60c0f7800, 0x5067501fb0c03c04679800cf03c1e60c0c6000, 0x52a15861bc0000f4798060c33cd461830c6000, 0x52195807bc000f041f86003c0fc661e3c00000, 0x5067819fb0c03c04679800cf03c1e60c0c6000, 0x503f83f1a01c7804fc3000781e00e0e1c70000, 0x7c001c3f387e01f00f8f01e07803e3e7df0000, 0x3e011e1fdc0080f0078780f03c1e01e3cf7800, 0x803f1c3ff80001f00f8f01e07803e3e7df0000, 0xc00f0f8f67007c0303b038380e07070e073b80, 0x860f01ffc0e00c706387f8ff3e1f0000000000, 0x807f0f8f67007c7303b038380e07070e000000, 0x18e00401e603d8f03807804f03c1e01e3cf7800, 0x4f013701ce0087023800780f03c1e1e3cf7800, 0x880f3381c700a07103a1c3c00e07070e073b80, 0x99813071c0e0bc01e0003b3801c0e0e1c73b80, 0x3e01901fdc0080f0078780f03c1e01e3cf7800, 0x860f818fc0e00c706387f8ff3e1f0000000000, 0x9831c431061d8072f00f020778030307df0000, 0xb301d031181c18700fb30198660c0c07df0000, 0x2871818fc0e0c074039e03c00fc7e70e000000, 0x8c0f807f67007c7303b038380e07070e000000, 0xa83184f1061ce1f5038f01e060030301c70000, 0xc199261f40cdf0006000780f3c1e0060cc6000, 0xc00f087f3301838203803b000fc7e7efc00000, 0xc231093f318180724c04c30027d0ec07df0000, 0xa07118713301838203803b000fc7e7efc00000, 0xc00f18713301838203803b000fc7e7efc00000, 0x1e81818f3c01cc008380383821c7070e073b80, 0x1e811d413981d8010380381806070b01c73b80, 0x1f011d413981d80103803818060f0b01c73b80, 0x35810b8f2f01cc0083803a3801c7070e073b80, 0xc01f0ae72cc1c300a1821a8c10d18e630c6000, 0xc03f0bf12d81c600cc04c2072600e0e1c70000, 0x1ac116c12f01cc0083803a1801c30706073b80, 0x38c116c12f01cc0083803a1801c30706073b80, 0x398117812f01cc0083803a3801c7070e073b80, 0x35811ac12f01cc0083803a1801c30706073b80, 0x35811b812f01cc0083803a3801c7070e073b80, 0x16c11af12d81c600cc0402072600e0e1c73b80, 0x34c11bc12d81c600cc00c2072600e0e1c73b80, 0x34e11b612cc1c300c6006243230868630319b0, 0x34c11af12d81c600cc0402072600e0e1c73b80, 0x34e11a792cc1c300c6040243230868630319b0, 0x34671a792cc1c300c60402432308686f0001b0, 0xc067219f2f013c06180078cf03c1e60c0c6000, 0xc03f24cf27811e060c103a676600e0e6180000, 0xc03f23f13e0178040383c0781e00e0e1c70000, 0x1b0134c12d81c60083803a1801c30ce6183b80, 0x51c126c1398160040388c1982600e0e1c73b80, 0x165135c12d81c60083803a9801d200e6103b80, 0x1ac135c12d81c60083803a9801d300e6183b80, 0x16c134f12d81c60083803a9801d30ce0003b80, 0x1ac134f12d81c60083803a9801d30ce0003b80, 0x1ae134792cc1c300a1801a8c10d18e630001b0, 0x28e1266138c16304400079803001e1e3cf7800, 0x2781441f3b014c04180079300c01e1e3cf7800, 0x2f01441f3e015804380078701c01e1e3cf7800, 0x2f01c01f3e0178043800780f03ce0e03cf7800, 0x4fc08fc0c0608074338cc01f87e0e0e6180000, 0x8f10671c70063841c3039803000e0e1c73b80, 0x998131f18ce04c738398383830180000073b80, 0x8f010fe1e1c018f3c03c000f03c00003cf7800, 0xa98161e12cc0f0058000780f301801e3cf7800, 0x881f601f6c00f000780780f003c1e1e3cf7800, 0xc067601f7c00f0007800780f3c1e01e3cc6000, 0x2c71138fc01c7c04e031c00701c7070e073b80, 0xa01f461f3c01c0007800780f3c1e01e3cf7800, 0xc01f461f7c01c0007800780f3c1e01e3cf7800, 0xd03143f15e016004038f00781e00e0e1c73b80, 0x60f1143fc860187403af021f78030301c70000, 0xc067461f7c01c0007800780f3c1e01e3cc6000, 0x4f01301fe1c000f3c03c000f03ce0e03cf7800, 0x3e01c01f7c01f000078078f03c1e01e3cf7800, 0x9f01e0e1003cf807c003807003c1e1e3cf7800, 0xc331c0f1601d80703c03c07f1fccece0000000, 0x2f019b01c01c27803c13c07801ccece0003b80, 0x7301b0c1061c067303b039e078030306183b80, 0xac319c31801d1e04038f018761c30307df0000, 0x57010f31781d40703c03c060180cece0003b80, 0x93812c71c01c7c04e031c00701c7070e073b80, 0x55c133c11e1c507303a0381806030307df0000, 0x830f60f1c860187403af021f78030301c70000, 0x9607087f833070321fa1e0c00f07866cc00000, 0x6831830fc860187403af020778030307df0000, 0x98c187c1c01c5e06301cc21801c0e0e6183b80, 0x93818f81c01c7c04e031c00701c7070e073b80, 0x860f0e0f330070759c0038383018070e073b80, 0x50f1b00f81e06073f03c00180603e3e1c70000, 0x96078867833070321fa1e0c00f07866cc00000, 0x7980260e8ce000701c183f07b018070e073b80, 0x40f1b00f866180703c03c07f1fccece0000000, 0x5431830fe060187303a039e078030307df0000, 0x9407838780f01c3387a860f03c060183031800, 0xb107948780f18433062061b06c09e98c031800, 0x1c330300e601f80783c03c07f1fccece0000000, 0xd0c18c0f066060703f80f8781e0cece0000000, 0xa1f051fa60060f738007880400e0e03cf7800, 0xa01f051fa60060f738007980400e0e03cf7800, 0xa1612cc13801580406039813630e68630c61b0, 0xc1612cc1380140c4c0039813630e68630c61b0, 0xc1312c3138014604c000f8077803e0e7df0000, 0xc03f243f38014604c000f81f7803e3e7df0000, 0xc131243f38014604c000f81f7803e0e7df0000, 0x5431a03f38014604c000381f7803e3e7df0000, 0xc03fa03f38014604c000f81f7803e3e7df0000, 0xc131a03f38014604c000f81f7803e0e7df0000, 0xa207a119380158041802784f6c09886c0f7800, 0xa261a1c13801580406039873630862630c61b0, 0xc047a119380158043000f81f7803e267dc0000, 0xc059a131380158043000f81f7803e0e7d30000, 0xc071a131380158043000f81f7803e0e7c70000, 0x51f8c1fa60060f738007980400e0e03cf7800, 0x173000c1e99c000f307f07d80600e0e03cf7800, 0xa01f8c1fa60060f738007980600e0e03cf7800, 0x443f243f29814604c000fa1f6003e3e7df0000, 0x5431243f29814604c0003a1f6003e3e7df0000, 0xc03f243f29814604c000fa1f6003e3e7df0000, 0xc131243f29814604c000fa1f6003e0e7df0000, 0x260725192e01580418027a4f0c09886c0f7800, 0x266125c12e01580406039a73030862630c61b0, 0x7c00607fc0fe1c00e001f83f0fc7e7efc00000, 0x7301331ff80000f03803818f63ce0e03cf7800, 0x546125c12e01580406021a73030e62630c61b0, 0x1c314f01f8000780fc0f000701c0e0e1c73b80, 0x17814d81e300107383a038380e07070e073b80, 0xc04725192e0158043000fa1f1803e267dc0000, 0xc05925312e0158043000fa1f1803e0e7d30000, 0xc07125312e0158043000fa1f1803e0e7c70000, 0x2531443f2e0158043000fa1f1803e0e7df0000, 0x50c0acc0860001f40fbc001f87e3e3e7df0000, 0x5431443f29814604c0003a1f6003e3e7df0000, 0xa03f443f29814604c000fa1f6003e3e7df0000, 0xa831443f29814604c000fa076003e3e7df0000, 0x9831c431061c5e03fc1f000701c00001c73b80, 0x94c1c431061c5e03fc2cc00701c00001c73b80, 0x9071c00f1f0063831fb038000007e7efc00000, 0xa9815701283140c418021b030c07878f0319b0, 0xa831543129814604c0003a076003e3e7df0000, 0x84e183617000b30079861b0c20c861830c61b0, 0x861f0e1f50c0b30187a078c0301801e3cf7800, 0x97010f0f50609981c3a038601e0c0c01c73b80, 0xce10b615c00b30079a6180c20c861830c61b0, 0x90e10b615c00b30079a4180c30c861830c61b0, 0xbc181cf5c00b60073a4381821c0e306183b80, 0xb86046600c3d00f060187f0fb01801e3cf7800, 0x9701870f50609981c3a038601e0c0c01c73b80, 0x344133013c018e020c00c007360f00e1c73b80, 0xc067161f6c013c0007a7830f0c0601e3cc6000, 0xc03f170f66011e0103a3c3871e030301c70000, 0x233183c13860e787300039806000e0e1c73b80, 0x2cc198c10e60f984cc00380701cc0c01c73b80, 0xc1c0b1c01c01f0000fc0fc1f07c3e3e7df0000, 0xa03f503f23810e038038001f07c3e3e7df0000, 0x89c186c160016600cc3039182600e0e1c73b80, 0xc907c88760c103c121ac6230630e6e030001b0, 0xc2a1c861603100f0783818cc3f158060c31800, 0xc219c80763010f0007b980cc33d860000f7800, 0xcf008fc0201d0784c383c01f87e30301c70000, 0xf816381b70020761c1038070e07070e073b80, 0x11f00601ef1c03809c040780f1c0e0e03cf7800, 0x71c0703fe07e70038038001f07c3e3e7df0000, 0x6701271fbe0000f63800780f1c0e0e03cf7800, 0xb00f0f8f07e07c73e03e00380e000000073b80, 0x838f7c0f38e01f80fc0e01c070000000073b80, 0x8c1f1c1fa6006707078381806001e1e3cf7800, 0x8f01170fa1805985c3a0c0071e0c0c01c73b80, 0x1871860f13e183f3e01e00070e0700e1c00000, 0x4c71407fe01c1c031c31c00701c7e7efc00000, 0x7e100ff0fc03f003f83f87f03c1e1e0000000, 0x180fc00f1f018383e01e003801c0e70e073b80, 0x83e1431f803de000f80f818f63c00003cf7800, 0x7981078f0f1c03f01f983b070e07070e000000, 0x3c0f407f80fc7c00fc0fc0380e00e0e1c00000, 0xcf813c0f00fc03f0fc0fc0380e00e0e1c00000, 0x281951999c0d0304019980f033198060cf7800, 0x601f38e171c0c701c01c038003c1e1e3cf7800, 0xc01f07e10fc03f003f83f87f03c1e1e0000000, 0xa00f460fb30003819c183b073018070e073b80, 0x53318cf1a60060773c003980600c0c01c73b80, 0x54e18ce1803d180307a07980600e0e03cf7800, 0x70c123f1a19c7803038cc0781e00e0e0003b80, 0x43e10fe1863de000f80f800f03c00003cf7800, 0x81e18c61a0305b0539ac0043630860630c61b0, 0x98e0e0e00e00c0fe07dc038003c1e1e3cf7800, 0xc3314cf1581d0074c033c180600c0c01c73b80, 0x1007e0f80781fe078fc0fc0380e00e0e1c00000, 0x1e180007e0c1c03f81fde3bc70e07070e000000, 0x860f807fc30003f1839e3bc70e07070e000000, 0x81998c19600158c121ad80436c08606c0f7800, 0xc8c1c431660118703c30399878000001c73b80, 0x32612c6170c0c3c0661019033319866cc001b0, 0x39412cc17180c7808c103807660ce8e0003b80, 0x31312c3170613980039b01e001c0e0e7df0000, 0x31412cc1718127800398c19801cce8e0003b80, 0x38c12cc171812780039cc19801ccece0003b80, 0x38c128f171812780039cc38001ccece0003b80, 0x2a6126614cc03f0460187a0f000001e3cf7800, 0x34612a614cc03f0060087a0f000001e3cf7800, 0x92618c614030c3c6601019033319866cc001b0, 0x11991c19363158c5218180436c08606c0f7800, 0x13e1131f27c11f0407b0018f63c00003cf7800, 0x831f131f21c11f0407b0018f63c00003cf7800, 0xa981198f20e10f840398033831d8e000073b80, 0xa2611c61303143c5018601033319866cc001b0, 0x13c115b127611d8413a001a749c00001d83b80, 0x13e115e127c11f0407a0018f43c00003cf7800, 0x1ae115e127c11f040780008f43c00003cf7800, 0x1cc184cf30614785038c0007660cece0003b80, 0x82999819400db0c260061b3030d0660c0f7800, 0x7c0023e0263c18f00783818fe3e00003cf7800, 0x83c181cf38005781738738874600e300003b80, 0x80798319380056c14f84f89358026c04c30000, 0x1780007e04c3c30f078187f0f800001e3cf7800, 0x8781838fb0002f82e38e3a3801c70000073b80, 0x81e18661b0002bc2b98b9a8c10d180630001b0, 0x1660011f0531c4c741c183b3830381000073b80, 0x1fc01c3f387ee1f70f8000000003e3e7df0000, 0x6701271f8fc000f6381c7b8f00000003cf7800, 0x18716071a3e04075e0003bc00fc7e0e1c00000, 0x107e0601ef1c03809c05c7b8f00000003cf7800, 0x1800000fefe0007f83fc3f87f1fcfefe0000000, 0x80ff20ffc00007f7c003f87f1fcfefe0000000, 0x9e012e1fc00070f4780078f03c1e01e3cf7800, 0x7c019fc1c0001e000f80f81f07c3e3e7df0000, 0x1e00000fe3e0007f83fc3f87f1fcfefe0000000, 0x9e018e1fc00070f4780078f03c1e01e3cf7800, 0x6e019e01c00000f4780078f03c1e01e3cf7800, 0x880f9381c0003c761c103bc00e07070e073b80, 0x8c319b01c0005f850383c0077800e0e1c73b80, 0x87819981c0005c751c083a3801c7070e073b80, 0x5313c0199811180438bc08701d0ec01c73b80, 0x53130c19981118043b8c08701d0ec01c73b80, 0x5c133019e01058013b2c02701c4e0e1d83b80, 0xf0130c18781418103acc0071e00e0e1c73b80, 0x5312a31a461260043a43a6001d0ec01c73b80, 0x258133019e01038003b1c04701c8e0ee073b80, 0x2e0131818f0103800399c0f801c0e0e1c73b80, 0x6712871a0e12c0083a83ac001d800e1c73b80, 0x1f12a31a461260043a43a6021d0e001c73b80, 0x15312a31a461260043a03a6001d0ec01c73b80, 0x13812871a0e12c0083a03ac041c700e1c73b80, 0xac139818f00c1818c01380709c0e4e1d83b80, 0xcc1383181e0d800f01038076600e0e1c73b80, 0xcc120f1b0601e06c01038076600e0e1c73b80, 0x140e08700303d00f7c003847083c1e1e3cf7800, 0x13c1233181e078033030c00701c0e0e1c73b80, 0x36012871a0e12c0003a03ac001df00e1c73b80, 0xac121b18f00c1878001380709c0e4e1d83b80, 0x48e128e1a1c1380007a07b8003c1e1e3cf7800, 0xab1266183c0f0066000780703c0e1e1cf3800, 0xbc1263181e0f0063004380721c0e301c73b80, 0x53812d81ab01038083a0383841c700e1c73b80, 0x50e128e1a1c1380007a07b8003c1e1e3cf7800, 0x87812871a0e11c0103b039c00e00e0e1c73b80, 0xa70128e1a1c1380007a07b8003c1e1e3cf7800, 0x33012fe19e01070007b3800f03c1e1e3cf7800, 0x28e137e1a1c1380007a07b8003c1e1e3cf7800, 0x26611fe183c0f0066000780f03c1e1e3cf7800, 0x103c03c007f83fe080f80f81f07c3e3e7df0000, 0x5e012fe1dc000f040787800f03c1e1e3cf7800, 0x5f01271fce0000f63800780f1c0e0e03cf7800, 0x43c13fc18781e0000f80f81f07c3e3e7df0000, 0x7815981d30023848391c10701c700e1c73b80, 0x67015b01d60000f438007a7003ce0e03cf7800, 0x6e015e01dc000f040787800f03c1e1e3cf7800, 0x84715381c700438503a1c2077000e0e1c73b80, 0x81e15e01dc000f040787800f03c1e1e3cf7800, 0x670147e1ce0000f6381c7b8f00000003cf7800, 0xf815b81c70020761c1038070e07070e073b80, 0x33014f019e01070007b3800f03c1e1e3cf7800, 0x103c0fc0007821e080f80f81f07c3e3e7df0000, 0xbc0143c18781e0000f80f81f07c3e3e7df0000, 0x10700f80001fe07f83f83f87f1fcfefe0000000, 0x60e140fff00038000783f87f1fcfefe0000000, 0x80ff40ff8e01c0003f83f87f1fcfefe0000000, 0xa0e140ff8e01c0000783f87f1fcfefe0000000, 0x67015f01ce0000f63800780f1c0e0e03cf7800, 0x480f6071f0001c010391fa387007e7efc00000, 0x900f4671c0e04075e021c3c001c0e7efc00000, 0x4c316701f00000703c1fc1e001c0e0e1c73b80, 0x818f4671c0e04075e021fbc001c0e70e000000, 0x4b816581f0000380839e3a070e07070e073b80, 0x900f6071cc008c0203a1c3c00fc7e7efc00000, 0x98076861cc008c000781e3c00fc7e7efc00000, 0x94316831c600860103a039e07803e3e7df0000, 0x90e160e1d80098000780787f1fcfefe0000000, 0x3ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0xf801783f007c3e01f01f03e007c3e3e7df0000, 0x401f9e01403df000780780f03c1e01e3cf7800, 0x60e1c70131c000f7c000780f03c1e1e3cf7800, 0x4f01bc0107c187000780780f03c1e1e3cf7800, 0x13000cf0001fe07f83f83f87f1fcfefe0000000, 0x5e014e1fe0000f03878078f03c1e01e3cf7800, 0x3e01ce01203d0f00078780f03c1e01e3cf7800, 0x80ff40ffe00078003f83f87f1fcfefe0000000, 0xa0e140ffb00138000783f87f1fcfefe0000000, 0x60e15701e00000f3c023800f03c1e1e3cf7800, 0x880f5381e0004381e3903bc00e07070e073b80, 0x8c315b01e0002072fc03c0077800e0e1c73b80, 0x5e018e1fe0000f03878078f03c1e01e3cf7800, 0x1f0000f0001fe07f83f83f87f1fcfefe0000000, 0xa0e180ffb00138000783f87f1fcfefe0000000, 0x87815981e0002382e3883a3801c7070e073b80, 0x8f015701e0004701c780780f1c0e0e03cf7800, 0x6600261e8fc0c0f678180700800001e3cf7800, 0x900fa0718c018c0203a1c3c00fc7e7efc00000, 0x9807a8618c018c000781e3c00fc7e7efc00000, 0x9431a8318601860103a039e07803e3e7df0000, 0x81e18661300057355e0a1a8c10d180630001b0, 0x17811d813b006f84e381c10701c70000073b80, 0x4f000fe0983d8703c07c04000001e1e3cf7800, 0x718031f0931c338203983b3830381000073b80, 0x19c116c139806674fc0039182600e0e0003b80, 0x81e18c6120305bc539ac0043630860630001b0, 0xf8133812f1d5f8103a1c0070e000000073b80, 0x4e1e8fe0603d8f0380780400000001e3cf7800, 0x11e11c6136c05bc539806043630860630001b0, 0x633023f0a61c660303b3c180e0200001c73b80, 0x1f011b3136605f85c38300071e000001c73b80, 0x4ce00fe0983d9803387384000001e1e3cf7800, 0xe00be06103003006000a9aac14d5826b0361a0, 0x610b6047c2303006000b62931b126c04d061a0, 0x61896161c3803006000b1a9c18d380660c19b0, 0xe089e061020c3006000b1a9c18d38c060c19b0, 0x610b6161c24c3006000a9aac14d5880b0361a0, 0xe141e0a1040c20c6000e623370060268cc61b0, 0xe023e01903803806000ec2271604e0e1d83180, 0xe00be0610b003806000d62530b0a626b0361a0, 0xa521a4c134013c060006623303066464cc61b0, 0xa423a41903812586000ec2276004e0e1d83180, 0xa489a46106013606000b1a9c00c38c660c19b0, 0x245322a94c313306000f820f300061e2c65800, 0x265122a94c313306000f820f300061e2c75800, 0x2531940f42613186000bc2871810ec01c73b80, 0x25999487423130c60009e2c30c18660c0319b0, 0x274126a14cc13c06000e623303006268cc61b0, 0xa419a4c132012d86000ac2274004e4e1d83980, 0x634162a14cc020c6000e623330006268cc61b0, 0x256123c14b8126c6000b629340026184c361b0, 0x158125614b8126c60009629340126184c361b0, 0x258925614b812636000b1a9c401380660c19b0, 0x25c125474b8126c6000b629340126184d061b0, 0xe141e0a10c0c30c6000e623330060268cc61b0, 0x256123274a4d2536000a9aac4005880b0361b0, 0x254723274a4d2536000a9aac4005880b1061b0, 0x253925274a4d2536000a9aac4015880b1301b0, 0x2571250f4a1d2476000a3ab84017080e073b80, 0xa489a461020d2636000b1a9c40138c060c19b0, 0x250b25614a4d2536000a9aac4015880b0361a0, 0x254b25474a4d2536000a9aac4015880b1061a0, 0x23a114e14bc12c36000c1a3c400581830319b0, 0x247914b948f1233600091acc40198668c001b0, 0x2345212b460d3306001a18bc2301880f0111a0, 0x2351232946313306001a60b320c0680cc441b0, 0x258724a74b0d233600099acc401986080c61b0, 0x258b24a74b0d233600099acc401986080c61a0, 0x149925994b312c36000c1a3c4007860c0319b0, 0x9066901ecc0040f4783800f00ce671e3cc6000, 0x229320e945c13c060006e32307008460881930, 0x278122e145c13c0600069b2c04c065830361b0, 0x24c923a145c13c060006e32306018460c819b0, 0x26c123a145c13c0600069b2c04c065830361b0, 0x26c123a945c13c060006e32307010460cc19b0, 0x26c323a945c13c060006e323070104608c19b0, 0x94c188f1c6002786038cc38001cc0c01c73b80, 0x99078b19c0c038c62191e23010ce6e030001b0, 0x8a0f380fc30030701c1e02c00e0700e1c73b80, 0x99814199cc0083026198183c3319860c0319b0, 0x940f8a0fc30030761c0e02c00e0700e1c73b80, 0x98998a87c0c03436461982302311886c0319b0, 0x89998987cc00433466219b0030d8660c0c61b0, 0x92999199c0c04c3586201b3030d0660c0c61b0, 0x82999819c0c04c3586061b3030d0660c0c61b0, 0x92618867c30070c419b060c030d8660c0c61b0, 0x92998e19c0c04c358624183030d0660c0c61b0, 0xa10f608f150038070009c08711c0e70e073b80, 0x2b801d80e3004381038838070e0700f1e73b80, 0xe061e027150038070009609314c2658b0361b0, 0xe00be061150038070009609314c2658b0361a0, 0x60a92299c1303807000b808f03c06e00cf5800, 0x13c01cc0e1805181438038874600e301e7bb80, 0xe023e01909803807000ac0a701c4eb01d83180, 0xe019e00f09803807000ac0a701c4eb01d83980, 0x60b96067c1c03807000a60b30cc66980cc01b0, 0x60c5602bc10c3807000b808f03c1ee030d5000, 0x60d160a9c1303807000b808f03c1ee00c75800, 0x60e160b9c1c03807000a60b30cc66980cc01b0, 0x60636059c0e03807000ac0a709c4eb09c03180, 0xe051e029010c3807000b808f03c1ee03075800, 0xe00be06115004c058021601334d2658b0361a0, 0xe089e061160048358020e06038cc63860c19b0, 0xa289a161180d660401a0e180070361e6cf0000, 0x8c81a86126014e058020980c2b0d8264c361b0, 0xa889a86126014e058020e00338cc63860c19b0, 0xa051a029170144c58025800313c1e1ec075800, 0xa015a02b17014435802460301cc666630c40a0, 0xa055a02b17014435802460301cc666630440a0, 0xa851a829070144c58025800313c1e1ec075800, 0xa9018c0f24614985802038603e1c00e1c73b80, 0xa9818c87243148c5802218302f16006f0319b0, 0x8d01a80f24614985802038601e1c00e1c73b80, 0xa901a80f24614985802038603e1c00e1c73b80, 0xa981a887243148c5802218302f16006f0319b0, 0xa8318c0f25814385802038c03e1300e1c73b80, 0xa8398c27258142c5802098c03b118264d301b0, 0xa831a80f25814385802038c03e1300e1c73b80, 0xa839a827258142c5802098c03b118264d301b0, 0x8c21a81925814385802038c03a1300e1c73980, 0xa823a81925814385802038c03e1300e1c73180, 0xe00f604f05804c058006c31809c0e4e1d83b80, 0xe019604f05804c058006c31809c0e4e1d83980, 0xbc026c0b18031860c04380721c0e301e7bb80, 0xe019e00f05804c058006c31809c0e4e1d83980, 0xe023e01905804c058006c31809c0e4e1d83180, 0xe00f601f05604305800783c003c0e1e1cf3800, 0xe109601f05604305800783c003c0e161cf3800, 0xe103609905604305800783c003c0e1c0cf3800, 0xe109609905604305800783c003c0e160cf3800, 0xd409283905614305800783c002c0e1e1cf1800, 0xd00b2ca158c153040636000340d98668cc61a0, 0x1cc02c309e000780f00cc00781e0e0e1c73b80, 0xe00f610f0a6011870003c18741cc0c01c73b80, 0x1c1803060103c70c207b8603030f8778f031800, 0x2c5125294a311b0401b181c45000606cc441b0, 0xd00f20f94ac11e0401bc007c13038180c31980, 0xd0e123874a3118c4183061c350c606030319b0, 0x239951874a3110c4183061c350c6060c0319b0, 0xde01281f430d03c5800780f003c1e183031800, 0xa40f144f02e12584c022c2276004e0e9c03b80, 0xa4a1146702b124c4c022623360066268c061b0, 0x940f244f02e12584c022c2276004e0e9c03b80, 0x940f604f02e02584c022c2276004e0e9c03b80, 0xa40f604f02e02584c022c2276004e0e9c03b80, 0xa4a1606702b024c4c022623360066268c061b0, 0x2459940f02e12584c022c2276004e0e9c03980, 0xa461a41f270133046021820f3001e1e3cf7800, 0xa521a4c124313c040626023303066464cc61b0, 0xd019604f098070050c26002701db04e1d83980, 0x940f248f93012384c021c2076008e0ee073b80, 0xe00fd00f098070050c26002701db04e1d83b80, 0xe121d027098070050626003304d98464cc61b0, 0xd023d019098070050c26002701db04e1d83180, 0xe103d019098070050c26002701db04c1d83980, 0xd019e00f098070050c26002701db04e1d83980, 0x861f461fa0c10c0187987bf0000001e3cf7800, 0x83c141cfa061300073873b7821c0e300003b80, 0x44e14361ac0100c079879b3c20c861830001b0, 0x80794319ac0106004f84fb6c24c26c04c30000, 0xa40ba461930122c4c0216213600a626b0361a0, 0xd007203f0ac060c5302c001300c3e1e7cf0000, 0xd089203f0ac06035302c001c0303e1e6cf0000, 0xd007221f0f0060c51826010300c601e3cf7800, 0xd08961290ac06035302c001c0303e166cf0000, 0xd09161290ac06035302c001c0303e165cf0000, 0x8a0f450fa061060303b03880400f0f01c73b80, 0x8c0f450fa061060303b03980400f0f01c73b80, 0x8c614527a031060309b09980400d8d84c361b0, 0xd00f221f016053051826000f43d801e1cf3800, 0xd409221f016053051826000f42d801e1cf3800, 0x80b94619b8010c009e09e1330cd80668c001b0, 0xd00fa20f016053051826000f43d801e1cf3800, 0xd409a20f016053051826000f42d801e1cf3800, 0xd403aa09016053051826000b439801e1cf3800, 0xd409aa09016053051826000b42d801e1cf3800, 0xe00f124f01e051850c26002749d804e1c03b80, 0xe121126701b050c5062600334cd80464c061b0, 0x504f224f01e051850c26002749d804e1c03b80, 0xd00f224f01e051850c26002749d804e1c03b80, 0xe103125901e051850c26002749d804c1c03980, 0xe109125901e051850c26002749d80461c03980, 0xa20f604f01e051850c26002749d804e1c03b80, 0x1259e00f01e051850c26002749d804e1c03980, 0xd00f121f096053051826000f41d801e1cf3800, 0xe00f121f096053051826000f41d801e1cf3800, 0xe109121f096053051826000f41d80161cf3800, 0xe1091239096053051826000f41d80161cf1800, 0xe00f130f1a0051850c23000741cc0f01c73b80, 0x5419221f096053051826000f40d801e1cf3800, 0xd00f221f096053051826000f41d801e1cf3800, 0xd00f230f1a0051850c23000741cc0f01c73b80, 0xe00f920f1a0051850c23000741cc0f01c73b80, 0xd00fa20f1a0051850c23000741cc0f01c73b80, 0xd401d01f540053051826000f43d801e3cf7800, 0xd501d10f540051850c23008741cc0f01c73b80, 0x81f1818ff00010706391c0f831df0000073b80, 0x802f8187f00014c0279580b313d6618c0c4000, 0xe019e00714c05c07800298032b01826b0361b0, 0xe015e00b14c05c07800298032b01826b0360a0, 0xfe10e1f1c3c70f3f83f8000000001e3cf7800, 0x461f261f4fc10f0600187b0f000001e3cf7800, 0x857182f17000b3819c0038f8101000e1c73b80, 0x300fc00f26616600cc33001f07ccece6180000, 0x3981498f63e1838180003b3831d8e000073b80, 0x2f2a810f0c0cf047999a330301860c0c4000, 0x55012a810fc007305989e23c00c061830001b0, 0x2171e01719805c0780023807260700e6073a00, 0x62e129e1c3c0c0340198630c30d061830f7800, 0x2a8107e10fc00f305999e23c00c061830001b0, 0x60666067c0cef0078000780f3c1e01e3cc6000, 0x2e01061f0c3cc334198660cc3c1e0060cc6000, 0x2b8107870f0cf0c5060198330c06078f0001b0, 0x2ae119e133c03c3141981a03030181830f7800, 0x56012e010c3c4334198660cc3c1e0060cc6000, 0xd2012e01083c4334198660cc3c1e0060cc6000, 0xaa01601f803c0f0078199a3333198060cc6000, 0x51812b810f0c70c5060198330c06078f0001b0, 0x66601e062b0cc034618060cc0319861c2f7800, 0x940f320f0781898130230307260300e1c73b80, 0xe00f320f0780898130230307260300e1c73b80, 0x940f620f0780898130230307260300e1c73b80, 0xb00f620f0780898130230307260300e1c73b80, 0xb061622706308e0106206313380c0264c361b0, 0xb099948706c188c1982183432301886c0319b0, 0xb099b08706c188c1982183432301886c0319b0, 0xb089b061060d8e0181a01b1c380c03860c19b0, 0xc8e11599680d90307821828c4c198060cc61b0, 0x15990a6764319030782182cc4cd80060cc61b0, 0x5e0117999c0c0f05e60198cc0c060060cc61b0, 0x560717999c0c0f05e62180cc0c060060cc61b0, 0x58711e71b01c3c079c0600c001c0e70e073b80, 0x68311f31b01c1e05c003006019c0e0e6183b80, 0x6419c1e1680c9030782182cc4c198060cc61b0, 0x42e1586193c000f59e061b0c30d06183031800, 0x4b815187930c03c5f820623003c1e183031800, 0x560756199c0c0f05e62180cc0c060060cc61b0, 0x93c15c31981c1e07cc0038601800e0e6183b80, 0x32a1c01f6701930007a01acc4cc18668cc6000, 0x19e1061f433103378000780f3c1e0060cc6000, 0x21e1061f433103378000780f3c1e0060cc6000, 0x5981061f433103378000780f3c1e0060cc6000, 0x5981201f433103378000780f3c1e0060cc6000, 0x2d212aa1730133000781982310d061830c6000, 0x35412aa1730133000780982310d061830c6000, 0x98614619433103378000780f3c1e0060cc6000, 0x201fde01433103378000780f3c1e0060cc6000, 0x2067de01433103378000780f3c1e0060cc6000, 0x6199de01433003378000780f3c1e0060cc6000, 0x83300f0e801c6603c3fc3c18060c0c01c73b80, 0x2f010f0f4660787403b30018060c0c01c73b80, 0x83300f0ee01c6603c07c0418060c0c01c73b80, 0x13c90e4717807605b020980c23010264d061b0, 0x420f11f117806605b0203818260300e1c73b80, 0x420f13c117806605b0203818260300e1c73b80, 0xf9428716c063059822180c230188600319b0, 0x980f41f18f0100761c1e03c00e0700e1c73b80, 0x99074b198cc104364619823010c86e030c61b0, 0xa80f58718f0100741c1e03c00e0700e1c73b80, 0x47c18b31898100764c1b026001c0e0e6183b80, 0x53c19c31878100770c0039e078030301c73b80, 0x197117313661598530003a4001cc0801c73b80, 0x29e1176136c15b0506021a0c10c860630c61b0, 0x2bc117c137815e050c003a1801c0e0e6183b80, 0x26711c7138e16384038e01c03000e0e1c73b80, 0x2f811f813f017c040381c0380e00e0e1c73b80, 0x1f8123f13f017c040381c0380e00e0e1c73b80, 0x10f1267138e16384038c01c03000e0e1c73b80, 0x28f1267138e16384038e01803000e0e1c73b80, 0x187126712ce1338403860307301800e1c73b80, 0x895988b9cc004cc4662982030f1862080319b0, 0x90b98999cc004cc466281a3030c786080319b0, 0x91e189e1cc004f0478281a0c30c781830319b0, 0x918b88b9cc004cc4662982030f1866080319a0, 0x8a0f850fe00018730383c098460c0c01c73b80, 0x1a0f150fa060187703830098460c0c01c73b80, 0x850f150fa060187703830198460c0c01c73b80, 0x8a0f150fa060187703830098460c0c01c73b80, 0x88e11661600ce303180061803001e1e3cf7800, 0x63311cf16660e60303803980600c0c01c73b80, 0x8f011b0f419cd871cc13c07801cc0c00003b80, 0x8b311b0f419cd871cc13c26001cc0c00003b80, 0x9981198f4c1ccc761c1803003018070e073b80, 0xc981198f4c1c80761c1803003018070e073b80, 0x8f0120cf419cd871cc13c07801cc0c00003b80, 0x8b3120cf419cd871cc13c26001cc0c00003b80, 0x9981260f4c1ccc761c1803003018070e073b80, 0x97018b31419cd871cc03c26001cc0c00003b80, 0x41e140e783c07000b995e0bc10d180630001b0, 0x98c1460fc600c602339838983e0f00e0003b80, 0x98c188cfc600c602339838983e0f00e0003b80, 0x3381138f67009c730381c1f87e000000073b80, 0x11e30f290bc09b03d830604300c860430c41b0, 0x33818c0f67009c730381c1f87e000000073b80, 0x94c10f3116618783c02c000701cc0c01c73b80, 0x1f81007f071c1c70e381f83f0fc7070e000000, 0xc381007f181d838303b038380e07e7efc00000, 0x10f803070781fe078e00e00380e00e0e1c73b80, 0x53c11f31c78060770c0038601800e0e6183b80, 0x9cc19331801d6604cc00398761cc0c06183b80, 0x551f00101e00673c0303878140ce8e0003b80, 0x2abf80100cc00f1860783c00cc441e28c4000, 0x803f043f780021f00f83c187600f0f01c70000, 0x80670a677c0053301980780c3c1801e3cc6000, 0xff00ff01fc07f1f81f83f003c1e1e0000000, 0xc01f431f07c1e000c78c79f07c000003cf7800, 0x381f00ff01fc07f1f81f83f003c1e1e0000000, 0x141fc01f19c19803382381806001e1e3cf7800, 0x1f800018e0ce003f81fc1f83f31d8e70e000000, 0x4b31843fb1810071cc10fa07180cece6180000, 0xe6103e107c07301b9a5e043230180630001b0, 0xec106cf17807601b3a7c007260300e0003b80, 0xb6106e707c07301b9a5e043230180630001b0, 0xb39069f073070c1a7a5e0432c04006c031800, 0xf00706e716c07301b825e043230188630001b0, 0xec1d00f17807601b3a7c007260300e0003b80, 0x861e07e0f30030f987d98330000001e3cf7800, 0x30a3301f60558430c030008f5c01ee030f5000, 0x30e3301f60558430c030008f5c01ee030e5000, 0x3087302b60558430c030008f5c01ee030f5000, 0xc0a8c218180d80311e2e003c700604ea001983, 0x30a3304d60558430c030008f5c01ee03095000, 0x1780c2601b018c0107a1800f0c01e1f3ef7800, 0x44b843989c318001a1a58043280600680c19f8, 0xec03109f255098c4a630004e6c0068680f5800, 0x5087240f265018c4a430004f6c00686c0f5800, 0xec03109f265098c4a630004e6c00686c0f5800, 0x928704e7c24094c4a1b0007363060c600c61b0, 0x84c710e7c24094c4a1b0007363060c600c61b0, 0x928710e7c24094c4a1b0007363060c600c61b0, 0x2927069f460d4434061a1b0c2c06098c0f6000, 0x291f06e7460d4434181a1b3023018e030c6000, 0x928790c7c24094c4a1b0007363060c600c61b0, 0x184e04a18940d8300e1b060f060c60183039db0, 0x215120a94f0150c4018e60c303c60208075800, 0xa80f078f8581407580063bc00e030706073b80, 0x850f218f8581407580063bc00e030706073b80, 0x408f114f8a618200c3b0c18741cc0806183b80, 0xa80f218f8581407580063bc00e030706073b80, 0xa0fa10f8581407580063ac00e030706073b80, 0xa80fa10f8581407580063bc00e030706073b80, 0xa0fa80f8581407580063ac00e030706073b80, 0x10bc0a00eb1803077b004c018260300e1e7bb80, 0x4347903f8b8180c0c9b3019344c18187dc0000, 0x431f90e78a318300e1b061c350c606030c6000, 0x601f051fa2c064047830008f4c11e003cf7800, 0x51f511fa2c064047830008f4c11e003cf7800, 0x1446033808cc18c0107a1820f3001e1f3ef7800, 0x901f511f82c064047830008f4c11e003cf7800, 0xa41f511fa2c064047830008f4c11e003cf7800, 0xe0290a9f030c3036018a62b01316018c0f5800, 0xe0270a9f033030c6060a1ab010d6006c0f6000, 0xe0190ae703c03306180a1a8c10d180630c61b0, 0xb051306784518230e03800532b05026b0041b0, 0xb051b04784518230e03800532b05026b1041b0, 0x11226c1181c0dc030a61500b013140804cb6033, 0xe0290a9f17003036018a6230130601ec0f5800, 0xe0190ae717003306180a1a0c10c186630c61b0, 0x94610ae7c3003306180a1a8c10d186630c61b0, 0x94390a9fc30030c6060a1ab010d601ec0f1800, 0x94790ae7c3003306180a1a8c10d186630001b0, 0x33810f811f019c0103a1c0070e07070e073b80, 0x440f0f811f019c0103a1c0070e07070e073b80, 0x900f0f811f019c0103a1c0070e07070e073b80, 0xc00f0f811f019c0103a1c0070e07070e073b80, 0x16716e71cc1930121a46043231188030c61b0, 0xf81178f1f019c0103a1c0070e07070e073b80, 0x3380c380201d638003b1c1c7f1e7070e073b80, 0x2b81178f1f019c0103a1c0070e07070e073b80, 0x2a71147f18e1838103ae00077000e7efc00000, 0x29f1147f18e1838103ae00077007e0e1c00000, 0x2bf1178f1f019c0103a1c0070e000000073b80, 0x98618661c3003306180a1a8c10d186630c61b0, 0xc00f2b811f019c0103a1c0070e07070e073b80, 0x94618a67c3003306180a1a8c10d186630c61b0, 0x94398a1fc30030c6060a1ab010d601ec0f1800, 0xc7129f118e1838103ae00077007e0e1c00000, 0xc00f2a7118e1838103ae00077000e7efc00000, 0xc08f2a7118e1838103ae00077000e7ee000000, 0x700781f9e00c13010626003c3c198060c319b0, 0x9890561218d6030f03c0018030381060c19b0, 0x6190df923316c001e31810300de0060c319b0, 0x5610fd921b160c0f03c001300c26064c361b0, 0x99907f92c313c001e07833000c06060c319b0, 0x5590ff1386178003c0f000700c0e061c33980, 0x4c308f0001e01e03fc7fc40701c0e0e1c73b80, 0xb00743f102b180710c2c00787800e061c33980, 0xb08343f102b180710c2c00787800e061833980, 0x81518129650188c1182019b060c1880cc441b0, 0x8055802b630184310621818c6c08606f0110a0, 0x20270299a4c100f290207ac043d0066ccc6000, 0x701982e7a8301c0121a181434c0186630c61b0, 0xa18b0ab9a4c10cc298266203730066080319a0, 0x2a71053f4c6149840394c2071810ec07c70000, 0xd047053f4c3148c40994621318126c07dc0000, 0x2ac1104f4d814e04039602070610e306183b80, 0x1471d40f4621160503a6010770020606073b80, 0xe805090f054412c14c28c26001d04c01833180, 0xf005090f054412c14c28c26001d04c01833180, 0xe805110f054412c14c28c26001d04c01833180, 0xf0110939011c033141a81a6007138c060c0180, 0x281f109f15418300e03800a013c1e1e80f7800, 0xc9113039011c033141a81a6007138c060c0180, 0xb01f489f15418300e03800a013c1e1e80f7800, 0x11860801ec300c305980603c003e1f1e3cf7800, 0x141f0a1f8cc100f660098230301801e3cf7800, 0xa01f0a1f8cc100f660198230301801e3cf7800, 0x981f261f8cc100f660198330301801e3cf7800, 0x16660801ef30000f807d98330301801e3cf7800, 0x1a10610a83c0190c11801183c30d8678a0019b3, 0x807f19f18f0003f67c183b070e0700e1c00000, 0x8c0f18cf878021f6339cc1981800e0e6180000, 0x987119f18f0003f67c183b070e0700e1c00000, 0x16780007e33e003f81fd83b070e0700e1c00000, 0x8c0f843f878021f6339cc1981800e0e6180000, 0x9871807f8f0003f67c183b070e0700e1c00000, 0x12670d998f0103c0e1b661330cc1860c0001b0, 0x52070d998f0103c0e1b661330cc1860c0001b0, 0xa89913878cc10cc099b1e18330c1860c0001b0, 0xa07943878f0103c0e1b661330cc1860c0001b0, 0x60711f8183e0c077e001c0380fc7e0e1c00000, 0xb06143878f0103c0e1b661330cc1860c0001b0, 0x1f81207f83e0c077e001c0380fc7e0e1c00000, 0x48f1243f89e01876f010fa0760030301c70000, 0x980f41f183e0c077e001c0380fc7e0e1c00000, 0x8b3140cf819c3986f010fa071800e0e6180000, 0xa00f41f183e0c077e001c0380fc7e0e1c00000, 0x180b80606300c5335618982c00c1803880c01f8, 0x86078187c0500c31818a7ab31316018c0c4000, 0x85478297c0500c31818a7ab31316018c0c4000, 0xc199a18730c053351e081a0c30d9860c0001b0, 0xc0f030f061c60714fab389858030c06180000, 0xacf053f061c60714fab389858030c06180000, 0x93f06cf161c7071b3a4f86026030c06180000, 0xb0f06cf161c7071b3a4f86026030c06180000, 0xe0f06cf161c7071b3a4f86026030c06180000, 0xe0f0b0f161c7071b3a4f86026030c06180000, 0xc3811c0f381d6380e38fc1c070000000073b80, 0x2c71438f381d6380e38fc1c070000000073b80, 0x83f1438f381d6380e38fc1c070000000073b80, 0xc381438f381d6380e38fc1c070000000073b80, 0x76017015e02840521826030014d5826b0360a0, 0x74117205e02840521826030014d5826b0360a0, 0x984b9847c060c2561186030014d5826b1021a0, 0x2456212e423d2336000d824c6001e80cc44003, 0xc21124c12a104340ca0b83c004c065030341b0, 0x24c1e0872a104340ca0b83c004c065030341b0, 0x998218603fc8f001e0078333ffff000000000, 0x15900a750c12050853051054c18026b0360a0, 0x25900a750c12050853051054c18026b0360a0, 0x3181022750c12050853051054c18026b0360a0, 0x4e062c861d0c85448630183c2006078a0319b3, 0x2272d8150c12050853051054c18026b0360a0, 0x12232d8150c12050853051054c18026b0360a0, 0xc085318150c12050853051054c18026b0360a0, 0x52612d8150c12050853051054c18026b0360a0, 0xa7d18150c12050853051054c18026b0360a0, 0x227d18150c12050853051054c18026b0360a0, 0xd1812d8150c12050853051054c18026b0360a0, 0xd2012d8150c12050853051054c18026b0360a0, 0x3181d18150c12050853051054c18026b0360a0, 0xa186902e10a182b20a26030013d6618c044003]

set_option maxRecDepth 9999 in
private def T19 : List ℕ := [0x41e03f00000ff01fe07f03f83f87f1fcfefe0000000, 0x1fc0201ff01ff03fc0ff07f87f8ff3fdfe000000000, 0x181c2f801781f003c3801f81f83f003c1e1e3cf7800, 0xfe1f81638fc71ce3871c00380701c7070e000000, 0x10f02807f7f81f00003f01f81f83f0fc7e7efc00000, 0x138025b01ab0181c020f50783800f7c01e1e3cf7800, 0x133025e01ae0180e00c746381c00731d8e70e073b80, 0x12e025b01ab0181c020f50783820f1c01e1e3cf7800, 0x1238251c1a1c19c0001f40fb8001f07c3e3e7df0000, 0x12e024f01b30181c000f307a078701c01e1e3cf7800, 0x1b0027181b0610f00330207807bf003c1e1e3cf7800, 0x1a0627301b0c11e0066000f80381f07c3e3e7df0000, 0x181824cc183c1780198000f80f81f07c3e3e7df0000, 0x1c0c2466181e13c00cc07e000780f03c1e1e3cf7800, 0xc01eec01c381201c0384e031c1c771c7070e073b80, 0x170023701a0e18e00c0f0078383f003c1e1e3cf7800, 0x266243c18f0141e16184c3b3000701c00001c73b80, 0x2f024d81b18118e183808380390701c7070e073b80, 0x9e026231c4c1346080073004380701c0ef01c73b80, 0x8b827301ec010760018013b2c02701c4e0e1d83b80, 0xc86270c1e30111e0400003acc2077800e0e1c73b80, 0xcb027301ec0106e0038003b1c04701c8e0ee073b80, 0x8f025981e181141c00751c083a3801c7070e073b80, 0xd6025e01e601103c00f4380078703c0e01e3cf7800, 0x12e025b01e30111c027040783800f03c1e1e3cf7800, 0x3e02c701b70111c180f23803800f03c1e1e3cf7800, 0xa382a1c1903f9c0001f40fb8001f07c3e3e7df0000, 0x998283c1c03f780198000f80f81f07c3e3e7df0000, 0x7c02a1c1903f9c0081f00f87001f07c3e3e7df0000, 0xf80283c1c03f78001e000f80f81f07c3e3e7df0000, 0x112c28cc19b01c000e130f603600c63026064c361b0, 0x114c28b819e01c0003536560298032b01826b0361b0, 0x119828b819e01c00034765c023807260700e6073b80, 0xdc0251c1303fe00001f07038001f07c3e3e7df0000, 0x122c294c1b30180305e023620621363026064c361b0, 0x125429861b6018031cc0019801b0333118668cc61b0, 0x128c29701bc01803196004980196c13026d84c361b0, 0x132829701bc0180619600438039581e00eb01c73b80, 0x14d029701bc0180c190c04182193c0f00678f0319b0, 0x1120e8c192f01c0c0b80027a2783010c9e98c0f7800, 0x112c28cc12f01c030b80039a3980c04ce68630c61b0, 0x99822f01603fd80098043000f81f07c3e3e7df0000, 0x1300e94191d81c30063048781810c40de01e3cf7800, 0x1330297011c61c0c060c4e180610310c7878f0319b0, 0x98c26261381ff00000f1601f81c003c1e1e3cf7800, 0x97026261381ff00000f1601f823003c1e1e3cf7800, 0x9e0260e1381ff00000f1c01f807003c1e1e3cf7800, 0x13062a431330f801d98023013018761cf0f01c73b80, 0x12982a431330f801d98023020c18761cf0f01c73b80, 0x120e2a00f3f818701e0001c00383f0fc7e7efc00000, 0x1031e58719f8180e10077e00038070fc7e70e000000, 0x14a828f01a4c1801d98020c33c00701cf0b01c73b80, 0x14a8294c18f01801de000ac0cc0780600e0e1c73b80, 0x1328295818f01801de000fc08c0580e00e0e1c73b80, 0x14d0295818f0180e1e0004388384701c7070e073b80, 0x14542a981e601003c8cc406219b0c0cc46668cc6000, 0x15142ae01f801003c13301196608c0cd98668cc6000, 0x787000c0e0c0e60e1838303b038380e07f7ffe00000, 0x10ce2818f807ff0000c706399c33831d8e70e000000, 0x2cc24781701fec0043027826000f03c1e1e3cf7800, 0x2f024d81701fe30013039821800f03c1e1e3cf7800, 0xea0272813981ec0043801c00380711d0e70e073b80, 0xe48265812f01e60040700392c07801cb0701c73b80, 0xe60265812f01e60043801c1238470e08e0ee073b80, 0xe30267012f01e60043801c1038470e08e0ee073b80, 0xe60267012f01e60047003810780f1c01e1e3cf7800, 0x938231c1603fc380b0038000f81f07c3e3e7df0000, 0x180e2807f3c0f6701e0701c01c1f87e00e0e1c00000, 0x970239814781b30103000799823003c1e1e3cf7800, 0xe60257014f01e60007033823800f03c1e1e3cf7800, 0x26603630080e0183ce70338007980e021e1e3cf7800, 0x23c031e00801ec3c0f00f804780f003c1e1e3cf7800, 0xa7024d813981b30103000791813003c1e1e3cf7800, 0x178238c146c13d80c0718384c018260300e1c73b80, 0x26302f180c070101c307203983b383038170e073b80, 0x338216c14cc179818070cc00c1182600e0e1c73b80, 0x4b8216c14cc1798180708c04c1980600e0e1c73b80, 0x581c1001e3f007e01f8003843847083c1e1e3cf7800, 0x231c318e0801ece00c70e385c038003c1e1e3cf7800, 0x7e023f00cce0660398083803800f03c1e1e3cf7800, 0xbc213614c615ec118c421b0604300c860630c61b0, 0x23c21c61706176c058c121801843630860630c61b0, 0x57021d817181733043c1018818030f07860c0319b0, 0x100fe5c71238f3f011c771c00380701c7070e000000, 0x19c260e1581fb1c03806079c018003c1e1e3cf7800, 0xe1c254e14ce1e1c01803c02c000f03c1e1e3cf7800, 0x207c330e0cc0061c3870bc03c000f03c1e1e3cf7800, 0x3003f181e660033c0c0fe07d803003c1e01e3cf7800, 0xe03c701f701fe03e7003803800f03c1e01e3cf7800, 0xbc0271815781af000383838038f80e0700e1c73b80, 0x30e031f0060e0303cf80fc043807003c1e1e3cf7800, 0x13e031f00e0e0003cf80fc043807003c1e1e3cf7800, 0xfc007e017e01fc0200f0078078f03c1e01e3cf7800, 0x23e031f0080e0c03cf80fc043807003c1e1e3cf7800, 0xa1c22ce14ce199c1180007b079806001e1e3cf7800, 0x9f0237815781af01038203a038380e0700e1c73b80, 0x24f0347808070701dc0701c1e07c08e0700e1c73b80, 0x3f027f80838e38e003f81fc0380701c7070e000000, 0x1cc2161927810ff1f0301e0780cc00000060c319b0, 0xbc213612c611ef18730c630604300c860630001b0, 0x13c20e61386135cd2bc0a194600c10d180630001b0, 0x27820ec138c1359d2f808390c09801c300e0003b80, 0x18056c107c2611801800139ac607363086e030c41a0, 0x18116c0e1c3811801800169a960d34b0265820361a0, 0x18252c0e1c3811801800169a960d34b0265030341b0, 0x94c249c145c195818001b6249a0c04d06184c361b0, 0x94624931453194618001bc243a6001d0ec01c73b80, 0x9a224cc14b819b01800163a9c0074400e606073b80, 0x2431f3180c60023e140719c3838f830381000073b80, 0x83c24c614b6198c1800139ac6043630860630c61b0, 0x18a22c4c1c381101d800163a9c2c04400e606073b80, 0x931249614cc197818000f1b0e00360c381060c19b0, 0x949249614cc197818000f1b0e00360c301870819b0, 0x951249614cc197818000f1b0e00360c301860c19b0, 0x18152c381c461100d800079b860f030c661820c41b0, 0x18312c161c4c1100d8000f1b0e1e060c381060c19b0, 0x18492c161c4c1100d8000f1b0e1e060c301870819b0, 0x18452c119c461100d80023e1c1b80130d0e00c319b0, 0x18492c161c4c1100d80023e1c1b80070b0980c319b0, 0x18542c161c4c110318002399c638004c468630c61b0, 0x2498330c0c30019e180720c1cc18701cc1c11c73b80, 0x945249194c619e0180023e1c1803130d0e00c319b0, 0x954249614cc19e018002399c600c04c468630c61b0, 0x260332c18c180243d630081b1810330de01932f7800, 0x844e41874c07960d800139ac6070630c06030c61b0, 0x8856450746618e31800139ac627300086e030c41a0, 0x891644e147818cb1800169a962d3000265820361a0, 0x8a5244e147818cb1800169a962d3000265030341b0, 0x103329419a81980c0d8c4d8021a436c08606c0319b0, 0x112c294c1a8c18030de04c6009a0363026064c361b0, 0x133029701ab0180c0d8c41e001a030f08606f0319b0, 0x122c28f01a8c18030de04c61018131b026064c361b0, 0x18056c0e1c1191c01c0009e1618c30f1866030311a0, 0x180c6c059c1311c01c000bc1438871e10ec01c23180, 0x18126c059c1311c01c000bc1438871e10ec01833900, 0x19442c981c701200d00c2c1ac622003cc0603cf7800, 0xa492516154c1a7810032f0201a1c60c301870819b0, 0xa512516154c1a7810032f0201a1c60c301860c19b0, 0x18942c381c861200d00c4783800cc2b078060c319b0, 0x18982c2a1c861200d00c4783800cc27158060c319b0, 0x18a42c2a1c861200d00c4783800cc1b158060c319b0, 0x281e460f0a8f8c1dc0006389c2383010070e073b80, 0xa98252a15861bc0100c4780018cc27158060c319b0, 0xaa8252a15861bc0100c4780018cc17158060c319b0, 0x240cf40789e0040cd30366001e43cb319866cc001b0, 0x2c00f580681e04c0c3306061982f003198070ec61b0, 0x8a0e42875807ac0d03026187830c1c1601830c61b0, 0x119828b81a581801cec060389c0184600e706073b80, 0x123828ac1a4c1801ce6060388c0986600e0e6183b80, 0x129828b81a581801cec060388c0384600e706073b80, 0x400ffc3800c0e181e607be3be38380e07070e000000, 0x18512c261c1c138018032b004e09c58d100660c19b0, 0x18942c261161f300d80c18187830c281801e3cf7800, 0x18832c20717e130c18c0198007bc000c181e3cf7800, 0x1403e51e18c79a30120c6180819c370c78183031800, 0x19502c941c70120610076c013021801c70b01c73b80, 0x14e0248e1c01f11c1380438207b8003c1e1e3cf7800, 0x144e24c0fc781101d038403be00380e00e7efc00000, 0xfc01ce0021c0207c01f00f87001f87e3f3e7df0000, 0x608623b00e300298041f00f80fa6001c3f3f7df0000, 0x60f00f800f80000fc03f01fc1fc3f8fc7e7efc00000, 0x2660330e0001e663f98fb0030018f63ce0e03cf7800, 0x1808ec119c03f1c01c0017008f81f07dc0267dc0000, 0x180b2c131c03f1c01c0017008f81f07dc00e7d30000, 0x700e5981199ff0c000f06618030033d9e60c0f7800, 0x3e027301370f966020723c03c0071e0c0c01c73b80, 0x18116c047c1191c01c0017008f81f07dc02669c0000, 0x1c3226074661fc0000f01e01f833301807efc00000, 0x15c221e15861ccc00c360198620c30d061830c61b0, 0x18126c059c1311c01c0017008f81f07dc00e5930000, 0x18152c059c1311c01c0017008f81f07dc00e2d30000, 0x23c21c61706196c02432c6086043630860630c61b0, 0x4b821cc170c1978020728c0cc0074600e0e6183b80, 0x1900ec419c21f20c10c031836010c40de01e3cf7800, 0x19302c701c387203103030631810310c7878f0319b0, 0x945249194c619e010035c023e003130d0e00c319b0, 0x1a05249194c611e010035c0234003130f8e00c319b0, 0xb0c23e011fe1f0003c007800780f03c1e1e3cf7800, 0x1158241b13831c060f001e001380709c0e4e1d83b80, 0x1158259813831e0003181e001380709c0e4e1d83b80, 0x1198258313b01e0001e003c1038076600e0e1c73b80, 0x1158259813e01e00031806c01380709c0e4e1d83b80, 0xb0c23e0187e1f0003c007800780f03c1e1e3cf7800, 0x9e023b019ce1c60087013800780f03c1e1e3cf7800, 0x1050eb007c80700f08f027818630c3cd601830001b0, 0x11542b061c861003c8cc266181a033f158060c31800, 0x12542a981c861003c8cc41e101b033f158060c31800, 0x9152a3811d8130c18803060860030cc66668cc41b0, 0x15c241e19861430dc0318618620c30d061830f7800, 0x45c23861e061130cb0c106061b0c30d061830f7800, 0x180aac02bc0872e01e000478079701c01ee03055000, 0x400fe33800f8e1f1e7c7b03b038380e07070e000000, 0x9e0237011fe1ce0087023800780f03c1e1e3cf7800, 0x1506284f11c3f061ce1f5038f01e060030301c70000, 0x1181e807f0f8f67007c7303b038380e07070e000000, 0x24e03870040e071c0c0f0079c078083c1e1e3cf7800, 0x108e24b813381c70083821c103a077000e0e1c73b80, 0x9e02370198e1ce0087023800780f03c1e1e3cf7800, 0x2cc234671a792cc1c300c60402432308686f0001b0, 0x19502c187479940f10306019e628c0cc6660c0001b0, 0x1840ec119a09f38014304c002784f6c09886c0f7800, 0x184c2c1c1a0e7380140c4c0039873630862630c61b0, 0x18056a207a119380158041802784f6c09886c0f5000, 0x18152a219a107380158041802784f6c0869880f5800, 0x143e051f8c1fa60060f738007880400e0e03cf7800, 0x38624f010ff1f8000780fc0f000701c0e0e1c73b80, 0x2f024d810f8fe300107383a038380e07070e073b80, 0x59821c314f01f8000780cc0f000701c0e0e1c73b80, 0x4b8213c14cc1e18019828c30c00701c0e0e1c73b80, 0x15092546125c12e0158040182625800cf8380c319b0, 0x150c2546125c12e01580406021a43030e62630c61b0, 0x18096546125c12e01580406021a73030e62630861a0, 0x18192546125c12e01580406021a73030e62620861b0, 0x570217814d81e300107103a038380e07070e073b80, 0x152829701c4c1007c5981ac23c00701c0e0e1c70000, 0x307036380100ec0e0807303b1c1c0f027070e073b80, 0x24e20c716071b0e03c06039601c001c0e0e1c73b80, 0x1f026381278fb70020761c1038070e07070e073b80, 0x4071e1c707c0ff81e1f80fc0e01c070000000073b80, 0x1047281998c19a00c58c53e2c007060cc0600c319b0, 0x61f00007e300e781de0701c01c0380e07f7ffe00000, 0x40c1fe180007e0c1c03f81fde3bc70e07070e000000, 0x1044e81878c0760015831382c6070630c06030c61b0, 0x244e11871c07360d583538006070630c06030c61b0, 0x10a3282999819400db0c260061b3010d0660c0f7800, 0x1ce0058e0381e303c00f0381c038003e1f1f3cf7800, 0x41982730028f0299c267103a0c007660cfcf0003b80, 0x100f28319813f380056c14f84f89358026c04c30000, 0x1011e80678307380056314f84f89c58038c060c0000, 0x4131f660011f0531c4c741c183b3830381000073b80, 0x40cc36180147854cc5335060e1acc00c1861c2001b0, 0x587002c705c0e381d0380e38fc1c070001010273b80, 0x1005e81878607b0002b32a78a7ab01316018c0c4000, 0x3f801c3e1c3e387ee1ff0fc000000003e3e7df0000, 0x30e0307e0001ef1c038f9c7dc7b8f00000003cf7800, 0x30e26071287fa3e04075e0003bc00fc7e0e1c00000, 0x10e3f07e0601ef1c03809c05c7b8f00000003cf7800, 0x61e180f600fac1c4985b004c36026030c07df0000, 0xc0e341f0380ebf000071e001c4388fc7e0e1c00000, 0x40fc0381ef8e00e3c38f1c05c078080000003cf7800, 0x10f0288879261c000373646121b30030186630c61b0, 0x102b28c319b01c0005f850383c0077800e061c33980, 0x103c286619861c0005735460a1a8c10d180630c61b0, 0x105c287819981c0005d3516089a2c04c185830361b0, 0x114c28c199981c0004fc58181e0033c198060c319b0, 0x1158287819981c0005c751c083a1801c30706073b80, 0xa7024d812d81ab01038083a0383841c700e1c73b80, 0xa1c248e128e1a1c1380007a07b8003c1e1e3cf7800, 0x1031e4671287fc0e04075e021fbc001c0e70e000000, 0xd30267015b01d60000f418007a3003ce0603cf7800, 0x20fc38700601ef1c03809c05c7b8f00000003cf7800, 0x24e20c715871c0e03c06039601c001c0e0e1c73b80, 0xc7020f815b81c70020761c1038070e07070e073b80, 0x901e6071447ff0001c010391fa387007e7efc00000, 0x9862670147f1f00000703c1fc1e001c0e0e1c73b80, 0x97026581478ff0000380839e3a070e07070e073b80, 0x1101ea071447f8701c0010391fa387007e7efc00000, 0x11862a70147f1801dc0003c1fc1e001c0e0e1c73b80, 0x11702a581478f80e1c000839e3a070e07070e073b80, 0xae02493162c1f00000714c03c36001c0e0e1c73b80, 0x10f0248876119f000130121967a8c0c01e60c0f7800, 0xa2a24c316701f00000703c1a81e001c0e0e1c73b80, 0x1021e4ac164c1f0000980839b3a0726130c06183b80, 0x102b24c316701f00000703c1fc1e001c0e061c33980, 0x10ac24cc16419f0000130f01f618c00c26064c361b0, 0x10cc24c196581f00010301e17e0f000d98060c319b0, 0x10ac24cc16701f0000130361f618c00c26064c361b0, 0x7fe03ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0x4f002003e783ff07e3e01f01f03e007c3e3e7df0000, 0x803e9e013e1f403df000780780f03c1e01e3cf7800, 0xc1c2c7015fe131c000f7c000780f03c1e1e3cf7800, 0x9e02bc013fe107c187000780780f03c1e1e3cf7800, 0x7c02ce015e1f203d0f00078780f03c1e01e3cf7800, 0x301e440f9381481d9c021c01c3c00e07070e073b80, 0x61c248e1801f51c100f1c0207b801fcfefe0000000, 0x9e26831d0c116602074f0103a076000e0e1c73b80, 0x1a626231c4c1346008773004380701d0ec01c73b80, 0x30e27181b60103e0338203803bc001c0e0e1c73b80, 0x2a627c01b0c11c6017804380388701d0ec01c73b80, 0x266243c18f0141e1618403b3000701c0e0e1c73b80, 0x3e026831d0c116602074f00038071e00e0e1c73b80, 0x2b824f01bc01076185801380382701c4e0e1d83b80, 0x2f024d81b18118e183808380390701c700e1c73b80, 0xc1c257014fe1e00000f3c023800f03c1e1e3cf7800, 0x730247819e0103e0c3819c00380701c0e0e1c73b80, 0x1f023381c381281d438103a1c0070e07070e073b80, 0xae023b01cb01203d07000783827003ce0e03cf7800, 0x11e02623154c1e00008733028c00701c0ef01c73b80, 0xc1c257018fe1e00000f3c023800f03c1e1e3cf7800, 0xd0c25e018fe1e00000f1e007800f03c1e1e3cf7800, 0xce025b018fe1e00000f23813800f03c1e1e3cf7800, 0x7e0000f0000fe01fc07f83fc3fc7f1fcfefe0000000, 0x501c378008700003c07f83fc3f87f1fcfefe0000000, 0x1201ea071887f8c018c0203a1c3c00fc7e7efc00000, 0x1300ea861887f8c018c000781e3c00fc7e7efc00000, 0x12862a8318c3f8601860103a039e07803e3e7df0000, 0x117029087a11980c1b00221a4623033c1e60c0f7800, 0x103329419a81980c1980121a219b06c09e06c0f7800, 0x10ac294c1a8c18031980109a0998c430e68630c61b0, 0x11a8294c1a8c18061980103a03918460ce8e6183b80, 0x105529819a981800db0001e0783033f150060c319b0, 0x114329807a8618301b0000781e2c00fc667efc00000, 0x1005e81878607300054f5598a62b01316018c0c4000, 0xe302718031f0931c338203983b3830381000073b80, 0xc98270c030ce99e018720c1cc18701cc1c10003b80, 0x1047281998c19200c58f53e2c007060cc0600c31800, 0x61e0c0f300f2a7d56714c2b009858030c06180000, 0x18702538ea3f0201d038303b1c1c0f0200000073b80, 0x11c3d0fe0701ee3c0700b80780400000001e3cf7800, 0x8cc26c602c78a4cc0cc0e1b6610300c1861c2001b0, 0x247211991c19363058f53e00187060cc0600c31800, 0xc662633023f0a61c660303b3c180e0200001c73b80, 0x1c02ae00be06103003006000a9aac14d5826b0360a0, 0xc22a610b6047c2303006000b62931b126c04d060a0, 0xc22a610b6161c24c3006000a9aac14d5880b0360a0, 0x14846a419a4c132012d86000ac2274004e4e1d83180, 0x4a2a250b25614a4d2536000a9aac4015880b0360a0, 0xaf003b80e38020e04071038038380e00f0f1e73b80, 0x703022a601c60e0c048c1218a18432311806f039db0, 0x1c016e061e027150038070009609314c2658b0361a0, 0x1c02ae00be061150038070009609314c2658b0360a0, 0x4ce03870e0702b00507003883ac001d800e1c7bfc0, 0x700c213181c18e03056014980989358026c04c361f8, 0x1c046e019e00f09803807000ac0a701c4eb01d83180, 0x1c02ae00be06115004c058021601334d2658b0360a0, 0x109c2836141e7a031300079879b3c20c861830001b0, 0x1482aa40ba461930122c4c0216213600a626b0360a0, 0x100ae802f8187f00014c0279580b313d6618c044000, 0xa1e300fc00f26616600cc330198460c0c01c73b80, 0xaa022a8107e10fc007305989e23c00c061830001b0, 0x9702518717e1930c03c5f820623003c1e183031800, 0x503e141fc01f19c19801382381806001e1e3cf7800, 0x1801e33810f811f019c0103a1c0070e07070e073b80, 0x1801e2b81178f1f019c0103a1c0070e07070e073b80, 0x143e23070c070201d7c0003be003f0fe7f0e1c00000, 0x18e229f1147f18e1838103ae00077007e0e1c00000, 0x1811e2a71147f18e1838103ae00077000e7ee000000, 0x1f022bf1178f1f019c0103a1c0070e000000073b80, 0x33e36780007e33e003f81fd83b070e0700e1c00000, 0x1181e843f18cf878021f6339cc1981800e0e6180000, 0x187022c71438f381d6380e38fc1c070000000073b80, 0x1842224c1e0872a104340ca0b83c004c065030341b0, 0x182223181022750c12050853051054c18026b0360a0, 0x1a30252612d8150c12050853051054c18026b0360a0, 0x2b200a7d18150c12050853051054c18026b0360a0, 0x44ed1812d8150c12050853051054c18026b0360a0, 0x2446d1812d8150c12050853051054c18026b0360a0, 0x1132a186902e10a182b20a26030013d6618c044003, 0x1a402d1812d8150c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def d18_0 : Ds := [
(0x4c71c40f10e11c041c3039c07000e0e1c73b80,0x9460f7358b518a4188283a4009d051c1b1c2da41601ab4e01ebce01480c80300500900b00f011021823801c018025111ae4a8eb7024f5a864118206290e399e50912c33cb1040f24086d705eb92a203820f231a64152a081ae5bca220d872c4cf801244212579a2083247011309),
(0x50e1c01f11c1380438207b8003c1e1e3cf7800,0x3d82cc008c163d0014c5000300500701e80b00d01c811013021823801c4189eb410111b5c1428af3481061d2220c11736415bded906201248a19cc97296c90205001405),
(0xa03f423f1c01c0017008f81f07dc03e7df0000,0x1ab1ac1c622e1e620f001802803804806807810c11c00e00dc20142f49c66220ec72e2091a0a20caf7342904841034c470d222bc622b9a979032020eb931d051811001006),
(0xb181438f1c01c0011c0838c731c7070e073b80,0x397103384ac83c03d7907b873c884f8300600a01201601e0430470038832154f5c011648c62a9917ae50710436c50e900274a1ae03d2191c62189cd0c9f13a50522e4a7c5900186273521448f1018ac72e209120a001408),
(0xc03f423f1c01c0017008f81f07dc03e7df0000,0x12a00e52b1c622d1e620f001802803804806807810c11c00e00dc20142f49c6621d0b7aa0091a2c214627a42d049c1034c470d222bce65c94f8820c4112f900450b5c3001106),
(0xc131423f1c01c0017008f81f07dc00e7df0000,0xd78e50f31068958e31078f6004207207a00c01402403408608e0071066639608a027128cc7400f504e4430eb7aa0091a2803d281b5c1208a75bd4888246831a113d230489129d4f5a220932061bd226b88504827329eb802488b085180497b5d209a009222f59d4c00130b),
(0xb0c147811c01c001038cc0f80e00e0e1c73b80,0x3dc0128de40c44838235638c01a99c40839e3c23d001c81e80e803005009021823801c01ba4053e2140ca23992f2a1d22340112dcc8820a90dca7c41212027190ad71a2092608339a04bca83c8842bd268824e8206253d7004831610a87a60091a2d001809),
(0xc0e147811c01c001160e98d304c585830361b0,0x2d231e35e11c40a3863564422563c611e4023d03d800e81c81e803007021823801c01a02a281e919d8e020cd19d8e7a8a07a8a3320876380e694e80a5ea101cd508c87a4a72314f5c012344638016f8984c0912d7441241447089a87a6008864520d4f5c011349820bd2589e48834645b99204151305100092f8964d00170d),
(0xc1c146c11c01c0014c0b386701d300e6183b80,0xb49150858c68c78958e20f6807206b008042570f60578d58f2007a03a00c01402403408608e0070065231cb9022a821045400f5b8a6610ab7aa009222c104667b5d0048ed184c2902078a485045125bd4e60c41736468a607001b07),
(0x42e1a01f83c180c198261b3c30d06183031800,0x82c03983041403d0254bc3b470430c1388a08a801921400901100600e016043047003883088127356f40cee80147915095990b734f104830101076b86b308a114412684687ac86291c38024a6254c33cb14c0921b8f24a010098453250a3b1d22c004799a98814c90de458c4c0c5b203090028699162600180c),
(0x4781c18f1c01c0011c0e38c701c7070e073b80,0x3c801ebda19e25601c81ab5e41a3883564427c180300500900b00f021823801c41814f63966395043316f544122c0836ba2793d224040e68ce80a5ea1116e8022a09446188297c8ed445c5331cb9020a890627a5a1448f1014ca7ae2083244001609),
(0x3e00e600238041f00f80f8e007e3f3e7df0000,0x128c1ee6b16941cca1882520013e300475ca307b9ac5250731483104009e1801f80aada45c3dc3e2020c183da022c4c29640c29e00300500700900d00f013815801a418ca413e019456022e2028c3283c42190a08add07842013e112988718025310517c16341d514824c734c47c07158a41280e8741b20258a3086f810a158251021709),
(0xc131c03f1c01c0017008f81f07dc00e7df0000,0x128c1ee6b16a4a0e6290411801460c0539460f7358b525073106510400a206023806a5c00aa5438c3567c1c1a3cc2564423d84123da01081c81e80300500900d021823801c41814f5b98711868329eb045013898311220905cd2a40c72dea410e1310a30092f6ba413a0d00496e53d854bc60209c1434832bdcd0a412101e940dae090456844f48c12244a7445f00496c518497c4a1901a419d11740125a98602190d),
(0x6780607fc0fec0060001f83f0fc7e7efc00000,0x128bdcd62d473160418829400142060876c98b8c1ee525073148310400a00303fc2200cc5638e01ca9a01301100f01701b00b0090070050033c180181f821b820309a439503189d26c4c128081188c0745a4395485b99203d30391d169462904c0021405),
(0x7301331fe1c000f30030018f63ce0e03cf7800,0x4a307b928399ac291631054005280c48e5183dcc5a928398ad20c41002900604e023108d3004a07276000c01401c02c03404405406a06408608e00710646bd8818a41480c7548ae8b16080c4f61029922202ba2d8024a32ce47b2209050248cc7744b25316d80c889052c009ed021307),
(0xc047c1191c01c0017008f81f07dc0267dc0000,0x9460f7358b525073148310400a606045c0e44e25c00aa9c25429240a25640238e446008bce3da1de3d801c81e803007021823801c0184af58923734800202a7b983310e06396f518271a002415e16988e191e9088a3901ae1052f2986d041c1135c530e4f8012d09051040b219d4b732408a206088662bd24035cc3a9eb9022682124839a30c4b2114317a44d8124301190d),
(0xc059c1311c01c0017008f81f07dc00e7d30000,0x25183dcd62d4941cc520c41002a8181531849ee6b16a49cc808c8510014c0c0a39460f7358b525073148310400a906049c6507b9ac5a92831c830944005303022e0700540262812b1c720612a2012211ac00d40654e18f1e71ab0045c91ed00840e40f401810c11c00e00c2d3a56581040881e940dae090450114d73d28198a473d2090d02305cf498a340801201e2404c51b9a4106454b5d11c0875b9808206a099a910c32040b1205227354588e000b52f1307124005135c909243880802984f4b46173dc2404c59106068c450a5f20408d0c8024be0588c49795cd1c88101d4b73240822266a5f1240a30c841135c990203894ec5bd5204111324417364389205041c16),
(0x38075981f0c000f06618030033d9e60c0f7800,0x4a307b9a62906c5a9220a0e005400628e5183dcd525073158b20c410029c03072022f48659139019008c2911804200c01c02c03c04c06205c08608e0070065045a95a86e218055a989305a77105163c2790e0841d8f5c40e248662a9899022e835e440cf00485108c8140a2091e0f021407),
(0x1f017301966020723c03c0071e0c0c01c73b80,0x4a307b9ac5a8e62912818820056009c463093d275b9862906a68828002a00462728c1ee6b16a314834a041380156013138ca0f73169398a41a9a20a000a800389b1e006c5a45c3cc40244201681881ca4815000300500900d012811021823801c018c2a8824d6092f08d91549e9121a4041c649c2512c62525e1049b0610a083a4b49d0678c4d0c81164140230a93214b0b9c049d06230ad5886f4b42c9022a1bd31641b20a8420c9837a60d8a8414bd8352012690a649e408ba0b04160d)]

set_option maxRecDepth 9999 in
private def d18_1 : Ds := [
(0xc701a0e1303cc707c000000003c1e1e3cf7800,0x2303ac01189452c60482002900600a00e01601a02202603102e0430470038033956f648064c5420b1cb692232818b2a4d03c552412009062e58983001504),
(0x58075419b8010c031807810c40de01e3cf7800,0xcf18d2231c91a72291e50ce00f6091c5201001803805807810c11c00e00d2f008702142769deb895a60a0107a4821c0110c9a320542049ee4b0c5438f2041515906d481cf605423a0cd2c9ea8ae034a8246ba209312d09051040727a22091e0a795a600140a),
(0xa1075419b8011803180d804f10c9e98c0f7800,0x1cad825a41638229009c01ec0e3c638a3ca11e4464027c180300700b021823801c0181e311d04484ad2822853d633112111dcd902037918e906201acea222005be4909845299500450e48d6f68d04800e1909a20b1f23c068211cd50a203b243544097496430cab325c888205928411a090049e7694cb7aa009262800170d),
(0xa16154c1b8011803060c607304ce68630c61b0,0x35225a15c38a3864023163c63ce44e11e44201c80c803007021823801c018c1142dea0a444539321b08059a2d30185905e241d8190047345ae291507241140deb20c11441455bd2d784a241e00499868b5c00a8eb108a17364c81de62b420120ef341841a9eb802498a02f73410390432a48b7aa008a2431910e4c41054961115cd89a47830888816f54870484f00098f9162d001411),
(0x70c0bc00078078000fc0fc1f07c3e3e7df0000,0x2280055ea2060104115c622a18e1af00680480380280180880a80cc0dc00d80d2b8350a900f131043281d183cc131d124b950601a47c02e88a4028d4b601b13bd1249ccd0320a925c8001506),
(0xc431c03f21811803303c001f01c3e3e7df0000,0x128c1ee6b16a314834a04138015c0c8139460f7358b520e62906910400ad06403806b0c3504423963d641841a00a814b8c3d000300500900d01e81c811021823801c4188232218f33620188a46b8120b1ed11220904ac78de0939aa1a4a8238127b143394c403903531e7218ad7c49200d22404af6282e68c820158f135c0904645a8f233e0e48103608a16ba448816a4c90e83ce031483789ae9058002170d),
(0xc807c41920c10c031836010c40de01e3cf7800,0xc28d39118c7100801205a660868022e28f3800c01c02c07a07203c08608e0070064735417b1231008f6282e6a46200c8d7254193e2013d8b1b9a9090001adae388af505072bcd204151598a77224082a2b7824e6ac8811c2e049ec590c22858d20870045320b58118a208124900160b),
(0xc981c701203103030631810310c7878f0319b0,0x1150c70d7801305804b009108d28c1846066805a052e18f2804200c01c07a07202c08608e007006c088096ba4889daf89e4011925081ee6a0a7589416858f114f14c0080096151d2f6380e2a56c78d04398a3791aa8022b389a90b1f0448077352c78a414004d63c323c530431d04480119c8208900734f27b12530de49022a82c642b8d204570508324358f8a607001a0f),
(0x483f283f938130047020fb0007c3e3e7df0000,0x7846a483859883c00600a00e01201a01e026043047003803135d25bc23200a83a64a744066415004991424ef318e0825ca1202c0b44303d692a88951a477a010644a20c96f7006d21d11029c981a4c001008),
(0x4c31283f998118053020f98001c3e3e7df0000,0x72d40e0805ae61071078b31109f0600c01402403404408608e007106d18562901e58904d244120946b784458824d20dcf6be44880691202c3a5c880226928620c8046b9eb298e8925d103150188242adee049ac544097224681c627ada12c891026009222a79d8600130b),
(0xb807407f83c1c001e001e03c0fc7e1e3c00000,0x3c629e01880cb4a41a01cb9218e00480700b00300f013017021823801c419861888ae049a4102467b46c22c200a067119855b80f7346c2244a099d20c403410e5190110c9cd33ca0184a26b9e65910a5b99104930380a66b96438502001409),
(0xc03f283f138130047020fb0007c3e3e7df0000,0x1ec1a900e5c620e00f5e916620f001802803804806807809810c11c00e00c4103d6e2186729483709eb905a01ade66b825110083a64a74406640830c80f589ae2a0ea7260091a2c001406),
(0xd181298f10e130041c203b0031d8e70e073b80,0x2d5908386a483c7100317a400600a03d01201601e03902604304700388341dcd0496c1bc415be476b90200d49912008bccc2b4488bd72004e342dee38c520b4062aa49745900110b7c80e68447198aa7260093224001408),
(0x52194c19b0310c06181019033c1e01e3cf7800,0x1e522b10d1a700f60120c1c10ce00e5c5221001803805807810c11c00e00df1034b00a04639dec895a64c0082002c12d2a1b5c47356262a43480c5438f204171611cd5a54c10c203a0ad349ec82e2d8824f82902385b0049f14a0470a20091e2c799a500140a),
(0xa1074c19b0311806181218436c09e98c0f7800,0x18300f60714f1c520c2013e0c01803805810c11c00e00c8a9006e6acf11115238dcd58a21644105c8a430d2e880eb628c329171049cc5146623e003a24d308a1702215b14621464189618824a3b9850417143923318ab7b20092628000f0a),
(0xa5814c19b0311806181218434c09e1ec0f7800,0x71c33c80471401102d23060c88403902900600e0160430470038032992e444125c184188e1901cd8a883035d25304b3b4481bc2a91e006190e4c4105c8af04141408c72b4e2411e1549b0018ab7b2008a6487022a62c262146d3894141203780c88818f5c0b24882478e009362700120c),
(0xc03f483f138130047020fb0007c3e3e7df0000,0xaada3d87c1b5201cb8c45a01ebd22cc41e00300500700900d00f013021823801c0184407adc5410e32906e13d720b4032082e682455bc0c5a9c9404c239a208224c3a56a4c011548ed63d0c429c9902278186b799ae0944400dae909eb01424001709),
(0xd181498f10e130041c203b0031d8e70e073b80,0xd02d8846a45b459083c8340317a402171000600a03d01201601e03902604304700388354012644cd2a48d7c4f200d424846b785cd148083bc12735834a1471ac20135d13c904329c99022c81549912008b4af31d0208d6f6ba40001808),
(0x49074c199e010305c022783010c9e98c0f7800,0x25183dcd62d4941c4131483002c01a01728c1ee6b16a4a0e2098a418015e04a0b7306ac80463803d4ac81c69463c7b071c02d5a489c5b488c03900600e016043047003803709470046c2216c8820a7a485198676b88c1442f0106151e406ac4e7820e6b0463942768203904825bc670c8045b44f734515bc2491e03624ae34810445401a081508ab4b92854012638ab31d6f905cd01062849e96a221288cf2400d1864289cc5935897a20a88047411ae7ac6172c23128f20208f384828824d80da4800e31483179a00916286b1e9021814)]

set_option maxRecDepth 9999 in
private def d18_2 : Ds := [
(0x49614cc19e0100c5c023980c04ce68630c61b0,0x11849ee6b169428653082720015e04a838ca0f7358b5212628c4139000af02511b1e44201eb462d22563cc3823d845401699e4022da00c81c803007021823801c01bdb22c410208613156c13dcd09c072ad827b9a1300e65b04f7342503e2010e07634816882b7c8113c0c20b56f91e05898cb734122a848089a15be47816266be458820410c2d784e29022681589238720411153dac3c011204627c0021c4ac6902d1056f91a2581daf5c4d03c8450844d5be46816277b60688243090441c9ac4bd10545280415262c8e1b62093e07208617c0126c4a3110227ae06894ed90491048705352f6360093e2520861021619),
(0xd1814f01183103050628183010c7878f0319b0,0x46507b9ac5a8c51882941c8005801222c0252f00740962122900b5a51630cd08b2011c31e500f40840180380e405810c11c00e00ca60459053c8d1c22f23472118254002c128eb725e30414571824131000a8ed7092f5b5f13c810304a26020a2b8cf19c83215c69022a831a78804f5c0324882b7a60891e2d01180a),
(0xa431a2c1901d300403a7c300381300e1c73b80,0xc71040570770b6902114005ab08358072f6113000c01402403408608e007006f2a50d21e465006e4ad90048510b5e49152801d461898b0c9ca8262e244082ae0691d6e9062081c4618d8b9395108810001507),
(0xd0c1a381101d300403a4c3003e0700e1c73b80,0x2c20d6016b543d40dc4083901d638200e81c81e803005009021823801c01a0a401deb69a4e0b16a7260710060431ae498470bd0d7acf1348a922e0093a2120ca2290cd74410449621a9c98024c8861172972094441aca87360791a24001409),
(0x4c31c03f198118053020f98001c3e3e7df0000,0x7b059889802d73088482c8346a00157187a003d00600a01201a0390220430470038837b5d104825190421822493dcd585e08b9ac1a04909483509cd081eb1bd71736401102a3a5c85b2468012892a20834ef63462206407ae2531d2e44810545878022a9216c325af912200a0691083220deb6962e00170c),
(0x7800607fc0fe3c01e001f83f0fc7e7efc00000,0x2112211cb18d00780880980b80580480380280180d9e0c00c0fc10ce85c5898014d7948d89862905c01804d8848929cca5c64863c103a462749b1304a02254b91e2c0410f001206),
(0x3e011e1ff00030f0078780f03c1e01e3cf7800,0x25183dcd62d4920c4141cc5002c40b00ef49170e58a79109f0600c01401c06202c03403c04c05c08608e00710601a9c91308b7844a1b12403d720844c8adf200d4420c291497163d441adea12641600612244f6481151d0e7b62081a45011307),
(0x807f607ff0003c01e001f83f0fc7e7efc00000,0xe5916800c01401c02402c03c04404c05c06c08608e007106938228835eb530411940f6a4c822d9244410729a9704061348b2b0643024228c2e7b462749af304a022931031eb92207001007),
(0xc00f307f78018380e00e003f0fc7e7efc00000,0x1078f38072b60d5000c01402402c03c04405406408608e007106c28a232482d018c463c651482d01892034a160a234adea74410448e74ae4a7c410720c563c92034711212b7aa008ba47001107),
(0x58613e01f0003c007800780f03c1e1e3cf7800,0x4a117b5cc5a0ea49483104c0059822a0e5183dcd62d492910718826002d41144728c1ee6b16941cc520c41500168089839460f7358b2914941c6209800b304451ca307b9a52316a4a0e3104c0059020a8c8f0085e122900660720500f62700a40c40180280380580780980b810c11c00e00caf6414792500324ea5a026895e0419ec3c8054c148326009154f61c30045cf214661290b798e9915807c0120c467120816bdd10094448de851d30044b23254b7b226921a73bd69044a14094532dec801c792149400ed2c59259d0551a208264f05160e),
(0x900f2781cc004c7203be00380e07070e073b80,0x72483803d82c79c43c89c804f8300600a01201601e02604304700380329011641a133dc75022192c481a590039f2204c22a92811dcb885a07820b61c64114283a5ea905a3888623b11002c32794ce7b60093224001308),
(0x8c313b01c600c7803c1038077800e0e1c73b80,0x46507b9ac598a45212718820059010d460418f00f5ec2061c812e22600940b401802804806808810c11c00e00c8651c10588a17948b01d0f931264309129a4b480e459c0c299e99212769106039915b0c0910a74bd0b5020d7b8440946c411a5048eb3252b895003398d394e459a48831e9189cf6c012544235440e7b602904e62b0915c930418e87a60b8964401130e),
(0x99812781cc004c72039838380e07070e073b80,0x2d33c88453872402903500600a02101201601e02604304700380351e2b4804e0b46c7b60091106395000b44c52cef4bd634098191e002400e7c581308a3122075c94103ccc881cf6c0b220c497aa0792e21001208),
(0x3e01861ff00030f0078780f03c1e01e3cf7800,0x25183dcd4a18b20c41398aa002dc0b40728c1ee6b16a490620a0e628016c05807638035884f8382c00600a00e03101601a01e02602e043047003883188114c82a7b08250d89201eb904616456f9244a2360043a456196720c291497163d431024152d247b022231e34c95101d0e7b62081a45021208),
(0xb007c8070f00b0c3860780f00c0601e3cf7800,0x9422f6b96c20c415250731400b904815ca307b9ac590620a928398a005c8220ae5183dcd62cc520d4941c41002e01005ef1917006af28849019118052a3807a01200c01c02c03c04c08608e00700695156320a21800044b02f50d651254440cf20c45020d4f494315c0027a9a473161900412346e62df203c02604a472da313d4e60243091641a9e92862c800834bd52145706292188a0b90d845248c19c315c007045a8099454b92a22c7204051609ea711ab90580444123c1ca324aa4c97004503390834bd520c590111430a64080a2b031413),
(0xa819c8070f00b0c5818780f00c0601e3cf7800,0x25183dcd62c831054941cc5002e8120570945ed4a0a41882a71d6c3001720882b52063c8b002980c42483079402d03d00600e01601e0260430470038035bd2e188ac09007041c8599454b5639308053c4d48d8a790a2805205bd2e608a408c0b7a5ac21443080224bd52030911bc01209ac28dcb00dca7916d094420806b925e47284c0bd321c48a5ac8e4bc62905a04a8430c1726448b53dc3489812014c5c48190c404ac4d4bc2490dc06122050c301492888247839464952a208715c1920a9822060090e29021314),
(0xa071c00f3c00c386038600c00fc7e7efc00000,0x10f22118a00c5e720400654b00180280480580780980b810c11c00e00c8513460905ec318ac685eb190402897203d84184d092d0c6c4c92a80f20cae334470aa009262d62167195925bc403102c594268924280ca6140325bd8322d8328a018924600130a),
(0xc01f0e1f30c1b002078078c03c1e01e3cf7800,0x5b07b4534f8359479c83c8a400e00a00601601e02604304700388302dec2092e08d42010aa725eb184035bc414b945214c891d70031d122dee48c520a80741a457c40d740620482f5a889720cd931d1040e5001208),
(0xc207099f30c18c0207807b0033d9860c0f7800,0x3943862ca41c01cb8a218016bd441e01eb9634e21a4467c180300700b00f021823801c41b58f2c810428e941e418816c1b48d8022a9152c7994c73531040d2298ad7320092a291050e390125bc664c40c7360a9148342c4e3c82f0322083645418ea329926ba202a6015be404386239164438e31483101931035cc92a0500180d)]

set_option maxRecDepth 9999 in
private def d18_3 : Ds := [
(0xa3811d8130318c03018818300f07878f0319b0,0x4a115b98d7a548398a20906005d83028e5183dcd62d4941c4131483002ec09116970a70a78e58053048b1801310805b150458f2900807207a04200c01c02c03c08608e0070066292437c5b00392a81dc0114237b8105bc62324a141d6f534324b011939905982410d07504127b04b4ad314380a20861849cd8bc82304a3732040997101592045ab31c68225e772200909a120cd22ae0c702262c870045a47b8298804f5c1d2509500056f8a64e02190f),
(0xc5811c613031830321821980430e66630c61b0,0x3d22dc38635e4423ca39619a40e2c600c81cc0201e80300700b021823801c01bc482b82a81d203a8281480672de53284089dab605c093d68111433a010639a47a4e30b96f0414438c465840261e4a895c082828124e3798a2785878a9601918e6c0124c5020bd678824581889639b004512188267160093e2700150d),
(0xc0874a073c018302078078c00fc787ef000000,0x1af1e82030ec16a14b1ca22316c00950f00b40f40240e401803805810c11c00e00dc0910eb7a42a1012f59d42439a129861248107c44c6acf1824ca2c841224675bdd203146415305b41110467338a47ac0530d846c8117c0c522c6c144300320093627320aa6a0ca29e2063e0d8022f60ce6414860c4505bc722997014412610a300160e),
(0xc0a94a193c0180321e01e0c00fc667eac00000,0xc58a70d79028260b50a58f69121130b60f4087805a07a01201a07200c08608e007006d63d52040271224d59e30485426184588c927840b32dec1944e0900053d67495036b9c093d67328a919062704cb915e0521ae648113c131930cd5c122504043ade92a1cd1b8873016f5152320cc9285cf5880112de480e46895b1049904894143502504f17c00c640126c4e24054c509014c16d044412adf11c890308901996f89641001713),
(0xc0994a073c018302078078c00fc787ecc00000,0x14e0cd1af00e56c16a00b6210065a5001803805810c11c00e00d2089d8e6ad0152c46715239062029862244120c16e0496f491023858a320a982da089061808e6015cf640126c4e64154d419453c40c7c0c1800a27c492194c45be2090a0100110a),
(0xa7014c0f30619802039038601e0f0f01c73b80,0x1cf00952c16400b5e620f00d40e6082213e0c01802804806808810c11c00e20c43544120a5cf5b9f154802304e3640116c8883a4ce045eb30ca2204cd730f00488f28d6f8a8324890e1ade0125c8548268022d911e53b061045525a44f7148691d70031d100150a),
(0x866147817301c3000798030003c1e1e3cf7800,0x65806285804200c01401c02c03c04c05c08608e0070067696404256a6196082189684a2328ce6a4a891de062cc82c4103c9ad4400c3964b898835c98e8004188c8c72e2080642000f07),
(0xa03f503f38016000f00f001f07c3e3e7df0000,0x1cc5c38e01eb143cc41e00300500700900d00f011015021823801c01958f90062091cd089ec039a7218641bc4563a41681285b951048f03250b929f134007001305),
(0xc03f503f78016000f00f001f07c3e3e7df0000,0xac1a01cb8c31441e00300500700900d00f011015021823801c019060904ac709ed4a16f540113c8c1100ae7b0e430c446480f6846e2a50b929f134007001205),
(0xc981518f6c0130021c21c00731d8e70e073b80,0x448016c1a3c244241e38831201080300500900b00f01c813021823801c4189ae88241430e33152f540125c48310227931e1434854c94f8820b31971029e991205001405),
(0x881f411f2e01e000478079701c01ee03cf7800,0xe5411491c922a16c22e10c20f001802803805806810c11c00e00c2272c0f4188518c227a16e502441914e13d120ac062b5cc7a60059c025b8287a88c194117a5ae519874b0d22a8ed882093364c740b101c620482b721ea2198f49e208164d00120a),
(0x58079861430d0f01861e03c00cc661830c61b0,0x25183dcd314831058b52507002f003056461169008c68c1906800c01c02c06203c04c05c08608e0070068389a1882468142b3c84c6b8a0318a763640889010956861da030c4302d4c4bca40ba123910e8852250c8a626408be0e0358859cc110ca612cec401a590506800e56c432118ac42ced005e2609ed584d22b80d0c4081164681d0d288d0044323aa209260f38d0401110f),
(0x3e01e60110cc8cc0660198cc3c1e0060cc61b0,0x461249d6f618a41882a7350005e01182e5183dcd62cc520c4152507002f404c171941ec5a4e6290620a9cd40017800e0b0194146941248b880450c03150488403d03500600e02901601e0260430470038035a4c3128ae0b40d588e161945480a683620920470ac46515206864e5b42c1024e5192530d71040e1409a013d63715215082d8824e59945502416a56c73c4d509817ae497006083ce94058b229eb1b48e626403160e882471202f2022c90d4849ce083d0d21985194c158a4083a2d3164b8820811c2d124aa32c2e90022328b2041717220091e2c310a3031614),
(0xc02bc0872e01e000478079701c01ee030f5000,0x4a117b9ac5a928298e410c2005f0301665183dcd62d4941cc520c41002f8180aa760860a08b61021030b78870e20d58941120150e48f6800a07207a08608e007006a5c9a8230710c14b40492044501b5865a64a2c4f07b96521c720082e7a0e428a411806b729e82482202c8a7a2428062352d2460e2d4020c6a0b1041495998d419458820b4aa20232026ad2863512519608262c4acb10414d419895c946436008a9699308d0451052d238820c2350a8024b88d8869130049912a1aa32e2092a026a184021613),
(0xc039c0872e01e000478079701c01ee030f1800,0x42517b9ac5a92829cc410c2005f03012d6c20622610e1ab00a40856f00e5ed12a2211c91aa2033e0c01803810c11c00e00c831142092dca79048729e35864012dc0229e80c869639a08942641c2b729e82486203200936255a5464998e6c8112c0ec6a24a32c104c4887a9cb04822180612896e43d44635058820a4acc122c62729e89018959e008a9a83260093225435465a0821c4105482a584628022492191049b03a92b328910206282e41011612),
(0x501f131fa1c07804c7b0000f03ce0e03cf7800,0x78483c6144a88a000600a00e01601a02202a043047003883482427a08b1a82a8820b91907494021a881431ee4ae20815e64a90d29d525ba2d3020b51a4579db1040697204f6101209cd102dca93605001008),
(0x5807119fb0c03c04679800cc03c1e60c0f7800,0x41c014a8e01cb8641e018a1230a4467c180300700b00f013021823801c418c8871e417b222402433bd8a12427048687b144489a64b950048b15b571029c981a456a62b5020f29cc77b22090c2412083044527b0ee421f20c40351d243353253a202ae065c40a726059346871c8f6482202a009262b799a500140d),
(0x5067119fb0c03c04679800cf03c1e60c0c6000,0x22b00c60e1c300654700f60f0085ed1e104f002509003801805807809810c11c00e20d8259dc121865020e023e43489417302b14803310a00a889120c72bc2263c0e398851a5b204145899eb700a430d8d12c241a1c7902227850f906201a4ea22db20412e51a256ae40825d1328a41822293d877202301c4c7950e2098f2a1c72046000170e),
(0xc01f131f21c07804c7b0000f03ce0e03cf7800,0xe2807a063078c2895114000c01401c02c03404405408608e007106f021c90916250d009052f22c4a1844c781c8310a32997253a203b60b8820a91507498640482973048798eb045ca93605001207)]

set_option maxRecDepth 9999 in
private def d18_4 : Ds := [
(0xbe01601f80f0f0007800780f3c1e01e3c31800,0xe38072448a18f0806207a42904801c02c00c03c04c05c08608e00700600b06f1250a3b4e863971048b0318b25c41071c68524106c9e2611611364053923790808a9c9198450b16f9020d3a909190116c9ca0a4406a5ca08de45880360964515a64a0cc72e208164700130b),
(0x82e15807e00c33027807830c30d061830c61b0,0x8344b00191348a03b88a88acf8300600e0160430470038031a9cf6400d2452f041694188719549935e081466214c2805f2021677820b4a8e3310ae8816d62061208644c41063da753a20432412086b089065c8112b8e41b5ec8022a9256e330f1020520b620832431282433c495c0122a0ed1b2008a5ca091430453063c8568c8a726209360c001010),
(0x8b815819e0303c0261861a3003c1e60c0f7800,0x21428e40234644201680300700b00f021823801c01ac4478cee90500329d22a62f601a110de491e2b7214d7b131040d2298a972a208324d20588708125c46f0416a484a831de81242a5c8f003590029c9916267022b6b0262146110de4802478a0cd7b131048b05082871e2b91203000e0d),
(0x5067501fb0c03c04679800cf03c1e60c0c6000,0x22b0085091ed00258716c04f207003801805807809810c11c00e00c40921cc218650a56f344103b46a5258d040c859cab6a9c99020589a0991dab796265292859db27c011088e0439f21b08263ca871c811812a0c410418e57aa209260f69d6800120a),
(0x52a15861bc0000f4798060c33cd461830c6000,0x1ae1e51c81ed2081af22822b00e58a00244c18104300540c401803810c11c00e00ca0909cc324eb40e009122253da12990b385c203d8f8010389da2204227aa008a06720449301ec194871902a1364f802272824c7b826120052186c7ac490be2040e06688811050c7c811340a41c831041a25bc90048714bda1509f21c0113850400160e),
(0x52195807bc000f041f86003c0fc661e3c00000,0x7346b83200397b40196bc03d33062880c61403100600e01601e043047003803402293b1a55994533d8090ce44098122c60919c510d8f915c601022219cf114720b00853d31040a7335079162082ccd7a22081e4f519652996303d8811c288824782cca2b5e1800c2244b2194710188f80a4100150c),
(0x5067819fb0c03c04679800cf03c1e60c0c6000,0xe18d70f69118a38648073060062c58860c3801284801c00c02c03c04c08608e0071065325ca6360092c40921cc21865084603898f2a1c4340125952e531a163e47720041890f906201a4ea235720412e51626131e5438e408c065a9c963600914417b10e3c8640002a2244831caf00170b),
(0x503f83f1a01c7804fc3000781e00e0e1c70000,0xebda006812ad041825831025400a80300500900d011015021823801c0186009086b7358a028ad62c680a4464122c7c8a70252f912203ad0a30c446960063a411896e531b20c0000a4481916c514a623d80438e14808c1154e48503001409),
(0x7c001c3f387e01f00f8f01e07803e3e7df0000,0x128bdcd62507818a45a86208017e201cf04584488472863401a01e02202a02e01200e00a00603678300303f0432004518588519664346e8a60079c410306d29d465a1e091e0d3262e2888c185725440522e2a18a41600c86c5c7481ea821d16a60091de6011308),
(0x3e011e1fdc0080f0078780f03c1e01e3cf7800,0x25183dcd6292820c41398ab0030009c0707807a07310806ae48b71f0600c01401c05a02c03403c04c05408608e007106c22a497ac230090e7b4d0044f22b08158869929e01054f5818e1a48222dea18121930835854f4899201d11041af919c5011507),
(0x803f1c3ff80001f00f8f01e07803e3e7df0000,0x63803d8a800600a00e01201a01e02202a02e036043047003883744106c8eb431263c5ee041a9520a45bd431482c0220091a2f71da9001104),
(0xc00f0f8f67007c0303b038380e07070e073b80,0x3569c8a84b07a800d00600a01201601e02202a03204304700388323a2f682072b0cb1a2477a5420052702d125306d114cc935f1041c441d61548091c4467440d7b204915283c8111b14d5b5927441041925001208),
(0x860f01ffc0e00c706387f8ff3e1f0000000000,0x128c1e9439a73316310545200182088878ac83c79c02901971033400d01201601e00a00602602e036043047003883089c800cc9228a21ac8f0a147481d2041b1491855a80c1ad22685cf10c060c90a224a30c88f0214748888300e50c472101e9428e158d82188c92bc8809c0c5c8106bdc98a862020e133ca920c46395e49050001140c),
(0x807f0f8f67007c7303b038380e07070e000000,0x128c1ee6b16a4a0e62906208018408c0f01902583c02d69c03d4b000d00600a01201601e02202a0320430470038833a6418810d5b142504e01ade92206243ce15c94903c6090826515640806e13cab228c11a40879c4a92c624910f3ac2a00182705a6414e4011408),
(0x18e00401e603d8f03807804f03c1e01e3cf7800,0x9460f7316a4a083104e62b400c308701ba2008b6001cae001ec1200300500701680b00d00f01301501981b801b0191c35882092a292b0108b4e2404c20c8038ad8e691072c8d08bda060c8158a4e6a58a011405),
(0x4f013701ce0087023800780f03c1e1e3cf7800,0x128c1ee6b16941cc520c41500188080e362e517c1ae525073148310400c302780b24b8c1ee6a928398a41882006180dc05e108f16f18f00b40c60e00d40e40f62d0076252053e0c0a401802803805806808809810c11c00e00d670a8a64c10f030e1514c98a1e05a5ea020ec304ab3a6487a986015874c90f52cc0298ec8157103d527c0070c563308a073d416ac69121f101c3060cc2281af505cc1a44829c28799915c00a448c901dcb6b1f10483019486129283824572da64a9060498e2b4e72c8067aa0c8ad2a3b8cd5b01241cc9829f262c05031b12),
(0x880f3381c700a07103a1c3c00e07070e073b80,0x23283dcd6296941c62098a40031008f0206ae3804a07ac79071051009f0600c01402402c03c04408608e00700642822b8342e799ea5b2001902513e0052e4128cc26c40c748e54192c19e487a4015092813471048ea618ae7b60092e24011307),
(0x99813071c0e0bc01e0003b3801c0e0e1c73b80,0x5b881c83833801902100600a8248a401201601e026043047003803429647a5923c00a4824733cac220e933c804158e53e4052e0c19c487a56a04182385094458a39a059106273db0045720a54579a0c91e28001208),
(0x3e01901fdc0080f0078780f03c1e01e3cf7800,0x128c1ee6b1494106209cc558018a04e0382403500600a00e5b802d01601a01e02602a0430470038837020169567519240b22093d6250d840ac434c94f0082a7ac0c70d246114f48c520ac0773da880226914835854f4899203a008b64659d48011008),
(0x860f818fc0e00c706387f8ff3e1f0000000000,0x1a32067003302002402c03c01400c04c05c06c08608e007006b639ed9020a8a5ae912008a8a9310b159810438ed104c82bc9238c0008ca26a12451862324af2202703a209360661165001107)]

set_option maxRecDepth 9999 in
private def d18_5 : Ds := [
(0x9831c431061d8072f00f020778030307df0000,0x1908b82847b41a003d00d83400600a01501201a0220430470038037824c72d47298884c032044e258c432c0916364a085aa8024c20ca2215a252c600bd81112058b1439342381440925a8626009222b11c66444104986e11c2d18482902058b1289062081c6e10a209060a4b50300120c),
(0xb301d031181c18700fb30198660c0c07df0000,0x30200ac48016ac201e80681880300500900d011015021823801c019488724121bc2c28a402050364525205c37890c4812513c2c4488302e2092a0e198475c4105186e11c2b54830044e268c622849064532408692222091601001209),
(0x2871818fc0e0c074039e03c00fc7e70e000000,0x5a062e20b7803204207b161171f0710801a00c01402402c03c04c08608e00710643064268c0572cef40e209282913c234881159d8810caf304045c983118e579181580623ad0c7c4120949272c101186d001607),
(0x8c0f807f67007c7303b038380e07070e000000,0xf40b62700640952112c06700340180280480580780880a80c810c11c00e20db2041913990e485e29006559944004451b1e8224c3121e70ae4a480624910f3ac2a004624a80b21de8001506),
(0xa83184f1061ce1f5038f01e060030301c70000,0xe7805a04a05232116113007a01a34050803a00c01403402402a04408608e007106578cec6aa44581e53accc6c88a025126c4071386631db10490573d242804a930c138c055358b30de220a009062b48d0c001607),
(0xc199261f40cdf0006000780f3c1e0060cc6000,0x19c31e3823d230a00481481081a88a29600880700b00300f013017021823801c419e0092dcc33ca83a1925b8a083ccc5a1a788246814f0048af3310b709b21c4012a8c952471049a413c2f3a9c941183580023a9cd214261998869e2082e45001609),
(0xc00f087f3301838203803b000fc7e7efc00000,0x2d0393305b003d03583c7a4890f8300600a01201601e02604304700388349db263a2a4020c8824b69904394808858f5b4a930825911c658c0f644106c8e551920309a363c25590622b88b7c8260214c045cd92607001408),
(0xc231093f318180724c04c30027d0ec07df0000,0xb56c20f06d00c58116606c3e0c01802804806810c11c00e20c225b48f62005188112b1eb505a30822f5b50c11863121eb6924088422430ad5906f0322092da1308e3540124c5cd330e513824181e892ce9881ae64152332208364a19c4600110a),
(0xa07118713301838203803b000fc7e7efc00000,0x10b16700d60d00340e40b40f5e914f2012213e0c01802804805807809810c11c00e00db20418f4192551012098a26ad83444103c92b7314e8022f38d4248592045ab5110539d09929700399173e248004a0a46a4a2477c4106b8a61b04d5c80f20866895d27ac0100170a),
(0xc00f18713301838203803b000fc7e7efc00000,0x3d201481880c81c81ab5e01eace41a4024487c180300500900b00f013021823801c01aa008a64d7a1c7644126ad44414e1119c55bc8090c4b7c806710251a927921f1041cd2996f234510b005249ab0444c19822340ae92de01a90d7320091e29001709),
(0x1e81818f3c01cc008380383821c7070e073b80,0x20b22d00c60900a52e1a800d50c001802807404805810c11c00e20c627ac3203911380e250da9405eb2022a7b1c8334a20ae297c8033a086544107b0ad700477212f6056303d8e684c821ca683d5163a44694a653d91041b223a2083e441944600120a),
(0x1e811d413981d8010380381806070b01c73b80,0x35e0d601cc1221a2c245021e25e1dc012814803005009021823801c01a0126a92612c2c0a5c802dea11c6050d823242b721205890f5302d184087254f609634adec0a9a3009052480d73227818620c9c882a207ba2093e0328482001309),
(0x1f011d413981d80103803818060f0b01c73b80,0x20720906b0ce16100d4ea0eb10f008621001802804810c11c00e00c224492e5bc605246b829f2009010286c119215b9005bd81534481a4a68022c734923be2093a0120ca2001206),
(0x35810b8f2f01cc0083803a3801c7070e073b80,0x250350395b00210318ac0295245bc00600a01201601e0430470038837022a7a4c32848c6c88a040e6414697822872c5208c29589e8881c733d8e6c4122c0821a1e78824b484c5249ea881cd83dd22441019446001308),
(0xc01f0ae72cc1c300a1821a8c10d18e630c6000,0x4a803d6bc5b489c5387ac514724f8360c23032869433400600e0160430470038831bd428024d221c64b42a59e25600c96c987500ab8b1aa80248310a3239a1802481a9e958981880e5918808050a7b46c7016438caf605a21a9f2431cd202058824969d8652c03320a4605a2514cc382216ad4900160c),
(0xc03f0bf12d81c600cc04c2072600e0e1c70000,0x1ec5025429c35e2da28c006b4c00eb023923d61d400a9da0d800300500900d021823801c0189ec734b058c01325b26214b880e65a90c8824969c43228b003dd209d2d430910194b1a9f20b1cd10207311858824b4240452d8530ce1480271984c228ad001909),
(0x1ac116c12f01cc0083803a1801c30706073b80,0x42971058a70062d7914003a67804a05a03200c01402408608e007006e8024f884a220c8d731f2044d0291cd93d50344051ae2081de80c8418010f8adc320862802297c9c808c41939714c00f001307),
(0x38c116c12f01cc0083803a1801c30706073b80,0x1ca5c010c50006c1601899e00ea9c35e01281680c803005009021823801c01b40c7a965399044a1cb89c2a1486c0492d320872a9cf9062081045180cd731ea590e51ae2081de80c8418810e825e3208430c9cb8a60078c4193d305b811001509),
(0x398117812f01cc0083803a3801c7070e073b80,0x5a04ab7801a971068042d7800c01402402c03c08608e007006623a456c40f641d1049f0308a1230124b54b31c88184113a5eb121ce880c1810451bd0700d720b12d12c0811de9685837c012744651102e80064888a133c620c9e982dc08bdd2244101146600110b),
(0x35811ac12f01cc0083803a1801c30706073b80,0x1c2010c1045641a018a5425c19e00ea9c35e01281680c803005009021823801c01b0124194b29c8d6024b5352539903082274bd62438e830d920356a495ea7362091a046a8a7220d004982882011912e5bc437482b801e988c4f905305c40e001609)]

set_option maxRecDepth 9999 in
private def d18_6 : Ds := [
(0x35811b812f01cc0083803a3801c7070e073b80,0x40401cc1a018b5e00300500900b00f021823801c018c2772220925624806c1296e3850c0496a6a4a73206f4b9700485108c29589e8881c733d4e6c4122c083121e7882414add0049f120ca133dd22441019446000e09),
(0x16c11af12d81c600cc0402072600e0e1c73b80,0x1a60034ed20822400a40d58200c4ae0af005401802804806810c11c00e20da17c86a8820c1110b7481133ce5221913b969900a113d510408373560899ec43481298e0432446ad451b5d2089ea802221864f545b00386a8820c7484d08dcd9045053c1100140a),
(0x34c11bc12d81c600cc00c2072600e0e1c73b80,0xd79148950d5806297000c01402403408608e00710637a9cd88242805aa0419209c461a0a7799cb9112042dc089de92c889299c788164920885a4ae3bc1130dcd7aa208064210df20aa2d70205419c788164924437482d8a9e083a0093e22204a3000e0b),
(0x34e11b612cc1c300c6006243230868630319b0,0x14e1eb0851c81e70ef0c31c71811ed12a1ab12e1af00640c603001803805810c11c00e00d681b132010d12ba0091e212086f1913043e4b881cd3ae0053d8230471041040ade9734e083241308aa1acb133d2d2010d62967900460948833cb102572189cd89c3203d5022dc67a4114486342c04719e9894832b8d10490b48d2f31105881cb00180e),
(0x34c11af12d81c600cc0402072600e0e1c73b80,0x22912a12e1af00740558100c4ae0af001802804806810c11c00e20c237c9ca8820c13e205ba48114641b9af544120c04429dc6882485a4430c810639af5148779a209212b1bd4e6c412140282924089deb724430c9ea8b60070c4e905b15400f00120a),
(0x34e11a792cc1c300c6040243230868630319b0,0xb78828e50072f68971108e38e18f38f18d58a49040470062c0847803200c01c02c08608e00710604b1057194408c0c284c23ada95016c415e66902300c8c41d6e33cad5020c904a730871025ee58881404479020c7b5ca20cae3441242d253010c92ce9511cf91e2080c440a16579a2048e441912f2adcc418020c810735e78a889798682c40e5a08090e267adc9001a0f),
(0x34671a792cc1c300c60402432308686f0001b0,0x9460e7a9896ad073148310400c601c30ca307b9ac5a928398a418820063005985ed1ca1c11e30025e11c300440c54916d18704e08f006505208001803805810c11c00e00d4031cae6a0490b405399ec40961129e53c8106b82153d8e68a4780089795cb44871000ac519cd20522298490ad4d04984195e68812b92089798682c40e5806258486795cc02180a),
(0xc067219f2f013c06180078cf03c1e60c0c6000,0x1120a29078648072c7007ac38f68d4886001201c00c02c03c04c08608e007106012ce520de1735490419229d6831d0d648112244a5264d602263950204861734c42bced906204248a19a0092d8f4954e1050f3b9b219005329c97b24b800e82c40d60921501225058d29cc800150b),
(0xc03f24cf27811e060c103a676600e0e6180000,0x6386a000d5386bc7306184b40154902a000600a01201a02204304700380339a4c682224850864891040cb3a4620c80a21dc67bc0358825511ae104ef339b250c05221c97b24b8002019c48515a430087798a260d01001408),
(0xc03f23f13e0178040383c0781e00e0e1c70000,0x62058471803983c0256386a87b44b001500600a01201a02202a0430470038035b150048291a040795c430da2384412b09003c72721b22c40659d492910f4b9a7048c312dca7b241800014890351165601455918d0a448001508),
(0x1b0134c12d81c60083803a1801c30ce6183b80,0x29c01c81481e80e80681881281680300500900d021823fc1801c41bdd24441019025105e71a570038c5735ea802488906b880493c83030cf0008cb8a641001205),
(0x51c126c1398160040388c1982600e0e1c73b80,0x7a378370043059020758e0807203a00c01402403408608e007006f74470048822843002dd163c44181ca7b123388c1226002b5d1449e312dca8022c905e56b930045122422e5be4128c82001207),
(0x165135c12d81c60083803a9801d200e6103b80,0x6622720b08f10e22d1eb00b40940c5af0c114e006401802810c11c00e20cad7311203d51230e40296849a4d435cc29c920454a21cac736404a06b09852040f1489cb9046f4c0111c0ee5bd320c440530a6735243a050048314bc6b7086b71e008864900140a),
(0x1ac135c12d81c60083803a9801d300e6183b80,0x2d38403d7a00396ac8b44b88846bc01d00600a01201a043047003883080ee33d2b1b4456b81163e44520091306a584ee3044b00dc779a09414122458e6bd4919dc680242585f1049d00906510c4f905315b810001308),
(0x16c134f12d81c60083803a9801d30ce0003b80,0x45a2de29c45601281e816818806c4815c15e1c200a80300500900e80d021823801c4195a7799005124c1bd2b744120c04f8820e908a120ca83bd8e6c80a218e44956a901ac089601b8f134123588c19022782443882097b8325886e9056f4c011001709),
(0x1ac134f12d81c60083803a9801d30ce0003b80,0x5af59169108a70d7801a06257057870802a00c01402403a03408608e00710674802690d8b508aa7b1cd4489102807419cc494242a0ef644126a88919dc680242584627c8298adc08086e905714bc10001507),
(0x1ae134792cc1c300a1801a8c10d18e630001b0,0xf58e38f38d78e4804af19108062950b6847047860822803200c01c02c08608e007106112e277493003d0d731ea0449218406795cb51d223146922d4d049827a6270c80e5c08a7b1cd44871001a5419ea59023015e97184408cea419cc881a490ce9798222c00e5844579a0049e4b00170b),
(0x28e1266138c16304400079803001e1e3cf7800,0x1103d81c0353b800600a00e016043047003803331a851e4b281227aa0d7100148c012146253d6e685f06c403411c208d8d1114e04163239b053e21908647c9ca800418888f904706b811000d08),
(0x2781441f3b014c04180079300c01e1e3cf7800,0x16c5841e45601ca5e01280300500701480b00f021823801c41882428c115bdae744017c88511862081ea88d845b86a8808d72c520a4aa800cd621c7430ca2ad303c8062c8107222c7a4432022a7c82b711ea9022d70c22001109),
(0x2f01441f3e015804380078701c01e1e3cf7800,0x4a07305803b06907800c01401c05202c03404408608e007106b9020a6b048224ec78229740b23054f1816e409a410c3273620229ef8820e91487198437c82a8b5c021cc97222083245001107)]

set_option maxRecDepth 9999 in
private def d18_7 : Ds := [
(0x2f01c01f3e0178043800780f03ce0e03cf7800,0x62001d02d83400600a00e01601a02202a0430470038834a2446806b1282c3a9cb882468158a5ba002a4c8388618824f4112e0086a2050e6bd2e8808f904c33886f4b9b104824118eb72a2093205000f08),
(0x4fc08fc0c0608074338cc01f87e0e0e6180000,0xb68b60e80d8892117877070801a54033000c01402403404405605e006a06d7220990144594412b08f84a2301d60919497b9884b9e43b4cb4280849a476bdcb028ec788d202c6a080233090c2bc87001407),
(0x8f10671c70063841c3039803000e0e1c73b80,0x45441e350416450014c1829a01ab1e00c80300500900b021823801c018e0a7062b7b6423150a3bd322300e8820d905234084103db15b9481844d60dee545700c0115b9ed11c68634ce902078a44d7c82a8006b8886f6ae2082a41001309),
(0x998131f18ce04c738398383830180000073b80,0x45a01ec4428a2d201881699220200c80300500900b00f010813021823801c41ac6a3a5e290600140125c5e91a8267212c88245690623a5100496f0a9325c41030ca2001505),
(0x8f010fe1e1c018f3c03c000f03c00003cf7800,0x41e01a8088169d824200e80300500700b00d015011012819021823801c4194ea900c87258b20da9609110c003131ed8022191081900624453079071035ec80a41001405),
(0xa98161e12cc0f0058000780f301801e3cf7800,0x11a01cc1e01eb4400899200c80700500300b00f01a813021823801c41892f8854400d70419e56b1d23ac041a9c988242804445492f8846080d4e4920088642001305),
(0x881f601f6c00f000780780f003c1e1e3cf7800,0x72053078d4800c01401c02c03403c04c08608e007006c6806b905444884072c2f69466218a7821717a40a2992f8820a430e3231c27b641581075492f880c5820ea7262091a05000f07),
(0xc067601f7c00f0007800780f3c1e01e3cc6000,0xa08063118248658e39078072d5904801201c02c00c03c04c05c08608e007006b802458a1474b1e009c48291c332620835471b08b235e9728610484113da0724c428d8b8b60091d2853dc621640408e1440112c8ef5998a8820d9246b230415392f6c8640002c22c4d324aa00150b),
(0x2c71138fc01c7c04e031c00701c7070e073b80,0x45c3c834245e012ace25400300500900b00f011015021823801c41aa4082de641524299af2400e5c940220c76bc4b0a8f20452812c2a19200935ee51965228105bda829cc78824c1bc28124c55b5ee5409200868025c793221001209),
(0xa01f461f3c01c0007800780f3c1e01e3cf7800,0x3cc45c45201cb8a29600300500700b00d00f013017021823801c41a8120b52360964089cd03d26214621912f506406b8c86496f894e0820ec72e2091a05001205),
(0xc01f461f7c01c0007800780f3c1e01e3cf7800,0xf60d22900e5c514b00180280380580680780980b810c11c00e20d409052d12c6c204097a8436916e314e9802285bd82235ca7a641180c86496f894e0820ec7ae0091a25001206),
(0xd03143f15e016004038f00781e00e0e1c73b80,0x22116800c60d1e622620f1c112a00540480280180680880e40a810c11c00e20cc74c90f680ae224e5890d2734081896f540126442731220921ed2a4415c94f8b06080d6f5322080642001506),
(0x60f1143fc860187403af021f78030301c70000,0x20e1cc22a12d1210095e61a80ef005468002801804806808810c11c00e20d70044f27b90d488324314f28c910c40810d6a7b1273492e0408b2b52f44012588c33844d600644950a6282e148032c487439ed4ae00918082a48f1984708c496214f9062000140a),
(0xc067461f7c01c0007800780f3c1e01e3cc6000,0x9460f734c520d8b1054941c00c706045c4e41e00c81481eb1219641a38e01ca9600480300700b00f013017021823801c41a18e8820a32ca70ba43101262154e11d2f090c3281b200d511308b49023009cd7aa497b8c428c4809c03081ae129e9291e57401238901331722c41049d483158e5bcf0448002a9e93056e60881539af48812184026b964324aa01160d),
(0x4f01301fe1c000f3c03c000f03ce0e03cf7800,0x104807317802205a06ae6004a00c01401c02c03404405406408608e007106e500ab8312641c836a18f1483102e00339e74a9055c005549cf324e1110a3045ec4b464048314b04d7b6201b241388c4001407),
(0x3e01c01f7c01f000078078f03c1e01e3cf7800,0x600e01601a01e03d02602a03203a043047003883394c94020e63da218241225eb7298d720103a8a93082088e4e5bd4429d916be00339083b5cc88246815b001d922acca41d0e63e0091a25000e08),
(0x9f01e0e1003cf807c003807003c1e1e3cf7800,0x6207207a00c01401c02c03404404c05c06c08608e007006208d04041cb6b18b83e4040d245292f9010761965280eb33d2e5350a4be0092cec320085352f32cac38c8d5ba0088a41001007),
(0xc331c0f1601d80703c03c07f1fccece0000000,0x22a0a112c00f62600540480680880280180a80c80e810c11c00e00c710403211da6631b10c01258943635cb041015092f724e890165510622b091048c70b600932290a86b011a6614691202d8022c50d2240443048312b0ed336008b24148d6200120a),
(0x2f019b01c01c27803c13c07801ccece0003b80,0x19c7201ac8385844b88bc00d02d00600a01201a0220430470038035b5ca602434850d7286b60921400623acce6c43001e0091a2a114243c4103106f1142788206905e32885004831699c719e2091a0228c81001208),
(0x7301b0c1061c067303b039e078030306183b80,0x340d40b60800180280480680880a80c810c11c00e00ce64bd0090d826ae009062a28c823984d0c8034c50a8820b904a278ce978cc81342c020c951c03689815c4105106f114223c003306498a17104950788a3208690a22081e46000f0a),
(0xac319c31801d1e04038f018761c30307df0000,0x2261ca1210a120d20e1e800540480280180680880a810c11c00e00d09308e19020d8a5120c01138da218924439910c00573464609615010919c46906208002260dee491053992b448117c1a88022930da23847104830624487260092223308e100120a)]

set_option maxRecDepth 9999 in
private def d18_8 : Ds := [
(0x57010f31781d40703c03c060180cece0003b80,0xcc0188d4006816a5a28201280300500901480d011021823801c4181074994f0944e4a0ac235d252c030c991040e23356d20d4c124280254f6156e222405016e6b083405268820b3888128ce6906208146410e209060b3b4c2001209),
(0x93812c71c01c7c04e031c00701c7070e073b80,0x41c01eace016c427c180300500900b00f011015021823801c41ba208364128cc22922f680ce5854940d4278607600a6248117b56e504698a1d200990001105),
(0x55c133c11e1c507303a0381806030307df0000,0xc7801a05a75805203a04b070560340c2080806204200c01402403408608e00700603b56c521e6724620a9720453041d0f5b549719803b16f535c93200480225905c37882262c03511254198b725aa382484ada34284709800325c85342c59c092ac881302d18e2090609208ab00160b),
(0x830f60f1c860187403af021f78030301c70000,0x8ac0290318288b000d7984b46a03bc28401519000a00601201a0220430470038030b0902bd401b84f4a032040e3308ed911608a0c970c496214f906004249003c6611c2521d466362e900063bda1591054b14370a2091205001608),
(0x9607087f833070321fa1e0c00f07866cc00000,0x1e520f18e1471ed22b00f50316914b002487003801805807809810c11c00e20ca61442b9008f1bc0b605a22a4ca41e4c88203711af005a25b0a93292c91de0805426806a3248142ce23a13153a40831ac6a9c9041e70a0c413831048ab1802879c491a88c00150a),
(0x6831830fc860187403af020778030307df0000,0xa100e60c00d40940556f1a812d22a3e0c01802804806808810c11c00e20c6c4494589020108237c8112a4880897100d25411e56346a20a017006192580894447bd008a4c3588e1399af5c4124c1031258853e41881e89052089c6b1298270e009122500140a),
(0x98c187c1c01c5e06301cc21801c0e0e6183b80,0x6381b43844b482c8845a04ac02501d00600a01201a0220430470038834a9f1049072988372dac88202905b1049d0194440b62083883289415112e4022f299a42aa408bdc96a1cd906208146a10c4771a0093161001308),
(0x93818f81c01c7c04e031c00701c7070e073b80,0x5b403901988403502d8a800600a01201601e02202a0430470038836a9cb880c22848e8820d904a3308cd53970044b2239b05440519824740126c4a1308884818790563789b1049d019444094cb72a008924d001208),
(0x860f0e0f330070759c0038383018070e073b80,0xc4065ed18900a40f58716c1ee20f001802804805807809810c11c00e00c024b54f59424198ac792408aa0958c12089096a8e563d66229c08248663cae540114b2008ba44395061894d4a1f20ac0e880c7815a4430013a50f5b84d194c4931f10412e00140a),
(0x50f1b00f81e06073f03c00180603e3e1c70000,0x116807a01a32075050803ab3035102002401400c03404405408608e0070065232009384669ce6049d0624882808b628a3388c15c4127a8691202d0822c93ca220c20114666a88b6256779a2092a08001407),
(0x96078867833070321fa1e0c00f07866cc00000,0x104916803205a06267007a022218052b48a5801240901801c00c02c03c04c08608e007006e802488b08d19dac3be009212e50c91748105a0c71adc1880a821ccf005a25b0a9328e08290168d24614c170a2091163440116346a3a5c8802279392450dd12347239905838f02a01168d8400180b),
(0x7980260e8ce000701c183f07b018070e073b80,0xe62f1ae1c71c900a6301a918d00180280480580780980bc0cc00d60d0760d60939f0684608b64a3890941dee9360358990580c7611057b9cb03212220c7284097aa2d208a371cc82360958185248067456a624434bd488b4120c16093986410e500130a),
(0x40f1b00f866180703c03c07f1fccece0000000,0xe60622800d5240094a800340180280480680880a80c810c11c00e20d6a6401173d2d4148719a40809c10be4c1822611da53a06430a01700e62bc920406e1212d7320092a2b011a661469120288022e928a922c419306089de56a56d7320092a2800130a),
(0x5431830fe060187303a039e078030307df0000,0x15a012c56018b107c180300500900d011021823801c41956d19142805c00804a1b1682a48b1822a904822bd8e929a0818a720d608aa4f208a10112a4146d130298824f40ce2305e1118608a90b49cc9722008b64c000f09),
(0x9407838780f01c3387a860f03c060183031800,0x1af08500f40862708104300c402401803805807810c11c00e20c0513426391036004962d472046f0206f3b125098424c88f028e142d4023c6c4b845094c871e008b64c740121c54559885741660458468cc57201160ce4699a871e009322500110a),
(0xb107948780f18433062061b06c09e98c031800,0x8a403d30c03182c61469c53883420410c21400900600e01604304700380303043095483b48162daa41c4093c0f124274298b6ad427062038e447160a30229220657491104066224641383101d7253871410105196501449099a440d868024e8a0851a44f2316d51c320122090e0a338ab00140c),
(0x1c330300e601f80783c03c07f1fccece0000000,0xb8801a03a02a92054002403401400c04405406407607e006e0684b98f048aa22ca43a4c8702017c1e0515c93a0c4011a66146912028780c971150594e62c49203c6e125c0941e559148001107),
(0xd0c18c0f066060703f80f8781e0cece0000000,0xe4a800540f40b40740952400180280480680880a810c11c00e20ca740c861402e026008ba48615a403c4d1b02659d442a8d100d22404430483179145590a270e0089e46001206),
(0xa1f051fa60060f738007880400e0e03cf7800,0x1ea1c35c008a5841645a41e454014c1a45e00300500700b00d021823801c01850b6a92460043111411a5e85c8027a16d5064020c6b6a92f148240197101d8f9160a08065209495b5e41a9225a24178044048236ad2f41cd00454e915ec001509),
(0xa01f051fa60060f738007980400e0e03cf7800,0x1149059158b0845906805286107800c01401c02c03408608e007006242daa48c8090420194825256d788809046d5a5e8189e85a54404827331f182a4b7159101cb053969318eb931f101550001207)]

set_option maxRecDepth 9999 in
private def d18_9 : Ds := [
(0xa1612cc13801580406039813630e68630c61b0,0x232839eb6b1062a8e310489002ec0a886470d48c50e30052671138e61108072f48a60479008f38032f1806a07a00c01c08608e00700685bd9200cc9691a093d47118ab0a511031eb9120320d6f6401144925799cd81d02904af039b03a428115cd8024f508c11c00c7c50e205308bd927244309089748688820f608f00054f8ba4501190b),
(0xc1612cc1380140c4c0039813630e68630c61b0,0x425172dec6a0c549c620914005d81510c8f14e00d40a5e92211a31c91af2051e71e31cc08d20100640e40f401803810c11c00e00c70031f1408814a8c071e41595a230245535cb11c234822882de42b1e681dc02a4480944f5064d71a076824a7ac4438cce0414f61522405471382b2c4cd009ea0b5c039a451916f6401144929231eb8022890c223b9b0344b2784b1009cd81e4a01180e),
(0xc1312c3138014604c000f8077803e0e7df0000,0x7287a44bc7243b43bc73080403979802103d01500600a01201a04304700380320c327a9c0134ad7c4b200ce23052c7c5125b8f03381053d8348901945eb83523388c209225829d278c627a9c12c890024ec7ae008a2465122e6944b0c8620960a7c9a30382f240127146d13543289619122000150c),
(0xc03f243f38014604c000f81f7803e3e7df0000,0xf68d58f38a58a61f06e40d30f4107107802401c01400c03404408608e0070063090ee6bca2500657008d129f2088606b825429e4424f233a2083d863a6486c1eb0448d70dea1482501d0b931f132410001507),
(0xc131243f38014604c000f81f7803e0e7df0000,0x6ad78f48e61070e48a59078f3004207207a00c01402403408608e00710663adec802498a190045323216e3906193d4e009a53adec444124c0c113a256c9ea20c411bd4d7449229d11031eb81a491b5c47a852094074b1eb80228919a2244a19014f19ccc92df14400900140b),
(0x5431a03f38014604c000381f7803e3e7df0000,0x20e1a61e600d5ee14b1e820a00f6213e0c01802804806808810c11c00e20c6e6914f14825015cd605ea1904032df004521434e1116249354373c822846a7c80e698e9921b002df14c0114496e330ef6c89100ce23044e6c8050906f524eb7b2209220600140a),
(0xc03fa03f38014604c000f81f7803e3e7df0000,0x1e61ab1cc14c3e0dc81a61e822a20e004803802801806808810c11c00e00cc763d72045304082028d4f6b964104a620daa039e7326486c00b7c4657008d129f20a127919d1041ec001406),
(0xc131a03f38014604c000f81f7803e0e7df0000,0x9460f7358b5250419cc209400c906109ca307b9ac5a928314833882006403081c0354c0055a61e91c91ab3e0d4b22120e1cc20a1e600840e40f401802804806810c11c00e20c4a7c4a1911a01bc1273503394c420c327a9c0134ad112250c80a78d8992e008a0ee325923401142dc7089d12b64f5106d7c492004e230d4311032044ad700851b5c2429e11046f535d1248a93ba28349ec040c763d72045304094f8824128dcd02190e),
(0xa207a119380158041802784f6c09886c0f7800,0x9422f7358b521273148310400cb06054ca307b9ac5a928398a20906006583028e5183dcd62d4941cc520c410032818056d50e28013139038a59008a60073118678670022f28f7006a07a00c01c02c08608e007006563d60821c60a4417a8127246d23c123a5cd284c200d2e6944b0a1ef120ed09243480401a48a79c2e684477a9238024d51c62240110c9c62b1eb90229821ca20470048f111dc118a208124a03180b),
(0xa261a1c13801580406039873630862630c61b0,0x16d1aa0055c600254c22122814b1c320122708e08f1cc00e4ce0064095e300d40f401803810c11c00e00dc1100ea7c4b23322992dc8512031add2626208208e0a9e21962780008734693b1e43308872e0092623025cd1a0ac790c2729e129e46801a6029f23a448081ed718654890110640539b13c0c03150253dcd09d420b5d2040d12b84a7864081a277b4490a0b231c0f6890149e462808363d7204131428416ba4089607001c12),
(0xc047a119380158043000f81f7803e267dc0000,0x23093dae5b1462a50438c410032c181531941ee6b16a4a0c5208271801960a22362832c4305b43bc63800971c6a452c7300116ac5305a880489479c4bc81488c7a403503903d00600e0430470038037824d720472186f049cd31122404222406653dc0910618890a7c80d1b40a7c4282a481041ae7a8c2394830c4482bda0509cd2a9e390480729f0014c311021115ea31240838e963d72044d0414907a86e88642021f0c),
(0xc059a131380158043000f81f7803e0e7d30000,0x11849ed72d8a3152808c871001940c0a38464f6b96c518a849c6410400cb06043c6507b9ac5a9283148309c4006502882e128bdcd62d48498a419c410032c1440eb68e38c7002a778a58012a61018d48969129008c51108f48e60d58f3877006a07202207a00c08608e00700636b8452014193de0935c811ca623c12734c2491031b9a453c520940f239a34064530009734c81b1e72054f8824d215c2129f0049c40b4603b5c83156f491a553c480c891001ea309ae08ca4280826b86f520202984f6b903490ad229f102052084436ba249160a00d017b9a629c893b1eb90208899421b5d104032284b0009ae90e2a041d13),
(0xc071a131380158043000f81f7803e0e7c70000,0x658a60b68978c7001b108f3806b030778968f48e39008032770072a58c50e6002a04207a00c01402408608e007006d7c49200d22404054a9e412026680cd720e55bd2429048199b2039e3135ca09644880051a04a785ae2010e6992563ce4185cd508122c0893b1eb902088986a09452041b120c417aa4083625001f0b),
(0x51f8c1fa60060f738007980400e0e03cf7800,0x9460f7358b525073148310400cc0050f808b5e2423122983164524567c1c5a45e00300500700b00d021823801c41b1705440671527189aa4ad120900b2822a7b027119d00458d3a0c928c824a9a07864863a45802293a0c2202411b5697a0ec7b970048d12850b6a92200d84011409),
(0x173000c1e99c000f307f07d80600e0e03cf7800,0x63c89402d7c47207285b800600a00e01601a02202a03303700360320c120890b7a9262ba279018a6add06a980320a938c4b7a93190480088851814f5a6306824e61d26414411c08042d3178860906295914f001208),
(0xa01f8c1fa60060f738007980600e0e03cf7800,0x960022f2914005b15000c01401c02c03404405408608e00710632024112568535d1049902a0e9308232900a4adaf78162534860946c880ce82907494830482f4ac4a698eb72a008b245001107),
(0x443f243f29814604c000fa1f6003e3e7df0000,0x1ed1e100d5ab14c1a61c83e0d461e820e22f004803802801806808810c11c00e00d713a0cf636124848e694627824a780450b9a8224641024f515c30b5310491032cef62127919ec5c4100082d70ca853c8b802488b12679c8d70dea1482502126931e75c01100160a),
(0x5431243f29814604c0003a1f6003e3e7df0000,0x7a403d0296bc72003903583883c518698884f8300600a01201a0220430470038837024a7b0692a081116249354373d6679e208052d409ae8824f285434c011649683b8cd0c8027a865890aa7b0609348272512340117adc72b5ca188920bc0313d4d096448804f544926942e1a60092e2c419e700160c)]

set_option maxRecDepth 9999 in
private def d18_10 : Ds := [
(0xc03f243f29814604c000fa1f6003e3e7df0000,0x1503503d6bc0297ac0396ac730698720f835187a083883c01200e00a00601a0220430470038034260c9022e3bd632adcf509a1201300457233d883b4402854f38cc4208127a8ae185af008a17350448d0c92e008b8e930dcd904850094f5a24c802293bcc68820b921a93b022219ea195ae011ae1bd42904a0001a0c),
(0xc131243f29814604c000fa1f6003e0e7df0000,0x39229c35e01480681abd228c01cb4c01ebd639841c010c1e4427c180300500900d021823801c4188237aa44895ae010a263d4b0a1c218225935c17a969932008bce8334117a963388c14c011448ee63d6c8022992d07718e6922208358a5ae008a24c49de6235ca28c520bc0980228919cb79d4d9122019c460946223d41935c0001a0d),
(0x260725192e01580418027a4f0c09886c0f7800,0x31c38c3cc40231419c3983d644640e01c81ea9c35e44e01481a80300700b021823801c01894f61c616b880034821a4e80ad4f045ae590c728c80189ea720ed090470b9a093d436912750c520a0062c9ec5b9104c4c59396c7a2098ba008a5ec0984568907504921a406802458a5cc7ace28a9e1249d019dc37920088a4100180d),
(0x266125c12e01580406039a73030862630c61b0,0x78c23823c7188247988848a00397ac73003d0218045386bc02502903500600e0430470038036a8c7048292a04a680a691d024846c7a56e440910354248505918e08c24c7b9622046d029e65892541dc1544af90046381aa799654890120e4e5b1e98a2026ba467a8013944e0a9f2044d03bc32009cd89e06709ea0c811340a4802438a5cc7ac2f9004e2c0d13922090e0872dec001910),
(0x7c00607fc0fe1c00e001f83f0fc7e7efc00000,0x2112211ca18d00780880a80b80580480380280180d9e0c00c0fc10cc1234451c4127316a3c810721a918446045a821ca620a4028e2e0b507835e0625715212b92a2c3bc10001206),
(0x7301331ff80000f03803818f63ce0e03cf7800,0x25183dc83b58b518a4188290033806a0728c1ee5a9ac4a06209cc520019a0340783c6a88840395b000600a00e03501601a02202a03204304700388310c114482d7a48653e455c1c70456a915c0834ec311ec88241409234240f6484d1b88313d840a648880f0048b17196f5112240d8f905a0021208),
(0x546125c12e01580406021a73030e62630c61b0,0x9460f7358b525073148310400d406064ca307b9ac5a928398a41882006983012e5183dcd62d4941cc520c4100348150c328c1ee6b16a4a0e6288241801a20a84371c5b452401d23c7b47987ac81489c33c00978c6ac0396a480423888403d01970c02903500600e0430470038030bc07344a36ac4a049cd61d05499c62bc120a8ec110697a2008ae4c648104392a2186a049cd60926414838b96c7a60891801609053a9ae1c01163d2e5948a339a540a4760041734b1048f0788f0005ae8be45041e0c),
(0x1c314f01f8000780fc0f000701c0e0e1c73b80,0x4a307b9ac3996a291281882006800b4465183dcd62d4941cc520c410033c05982f0837802b030d5007ab6902113004a05a00c01402403404405408608e00700673254809624780aa7b10b09c86020c951c25891e041d6123d493140a430e04ac24714cb7c80a2a0e44ad45411c690189290cb3c80f44120238a8625aa0acaf5c124920c039c9103ca8826464a14f5c40e3c8ce6822c9056250de741130044d2298e44962093e0802150f),
(0x17814d81e300107383a038380e07070e073b80,0x4a307b9ac5a928398a41882006a80ae063093dac7214b398620948900340053071941ee6356a41cc3104a44801a00238380400d7a883033c79003d88469c03103943402900600a02101201601e0430470038031892443ceb0a80051de822dc2605e222c234c55000c29229af389005202e4c80238d6854827025cb60ce8504125b06e1014879c8172d8978c4b0c811541205b04e0a88869c2f3c0114ac4418c298824b5090f48c4b0bcf2540020822a93ceb40d620a46f3c8115214270d8b901271bd10545320ac4251de11ae49401ac74012220c728c4143e4a8ae09031714),
(0xc04725192e0158043000fa1f1803e267dc0000,0x89c8240096385bc79c5247b46a47285300116ac71c41802903503981403d80488cf8300600e04304700380353642880682a48d1c9ea20a25404851441253c6e6bdd21c005388c16aa41880891a0af105ae9020430c801894f0b4a87384f50640312037820d72ca7118207a04b734c3391a453c720442812883736458890113c2d748062c08450dcd90225408f0044d24bd8e5a6208224752dac289ea704921c005235ca18a418804e6814f0907228823312002ba4f001d14),
(0xc05925312e0158043000fa1f1803e0e7d30000,0x11941cf52d8d4a083398222801a60a8138ca0f7358b5250419cc111400d302a09a8634600ab1c44a3da29c3ce004b1429240635238e3d629800881481ac421de01ec0201c803021823801c01b81053d83388c1444125a8ed615237aa0530812239e09046e6904629a00931e919dcb5022e6b0492a02f118ae09243800a26b8320448a1bc266b844382037820d72c471982d045ea589254044173471040b252811205024b5854c410448ed5a98f041ae58ce2304f0044d24bd8e584b0209ae93e237120a7806609c426b80f50483914227a871048b0688257aa0090e2e021d15),
(0xc07125312e0158043000fa1f1803e0e7c70000,0x465073d4b6352820ce6104a006a02a04e3283dcd62d494106730825003500a82601a05206af3807aa4802a072e38d48e50d58a60f68c70b78032043109009f0600c01402408608e00700647342500d4f409a08bd4b1a4480a9b224403489013481043d243956d5489100d22404d20410e495843b9f22c00238cc150225690291a04f708a130e04381a37c4aa9004408825829f268c0e189ae504b22440f71045800c3905aa194480c89100c4f5382591200021c0f),
(0x2531443f2e0158043000fa1f1803e0e7df0000,0x7907ac5247b46a47180297980356ac53083402183c884f8300600a01201a04304700388328c447a8326b8030c9ae111ea8953004572634c838dae208255024f5c0123450763d2734931041ec72c8d728a31482f018ec8a1e97400b5a5ec8222d348ee7c89100ce2304f0048d143d2b6086153e407162d00180c),
(0x50c0acc0860001f40fbc001f87e3e3e7df0000,0x7c4784838798820f836188a05bc5c401200e00a00601a02202b02f0035030906f28251141820150f80d910910a0492b734d13ad2f7290789a4d3993243dcd5814b51e468b9a97a08f80e2c1482501cc8939e902daa001408),
(0x5431443f29814604c0003a1f6003e3e7df0000,0x72f40052d78e4006b069078a30d31109f0600c01402403404408608e007106d0c8027a865891c0929ec1a4a822d2d79d1234011135d1049e50a865239e368a41500e86c9698b200340ef644d25a5a8135c57a89208c103bd9132da99204f544926942e1a6009222c79d6600150b),
(0xa03f443f29814604c000fa1f6003e3e7df0000,0x1503503d5300297ac0396ac730720698f835187a08b883c01200e00a00601a0220430470038035c011349874b5032adcf509a1201300457233d883b4402854f38cc41a9f2734a01048f008a17350448d0c92e20838e930dcd904850094f5a24c802293bcc78022b920c96b022219ea195ae011ae1bd42904a0001a0c),
(0xa831443f29814604c000fa076003e3e7df0000,0x1ae6002af40052a31078d30e41068073109f0600c01402403404408608e0071063729e190045890c7822408b52b60d4f008a16ba442bd4b1480e20dad049ea58ce5310f0045726352640c417aa407162d4a2468022f62cee7c49200d224054d8924019c460a84100dcd8964400160b)]

set_option maxRecDepth 9999 in
private def d18_11 : Ds := [
(0x9831c431061c5e03fc1f000701c00001c73b80,0x3023da016a4840c15024244c01280a80300500900d011021823801c01a220824c33854251d2b418b2244088824980ce2304c741132044b05152f0110b918ea424c43c970544a3802418b12d408c743d32541712a5125c41019847001309),
(0x94c1c431061c5e03fc2cc00701c00001c73b80,0x25183dcd62d452250730c4100358150a2348f6807a950909030a4004a05200c01402403404408608e007006858204384a9518224352e802241a1301ac11388c17918b014ce3b5494483104163288a401d524bcce588296a191040c3514ee5a1e602482882418392d40d28314f1048905a5120c410208a301120b),
(0x9071c00f1f0063831fb038000007e7efc00000,0x2d201ebda016c4240801280ca5400300500900b00f011015021823801c01c64a3add01206930c4b0955223c067a98190064115286acf253a2c818ab7a981912004c0123c58b6a90219220929e132d6a91e00895044a96228e0191a24001409),
(0xa9815701283140c418021b030c07878f0319b0,0x2128b54f62dc530d281048700344182470945ee6b16a298620a5043801a20250b02533881c8a471400988402903950c22868c80479403503d02100600e01604304700380348028129e3734ef049ae5a4c829da093d4b491033a1ea585cd49c403820e6944b78c2b80243791a63952a79d00139ac0ae00915a6790e37824d72c463950e4814889ca2605a093d4b10d0439dae0bd4848242089cd4c0113c9e853c2d71e40124413a9f104132704497aa008b647021810),
(0xa831543129814604c0003a076003e3e7df0000,0x10945aa7b16e4a083298413801a40c11384a2f7358b51069414c209c00d201229b4c3d035400681a81ec021da25e44201481ca8c39001880300500a80900d011021823801c018c053110a785c27824d72c692a08d049ea58ce5310aa789ae04823239f12480340921536249002611c62196048bd41749420806e6c4b223da32896191200021909),
(0x84e183617000b30079861b0c20c861830c61b0,0x70c6ac6b873c8a48280398048840256145b423c02978c33003d01900600e016043047003803299eb048ea12420799c51892851ce113d6e3481043c06714675092103d874a903310a20b8c85be27900cf5a4e8508a100c8163951035f06c86b231ca826207b10a49c65218a61242a449e7025808aa43290cd73e08900433902b0c80271a278202f5b8a2448e600c8d7b2408262a001910),
(0x861f0e1f50c0b30187a078c0301801e3cf7800,0x45c2982da38e01ea8a3ce2ca41e19200b00700500300f013021823801c01880f585ca40ce45a543048252184313d640aa497022d2a0ce62e1238462501eb724e4444123c18e334a9005eb510c228c6b7814e4903211d0c915c66c011001409),
(0x97010f0f50609981c3a038601e0c0c01c73b80,0x540e56e1641cb00b4a820f00f5e600c621124009401802804806808810c11c00e20dcf8aa4019c460b60091a2c391c53c00d3488f2b989049485bc8228c02511eb439230808f5b0aa320e950d120b92b7804a43a4148c0b788417206b7c95101e0091a2c691c500170a),
(0xce10b615c00b30079a6180c20c861830c61b0,0x7342388a480403978c79403d82888433c33002d01900600e01604304700380379e288004408dc65bd419010511c839398d7a62a83dc5102271a081580ce2b4ea124241c9ed639504c4a091ccb7a50a1012f5b14821466314490a9075c807339eb28402520900487153d8e6ba2093e082086100150c),
(0x90e10b615c00b30079a4180c30c861830c61b0,0x16a1ab2070ca00256d00f54520a20100e62808f2211e300b406401803805810c11c00e00c0b2b8cd42829398e9095eb9218013d7040ce5081c3935f163950490c093d6c128a938e008b1ca3b5e433d6c41d222840e7c4f204082185aa7322982c722292c8824d310a3709eb3c41244028595c688122904413adf104112709100056f91e2e00180e),
(0xbc181cf5c00b60073a4381821c0e306183b80,0x22a1ec20e1c41460ea00f60b1e416a2210ec00b409407401802804806810c11c00e20c91040b253dae609eb8824138d0e6aa4c8022b2a484539310402d114eb00cd24242a141aa8a5cc91564540116c98922ca041c26709634bc61901e23c4ce40868882415bcee73e4888065110221824141deb7182b7c8ce3a0401960093629229cc00170e),
(0xb86046600c3d00f060187f0fb01801e3cf7800,0x23022e14e00a5452271a518d0c900180280380580780980bc0cc00d60ce82c8d073d805ad87921ae79a05430123add033ca208ca402a0d8a4440c8116a86982d8579a0e69e48001306),
(0x9701870f50609981c3a038601e0c0c01c73b80,0xe30b70e5805a54105807af3006310892004a00c01402403404408608e0071063125c8505eb901cf8aa4019c46089c98a83278c0b1a5c85bc520a8021aa209052e7ac615c80f4392a114923ad914412d815cc8924d32cea43a4148c0b788417206b7c95101e0091a2c691c500150b),
(0x344133013c018e020c00c007360f00e1c73b80,0xb48b61108b5037806a05a00c01402408608ff060070063735ea88241488627352f548310086e606408262a2bd7221a28800e53441043e47591f1041d2094441886193d516c00e000f07),
(0xc067161f6c013c0007a7830f0c0601e3cc6000,0x41c19a01c80cb5801ebce3c611e004a8e21200700300b00f013021823801c41a64022a22431a32be4b30201389004bd8450ce1409c012c23330a47accf6941071c28436468820a5a4e20a9e971243601c17b01219845210608864c7a44a3a16f6c810344a038961419454bcc543dae3c012580aa5a4c70b44800150d),
(0xc03f170f66011e0103a3c3871e030301c70000,0x29e39824c006bcc00ab4815a1de1d000300500900d011021823801c0181e51910e304e21052e43d9250c075c8066be0589022548034bd8e419b22441049d0b10caa231e174801009637158453c044950f19847080cd79c2b41125001309),
(0x233183c13860e787300039806000e0e1c73b80,0xe4035801b17113106005a97102004a00c01402403404405408608e007006621dc5025685314b60e2081c460ad520c011288831054e5b6208106b54830044a36092821caf648cd01c0852564331e551a0059cb2644838824183d6e5098b21cb1040d252d520c410388c300140b),
(0x2cc198c10e60f984cc00380701cc0c01c73b80,0x77090902106895804b120b4007a00c01402403404408608e007006b011e56b14741a29748281106580448725f064403821d20a46a112288820920ca26050928c819022a828a9320ec911602152744970545842a4e89020b8b050048316a46872620922022848300120b),
(0xc1c0b1c01c01f0000fc0fc1f07c3e3e7df0000,0x56210105af2091c61b100180280380480680780980a80cc0dc00d80d4b621a0944c9388232920f8824e3998e6824b429e2004708b924514657c0517482402d4691e284b40c001306)]

set_option maxRecDepth 9999 in
private def d18_12 : Ds := [
(0xa03f503f23810e038038001f07c3e3e7df0000,0x350156987248b803103d6187a483c00600a00e01201a01e02602a0430470038031040c7b88a1a4a20b5cc014e430cd1040f24b1685088d901c30bd852906f135d20b00a4c8d0045e859c022a4817b1cd18dae110a19018f001608),
(0x89c186c160016600cc3039182600e0e1c73b80,0x3dc01cc1644831a34c010bc80168de0148129da3c200e80300500900d01e821823801c0190a98024e330e8419c501c8b4bd821914e6be2180089718ac7c9110158f01dc622249189af5b9520c00e9022f804a32088c7c412718a74adaa8024138cc2001809),
(0xc907c88760c103c121ac6230630e6e030001b0,0x22912e1ac3e0e081e316d14f20a0c10c3045002401803805810c11c00e00ce0338af62843084e852d8f938403324d51e0128a25800668a184534d1048b01a9ac209c67b16a082473164d882072286a615c69022280490049b141466480624848f320ab00140a),
(0xc2a1c861603100f0783818cc3f158060c31800,0x4422804f2081ca08518d1ac20922b1e10a300f5e810f004481001803810c11c00e00d832c8103348741412439ec49d6620e4188206131ae7b16849a45380646064869e05895ec4a1673024e43010348e52386d8814382c826062d0b0521ac8a81061409926c0116c0120c5231114c411c39022781851049b058d440922090e026050d00170e),
(0xc219c80763010f0007b980cc33d860000f7800,0x11c03973063863488402101903d72833c31c79480c01100600e01601e0430470038030a1ec01c8511867044687b0a2305a6424ea5c4b0015af802290996a104121b1e821dcd802458a50a398aa900cd7c1714a0f22c4101198d41e4d8022430ca68824d82d0a3958820871048f00a03001c438b24400170c),
(0xcf008fc0201d0784c383c01f87e30301c70000,0x41a3dc44c3c81d02d832215e242006a4c0d000300500900d011015817801a8190a01c641688f0189254408e0b0077acaa049064b4412b08e88e12039891a240589414ac12428ee7b0c008d227b0a82392e9018812c2a180c3684e549111001509),
(0xf816381b70020761c1038070e07070e073b80,0x5c9516b1d07a5073148310400d7031c0ca307b9ac5a8c520c4141d2006c004e0d6a9460f7358941cc520c410035c01f02f2067806300801b06116007a05a072961108c3800c01404a02402c03c04408608e0070061511221a207780e90498d589017016e5308931ca80358a70524414ef545b000c81289c063564495063a50051e4258dcd10d51049a80a5ec5820e91126414433bd216c94800c4f486408aa0d03180b),
(0x11f00601ef1c03809c040780f1c0e0e03cf7800,0x2516b16a74128398a41882f0035c01e06022062e5807a082c4000c01401c05202c03404404c05c06e076006d062225aa8c9e100d091c08b78941014ce8340c0ae278b8042b4671182320551901cf688e664565901d068c8140a4f729a9011307),
(0x71c0703fe07e70038038001f07c3e3e7df0000,0x25183d8b525073148e68c410036841c1f08808b148042072e3000c01401c02486003403c04c05406406cf0600607e086400d41125d162d8e6864029c6822d5003d2891e2652e0c780d1424e22364c8b803095700494f424d13840d8b84531183011507),
(0x6701271fbe0000f63800780f1c0e0e03cf7800,0x25183dcd62d28398a41882a0036401e07158063108c40072a5800c01401c05202c03404404c05c08608e00710605b82c2a8e9320c563d6793a008b1cb8024549d0620d3243d4d10024185a2901e98a8f0048b17198f588697a8809050d011307),
(0xb00f0f8f07e07c73e03e00380e000000073b80,0xcb4801a99818e012a4800680300500900b00f011015019021823801c418c124bc4a62da151d2b400651102359e487a401509d00459223cad3002238c8a6a18949e254024b228c62b4ec8820e910624b10f3ac2a0092f38d015824a001409),
(0x838f7c0f38e01f80fc0e01c070000000073b80,0x20f00e4ca00940c58400340180280480580780880a80b80d810c11c00e20ca43264082d0c3b54c0396190a231bc490824e434e01856d128ec7b8011a4447a90b38c4c3adea705a0001406),
(0x8c1f1c1fa6006707078381806001e1e3cf7800,0x41c382016b102ca41e1d400b00d007005003011015021823801c01a127699c5045901898f20572538053022793569520e64400f4a8ab6880a72c2478cac340126c5e92a0e84964671db1040447b16e50c1209cc9045e88164d001209),
(0x8f01170fa1805985c3a0c0071e0c0c01c73b80,0x2241ed00540f5e120f0a818600b621124009401802804806808810c11c00e20cf2040d15b9ac2808b095a93bcc8834ef3496e244ad3bccb882458114873c691482c0399254403388c12ae203bcd0249a84802f928a3208417b12e4494301e009362b714c400150a),
(0x1871860f13e183f3e01e00070e0700e1c00000,0x1681e818c4218218e0c800680c80300500900b00f013021823801c419890414126ad875262f900281b84008c823b54649462324af2342c00c45790203364c001305),
(0x4c71407fe01c1c031c31c00701c7e7efc00000,0x1e400640d62122f1cc00180280480580780880a80c810c11c00e20cae78cc412c2a020e90c011531ed315d20106b12827440890298f6ad10048f15b12d7b620832471a448001206),
(0x7e100ff0fc03f003f83f87f03c1e1e0000000,0xe81480300500700b00d01101301701901d021823801c41a4051996740941640125b50f53923249c1044c23bc6271c81344af02d90035ca8a1e95b1a18022a725e95020892ced330c7290120a86913e2083a4b2306d001009),
(0x180fc00f1f018383e01e003801c0e70e073b80,0x22e20720d22d00a627003401802804805807809810c11c00e00d5104132238c829a20812456a5ea02dc1430e91a8483b9ab00d424852e82e205150438c323880b7a18e2922b3020f535274246a9022b838b004891624ca6aa2082644418e500110a),
(0x83e1431f803de000f80f818f63c00003cf7800,0x72f6115117003a04a02c03401c01400c04405406408608e00710663bdc55260858043930808a428695ee800ca49d0b6364f8820458d450216951c2673d4b049f02b4ec3082450c117350c4824f720c3390a41b50c70a418816f548103b0ad33ca661c104ad0a00120b),
(0x7981078f0f1c03f01f983b070e07070e000000,0x20e0cc00358406400640840480580780280180980b80d810c11c00e20d2a1343200d113b16f44012334ae735103be496016048dc269c880a900905cd4b14b3ad8093e06711a55213201c6e1342112e201990439451048232a4ca2008831ca36096100130a)]

set_option maxRecDepth 9999 in
private def d18_13 : Ds := [
(0x3c0f407f80fc7c00fc0fc0380e00e0e1c00000,0x2583003502d59c00d4a800600a01201601e02202a0320430470038033a620920b033c820b963048ad33085920c08b8e348c4e9002669584189a66480b7282a8024f59d896a00a3308b1a447080e24850451965001308),
(0xcf813c0f00fc03f0fc0fc0380e00e0e1c00000,0xc10c700d40f46400340952400180280b40480580780880a80c80e810c11c00e00c23148112b08d3260091d04795c66ad920286f1382f5ba40521a7624e90c008228cb2814661163488e1001606),
(0x281951999c0d0304019980f033198060cf7800,0xa69078e48d4805205a04206a00c01c02202c03c04c08608ff06007106c73c4809223380ef7358524468029325c410308a118247231a2405e25ba009048a1a4c593620821474a1ee6b0c489e40001307),
(0x601f38e171c0c701c01c038003c1e1e3cf7800,0x3501d0317208bcf838ac00600a00e01601a02202602e0430470038037ba044006a12425045063bd895a8c72c81142d2c5104d8024e58d810820d7b869120862c907045896a86e63db0048440be008ba481a889001308),
(0xc01f07e10fc03f003f83f87f03c1e1e0000000,0x5312803a00c01401c02c03404404c05c06407408608e0070064104c3901e78151103125699475a9289022d330ab4822e521866956209163040ee2bdf0011d20b46c118e58824822869001107),
(0xa00f460fb30003819c183b073018070e073b80,0x33078e5807206205314801a00c01402402c03c04c05c08608e00710627056301d2d52062535287c82e001c84b4e260d61188ea43dd203426882049154c4ad49045f220ca2331722401169506001307),
(0x53318cf1a60060773c003980600c0c01c73b80,0x6286b86bc03d0255b002d58401501200a00601a02202a0430470038832924a700c8624ea7822b30ca22056f61c11284c252a2013e4132ce33adcf328b223000311ec2a9c742d4b4440f11025188687a6209060d001308),
(0x54e18ce1803d180307a07980600e0e03cf7800,0xed00440b48a14100a5e822f001802803805806808810c11c00e00c408288c1a1c90802428c4a4ad0e3b172535c02bcc41a56888242804824492e8806180c91025c890a01001206),
(0x70c123f1a19c7803038cc0781e00e0e0003b80,0x18b22100c56812a0e100180280480880680740a810c11c00e20d2f049116acaa210a93a2407b6261adca64412140254b90779a4468030049917284b1ae2082a4148903001106),
(0x43e10fe1863de000f80f800f03c00003cf7800,0xe808c542422d811000300500700b00d012811015019021823801c419caa72cc9782486c4106484a22c61229c21a5a860002194814b1cd40a009062e60da4001305),
(0x81e18c61a0305b0539ac0043630860630c61b0,0x25183dcd62d4941c83104c50036c104c6f69159148d70073008c29048f08c1915007a66110892864803200c01c02c08608e007006c10e413c4ce040a6031f2120e9514c063e4a4096720e4c6a5c88ae067b10259e45500a67b2400ac49531d254011208612802b12927331e5048267a96241d8a81e2008dc410592009c582a275a411449a51988163dc6100a79289004871431ae4ba209320a1848201180f),
(0x98e0e0e00e00c0fe07dc038003c1e1e3cf7800,0x74401178488404173c8206143ac00600a00e01601a02202602e03703b00368339648301ab5312b04a0f608c138ca0118275a1897a92e0350791a253954b4bd0d33807326487a8ae034627c1915c8240292591a270390d001508),
(0xc3314cf1581d0074c033c180600c0c01c73b80,0x20f22c00d46a00e5a40ad00b56100540480280180680880a810c11c00e20d6a045a619444094125bc8641d2e2b9a05bd52390cc802289052278c6192a008a1a912e2093543388c132ded3a8b223806039a42a9e742c0e13c2562d2a42968881a2204a300140a),
(0x1007e0f80781fe078fc0fc0380e00e0e1c00000,0x3e27c1be0012c58182254016ace0068c800300500900b00f01101501901d81f801b8190a011a5040ce16824362a0b0c4474b80f416269120628c9203c4e098a90a207791c0001705),
(0x1e180007e0c1c03f81fde3bc70e07070e000000,0x128c1ee6b16a4a0e6290620801ba2060f4ca3041dee6b16a3148310400dc1003f82280c80699e014c527c1bce2a200300500900b00f01301701b81d801b418a2730c255112029892045e2605620c64019145498b178cc41302b01d0a7a6501b84d4a20351c4e0b40a4a227901c36883112c60224ca2c4854980358981021409),
(0x860f807fc30003f1839e3bc70e07070e000000,0xf40a46700340c40840d40662700480580280180780980b810c11c00e20d8b9022d2b89030803705e72a4ca2989203da35898279cc309544481477c8080a46e1292819e40809c12022f6856e31cad74890044eb4304149940921e71844030e4f3950400daf088a7220c10096379126514a4045f258d82311e5498036056200140e),
(0x81998c19600158c121ad80436c08606c0f7800,0x4a307b9ac5a92839062098a006f02086dc51cf0095e908c0ce00a4891e10085a30cf00b5e508d00180380580440f410c11c00e00c0859d2d7946622d25199af9022803c6e214eb1242b035c97948819928310ad7c8105ba4083e27308a103daa49d68194807b4e9520a458d82091d2040f152daf882451a48601180a),
(0xc8c1c431660118703c30399878000001c73b80,0x8901a400d1bc2a001578481800600a01201a0220430470038034a1a18022c118652492e01d467b109330f10489028da892571088101052a42db0198030a2495c5a20418688127240b24092a40e008b641001108),
(0x32612c6170c0c3c0661019033319866cc001b0,0x8f10e1e322b20100f60c14f0c12210c3006401803805807810c11c00e00df1008f0511c30a440928267b5c57b8698820811c2e0c8027b60a8a4ef6446e2260040c8831e4082e2c41c6e249ec8ae0f8824e82902385d0049f14a0470a20091e2c791c300140a),
(0x39412cc17180c7808c103807660ce8e0003b80,0x5a46b82bc03543c39053c29c19883089030401900600a012043047003803519c411ded08c0379dca802428844e33db1048235094468467899e0189c77c4100c949802488b1e57104a8022d78dd20846f938f050811001408)]

set_option maxRecDepth 9999 in
private def d18_14 : Ds := [
(0x31312c3170613980039b01e001c0e0e7df0000,0x1da0168189dc24838c15214201ec184103c221e29e0de00a80300500900d021823801c01be2083923388c16824c521672a4852024a625680b5ee19c469060088dc57ae0060a4173e418820719849399af902088a8619004e2c17163e2093a01308e3001809),
(0x31412cc1718127800398c19801cce8e0003b80,0x20c16e0a600754f00c40d4c10034a7001802804806410c11fe0c00e20de9902282414e28dc77b220905622a0ef3248d548011824c899677086271d910497008c4772e009062c001306),
(0x38c12cc171812780039cc19801ccece0003b80,0x2dc4184421c814c00e80300500900d011021823801c018c520302b819c72912644811541a84920a715af045cf906008a069121306c412715e4088f033a4b1818f4455001025724aa8022d7c88943a2093e0340921000f09),
(0x38c128f171812780039cc38001ccece0003b80,0x1c916e0e100f62420a2210af005407401802804806808810c11c00e20da53a0c95c88a018eb101ec204a37c410728691202e7892344830045f1041d20a46810864605c68ade0104105b1e619dc953da8902258104309dd2041915be2093a034890100130a),
(0x2a6126614cc03f0460187a0f000001e3cf7800,0x11201aa44008adc2de012c1600300500700b00f021823801c0191ca7b60018a413258d3a9722a00221da11aa09780647a9d1048500906193950009b1001105),
(0x34612a614cc03f0060087a0f000001e3cf7800,0x45628424431c41801cb1e00880300500700b01a80f021823801c0184408b52e28d440888f19dc08262323d2e8824280482749ea8806180c4e9053069011001205),
(0x92618c614030c3c6601019033319866cc001b0,0x71c73c88400901180421402d23402503100679c30c00e03d01601901e043047003803611ed58cc829c0f48981399c5500c593da00912312c8f6b066414e0089af4b8b204148391e39020c8ac4a6bc2e2c93101067322408322b41c6f23991041616a620928c22b88b04592394664342448c468960000170c),
(0x11991c19363158c5218180436c08606c0f7800,0x4a307b9ac5a92839062098a006f80486ded18e00c5af00f60912c20122a1890811a322922108d004401803805810c11c00e00c09218656b1015b0075892a08dc42a5eb80221309ae8824f828c2285ca81e20114267bdcd3c410308a102d0a4b5851988e1058f9020a89c41048ea6386f20d920900a59d02021275b5862146f8824e828c2285d0049f13984509a0091628725ed01170e),
(0x13e1131f27c11f0407b0018f63c00003cf7800,0x22062e5004ad78c70d4116800c01401c02c03404405408608e0071067299b20412a62c411948043d8e4a4123218d21467111ac08d3143c063b58552608581a53bcc08256853a2023e4158d420888a182287b1c30c9c40452f408c7040b2521a958dc97b22020a4100130b),
(0x831f131f21c11f0407b0018f63c00003cf7800,0x22e1ed00440758500f60f1ea1250094e800180280380580680880a810c11c00e00d70045522bced30c4f61029921c0399485b1b22c4004248163cc3288c742d31049ac2810b6292579da6001606),
(0xa981198f20e10f840398033831d8e000073b80,0x72401903131c83c02d03500600a7a441003d01201601e021026043047003883315474b1b224403438ec78a41580227206c7c971020f26b00659464680ea424ab23cca80229911c57986c7c4120a1cb11492499b13a910001508),
(0xa2611c61303143c5018601033319866cc001b0,0x20914f00c40e48500a62a20300948c2011e70c300f401803805806407810c11c00e00c833950c6c811580a861cc3791ab2824b331a21a48e7c5320410138864045b2595063a9867162090961709ec4c4125402c5886a21a40894645c0123b1a6409500058f93a2900170a),
(0x13c115b127611d8413a001a749c00001d83b80,0x75804a678d7906803aa7034001b109048a7804280806200c01402408608e00710672824d62d0a490e85b149234122886f4ba0091a2173d90044c112865525ac5a244380430c9c68820c7882f93931040c3001607),
(0x13e115e127c11f0407a0018f43c00003cf7800,0xeb14f00762a00448800c5a90085011af22d001802803805806810c11c00e00dc20c8838022c795ac9216951c06008652052e63d02235811a6087806f4b89104850090700458f1064e001506),
(0x1ae115e127c11f040780008f43c00003cf7800,0x258a84880114088b46045bc82c00600a00e01601a0310430470038033ad053358a4c80010ca40a5cc7a044748237b20088c4e9051061011001304),
(0x1cc184cf30614785038c0007660cece0003b80,0x14818c1801ebd00169c814c00300500900d00e811021823801c41a1315c8107b5c54a0ae23e009362580224935895a0cc7ac64504e2010a641e0092d8d73e4a88069120223b82332a4f600064b10723d6d2948d8ae483a4d0001209),
(0x82999819400db0c260061b3030d0660c0f7800,0x9460f7358b525073148310400e00428cb8a19c3d0012b9e004bca00e81691401ab46018b4211a00301e80700880b021823801c01a540931ed194865a04f0b872044e6539a5640127c4aa900cd7c131620e2785c392e0000dc40bc453a16a60ca433da99010e0bc52041713806e42c87789813ac4e1bc240490c00cc42a9697b4489002e240f158123310ac7a8ed01180d),
(0x7c0023e0263c18f00783818fe3e00003cf7800,0x128c1ee6b128398a458c415001c42032354a307b9a9431673148310400e11018f80880ebe046045e31a7c1c4a2d831c31025824a0129d000300500700b00d011015817801a81848300991926084002c8a48511860441a4484628b088844691482c014eb4a8127b5c63364f39549721638b12222241800a04bd11688e131dee8b64059945021909),
(0x83c181cf38005781738738874600e300003b80,0x25183dcd62d4941067308250038c101a6e78f6807201a05aa3002b050f20a6072110853004a75075807a00c01402403a03408608e00710605bc87698291146e3c4120bc48520667094f904e04954f590f033000219a7614490ac4353c2e349110240661dab7950431c0a7c8291950d4c5f0049855904f520ee348230157261131334f0011a0b)]

set_option maxRecDepth 9999 in
private def d18_15 : Ds := [
(0x80798319380056c14f84f89358026c04c30000,0x4a307b9ac5a928398a20906007202026c085cd1ee00262820714b2292270811430872011af22100656314c00948a08b00f401804403810c11c00e00c8f524a830861011ea320a910c200088e184a753d02429e170e45881202306d3bcc8581eb41925690e3514440c80e1c1022a9e170e48801e4008722a507084a371048901ea7094f0c811440ab3a9b24c06c244412146e4480f534eb7b24089a09011d0e),
(0x1780007e04c3c30f078187f0f800001e3cf7800,0x3e0010b5235c014a8a31a21200300500700b00d00f013017819801ac18c4d8902a9260041df2299d1601641b6408c14248405404e653d2e89d0c02e2e3164f001305),
(0x8781838fb0002f82e38e3a3801c70000073b80,0xa4ca307b9ac5a0e6290620801ca0878100d02959c03d31c5b082c01941088400600a01201602101e043047003883025033b9ec12c2d31644545f00302b3c50e924601256f71c035090141c090bd6411466249a5544ec440414c4125bc6871551041ec3124d011408),
(0x81e18661b0002bc2b98b9a8c10d180630001b0,0x22478c1ee6b16a498a418820073021985079460f7354962cc520c4100398103c328c1ee6b16a4a0e2098a41801d00806b0117340096bc5b059401d88c8040218a8029f8313c78432c30c03d21400600e0190160430470038031911203d85699482024a7b0cd28cc01a487531e82bccd38ca24048020e406b1f14414b0ca274c0c22b80521c69429ec32c408264e284c7798a404901508620b9eb9020989c412b8c703d325a8666958f20248031b0c),
(0x1660011f0531c4c741c183b3830381000073b80,0x265183dcd620eb518a4188200738866065183dcd62d0731483508290039840326d70f88a2001ad3907803282005a06286910808a38863800c01402402c04203c04e05600690688b581590671008504991721e730c308b6404894b68c470c80a4256533a2479d4c480a63bd0e89012608618b6404a147021907),
(0x1fc01c3f387ee1f70f8000000003e3e7df0000,0x128b9ac5a928398b020c417801d401c437c9cd8c18b525073148310400e900e1fc2200ac5a012b0c018a5400d00f01101501700900700500301b3c180181f821944460c2b92a20605655008719842206406454558ce8731b203d303082b8a805610c3021505),
(0x6701271f8fc000f6381c7b8f00000003cf7800,0x7365183d8b525073148310400ec03380ca307b9aa498a441d8310560075801c8daf0046210074e800e40180280380580680880980a40b810c11c00e20d209354809c4619cce52ca982180524044482e19da72b14b9020e898834bd026c82a01cce8964b4b150021306),
(0x18716071a3e04075e0003bc00fc7e0e1c00000,0x1925c60f7354941cc520c41003b80c0e2c5ca2e6c1ea4a0e6290620801dc018719460f7358b399491882522000ed00079bd2010c02006c0e45a182018c4201ca0818e00300500f00900b00c813021823801c0189a4915e65840310cb223ccd58026049c52216c11ce0330a9209017100e5a02c498e541d26548107458233c832824b0b50c74012494e6534657904b904c0031709),
(0x107e0601ef1c03809c05c7b8f00000003cf7800,0x36518316f72928398a418820077861c065183d8b524c5220ee1882d003b800e4715802207aa08e2803a08274000c01401c02c03404404c05205c06e076006d06222d411a5c868148915203120f3903200e2a689cf0412c52ccf3a0a6281d092d474b083124324354e78861412406a5ca021507),
(0x1800000fefe0007f83fc3f87f1fcfefe0000000,0x1f0678914008b108e8800c01401c02402c03404404c05405cd0600606e07684aa110386b130a43c4c31482f031708a9a0925c8001403),
(0x80ff20ffc00007f7c003f87f1fcfefe0000000,0x6b803d7a083c00600a00e01201601a02202602a02e803003043047525ee4020258d8c5b9ea802498a06728486049ed1298e921f14c00b001204),
(0x9e012e1fc00070f4780078f03c1e01e3cf7800,0x83c03179800600a00e23c02d01601a01e02602a04303d0470038833022c2bdc2385073201073e4c894835bd424c82d0190e915f104187001204),
(0x7c019fc1c0001e000f80f81f07c3e3e7df0000,0x15e44c3c201880300500700900d00f01101501701e821823801c41ad2c7a0ea919a0628ce4bda75a0051c0027ba44884c85c4127b4ec4949100dcf80a41001205),
(0x1e00000fe3e0007f83fc3f87f1fcfefe0000000,0x7c00458a073c00600a00e01201601a02202602a02e68300303703b00c47884aa224cc5a6485380d8c14b701b18311249c81900c510e2f001204),
(0x9e018e1fc00070f4780078f03c1e01e3cf7800,0x35c44221e018bca00300500701680b00d00f01301501e821823801c41ad42605ed22460088801b5f15496839a45645f0038ec8820f748c82906b7a849905a0001305),
(0x6e019e01c00000f4780078f03c1e01e3cf7800,0x110806287800c01401cf2802c05a03403c04c05407a08608e007006f111630aa49880e68810e7c99028c8a8ae0f68642001203),
(0x880f9381c0003c761c103bc00e07070e073b80,0x9460f7358b518a920d0209c00f004249b9a012c0244e35c414006bd43c819e7c180300500900b00f01101e821823801c01918073e2b418e5780291306b3910d42867901218898f8ae40324a822502605ed51c6041c511b1af901243141273e0c8adaa1a0510c9303a9a80a60788a43011609),
(0x8c319b01c0005f850383c0077800e0e1c73b80,0x8c24f734c7615220ad041a800f304489ca307b9ac5a907314831052007a02230e3093dcd4258a388262906b003c01038728c1ee6b16a4a0e6290411801e2081538ca0f73589418a20a8e41ac00f00406980eb5c4080de45044c012bc21de3cc01680300500900d01101e821823801c0181e44158752c290b1ee045491a0494196793da58912704492414cb6a12d79d8492e203b4a8244124c0c30c80273e2a830e62a09104930698e82a60b9122d051509),
(0x87819981c0005c751c083a3801c7070e073b80,0x4a307b9ac5a928394861882007a822a46508bdcd5258b41c8330825003cc1112728c1ee6b16a4a0e4198412801e6082939460f7358b524c520d0209c00f2040c9b5c402442456458006b9a014818bc23c80de00300501080900b00f01e821823801c01bcf24a0036094110d103c5320adaf624cb515043810f6b12b508e1000e3609af0ad281b42b148104c50d125630a2478014c7b812220c7290c57ba408b20a1acf1049a90bc415b5e219e29921a3124325c1113850259c697824d04170d),
(0x5313c0199811180438bc08701d0ec01c73b80,0xd4af00a401802804806810c11fe0c00e00cca834eb4c88e28d900450178a4e1a22013dd20c1863acad802249246e7c82c80228124e53122082e4d000c06)]

set_option maxRecDepth 9999 in
private def d18_16 : Ds := [
(0x53130c19981118043b8c08701d0ec01c73b80,0x45645201cb8c15e44c00a80300500900d021823fc1801c01b53201d64894ca1b2008a02f149ce8820c904e230d693a8d06c8b120d11009ee9060c001005),
(0x5c133019e01058013b2c02701c4e0e1d83b80,0x40e41415e40800c810803005009021823fc1801c01ace441640536092b6005bd51248e364011305e2938a43a5510497068dcf9059030811000e05),
(0xf0130c18781418103acc0071e00e0e1c73b80,0x3d401881ea5c45a44800300500900d011021823fc1801c01a126802443adc54adc54480a3c0c21a9ee8820c904a46acf004931409ee9055160c10001005),
(0x5312a31a461260043a43a6001d0ec01c73b80,0x45201cc4c45801e95c01680a80300500900d021823fc1801c41a5ae32ce591220122201bdd05c8263824a895e96b0688820b13dd208dcf9051158810001105),
(0x258133019e01038003b1c04701c8e0ee073b80,0x1e81481c99e01081a80300500900b021823fc1801c01a9104c805399c4188ee7c41064825311ab9022a8206263dd0044f20956f91130045a6000f05),
(0x2e0131818f0103800399c0f801c0e0e1c73b80,0xa6bc72402102903903d00603501201601e026043047f8300380374410648271a0425c410606437b8a6491516c8f0418a74a20d9122a001204),
(0x6712871a0e12c0083a83ac001d800e1c73b80,0x398388b881c83002503d8b089c02d33801900600a01201601e0430470038030258f72c261944373e415c0024c4698820b1482e7a18f31e408b60a3154e42d92234062a12772a446006b802297484f08dcf9053100970001508),
(0x1f12a31a461260043a43a6021d0e001c73b80,0xd8bc7988b48308a402103d8a88b02b802d01500600a01201a04304700380331ca023d326a1420a22082cce78d0f20c105982713e008a241308e3290ec339524a00c4a80d71e44894688820b13dd208dcf9051158810001508),
(0x15312a31a461260043a03a6001d0ec01c73b80,0x1af1c420c00360e20a22900f5cc00e62d1e60086260ae00b405401802804806810c11c00e00ca43a0ce54989035457924061d26185ee44412141654a0ee6816c91041045105bdca19cc9792402b58a629c641cb22400d3ad4931644880688820b13dd208dcf905115881000190a),
(0x13812871a0e12c0083a03ac041c700e1c73b80,0x81c0390358387a883043c03d02d02501900600a01201601e043047f830038831bdc15c011149262a167736446014d280cf648f140dcf9057000931001504),
(0xac139818f00c1818c01380709c0e4e1d83b80,0x18f00f40e4af00d40740b401802804810c11fe0c00e20d882ac8d548f100dcf904d1009b019a208344f7482c2824b8a48a7a06e7c82d818408886673e2083641000f06),
(0xcc1383181e0d800f01038076600e0e1c73b80,0x2241c400f4ee00480a62800b40280180d406808810c11fe0c00e20ca43b0cd4496e0312d415e492e20411e6495910496961a2091168395d1041b20904518dee905516c002001206),
(0xcc120f1b0601e06c01038076600e0e1c73b80,0x3cc4501de01a80e80300500900d011021823fc1801c41a588392408aca61b6008a82e149e9418a78ae447b089718a86441258dee9055168810000f05),
(0x140e08700303d00f7c003847083c1e1e3cf7800,0x78003a00c01401c02c03406a04404c05e066006b06418a418440b6b0620ca11235805b9492a24f59987525c7448ab331e32300b6c2229052a7151202ccc38e119044b6900c000e07),
(0x13c1233181e078033030c00701c0e0e1c73b80,0xb7905112007af40073150978f5006206a04a00c01402403404405408608e00700652490702cca7240d539ec0a46813d8d8024148d021b220835ee148255b90451e4688109348ef2b1605086c7ba208064d001607),
(0x36012871a0e12c0003a03ac001df00e1c73b80,0x41400c99c40e01681281a80300500900b00f021823fc1801c419db162145919e43159151e40235034c41058a4173cc5430ee5489100d70009ee88649001105),
(0xac121b18f00c1878001380709c0e4e1d83b80,0x4a07a06a02a07257803203a00c01402408608ff06007106a2b88861e209246e799b0044321314922e27916082910b53d32644082312a900a78ac62339f1041b208dcf905b0008d1001007),
(0x48e128e1a1c1380007a07b8003c1e1e3cf7800,0x9460f7358b525073148310400f702870ca307b9ac598a4520e31052007b01418daf00e60e00f5e814f00740180280380580680b408809810c11c00e00d486c12c79e259262063e0d128285360089dec4c9020ae008b9e468d4c90128345b03904f905d158c10021306),
(0xab1266183c0f0066000780703c0e1e1cf3800,0x22622e22a1c620720b1c720c1c820822c12f00e40f40d56f004405409401802810c11c00e00d05024f25196e614124988a6adc72a5ca3b512310086392759a4580149300af4498d5994e4a1a7916205b0e943cb2540036c01120a417b84e7c8248b460809ee905b020c1100190a),
(0xbc1263181e0f0063004380721c0e301c73b80,0x41e3d83d43d640c44801e810c5815c01a81280300500900d021823801c0190cb7324051d25089b00450f7286721940930ab7242241071041af728af330899022b740114482619c434441068a4f7044373db0049110886f7222093601001409),
(0x53812d81ab01038083a0383841c700e1c73b80,0x11941ee6b16a4a0e6290620801ec04d818106bc8380255bc0397908a833c02d02100600a01201601e0430470038036a1ea01ccb2a4846b1ea048e5419a53c412520cc200e57196c6a1ea3a00c548ae6acc56822c92904398e0238ab6350a48dee0a62092e022998f4440a249a312dcf80221924c543cf1049aa20c497ba2082e4101140c),
(0x50e128e1a1c1380007a07b8003c1e1e3cf7800,0x11941ee6b16a4a0e6290620801ee048e183803d53c8a001d00600a00e01601a02d022026043047003803424af348076b1473010c935ca2a4641482b839e08a1257b240328ed3992b539ac048a45c01173c619094969912644ef2904f905d158c10011108)]

set_option maxRecDepth 9999 in
private def d18_17 : Ds := [
(0x87812871a0e11c0103b039c00e00e0e1c73b80,0x2903d71402501983800600a01201602d01e0220430470038030b970045451106a7c9700052238d608bdcd190450ac117b94228483214eb635c93200373d6a88242804a6439310349263a2082e4130ca2001108),
(0xa70128e1a1c1380007a07b8003c1e1e3cf7800,0xb7913077003a00c01401c02c03405a04404c08608e0070062041617b903490a792d808b5ca32c117b9a3388a112e052022373c29500a8931a679c827482f8ac6083a2082e42310e3001007),
(0x33012fe19e01070007b3800f03c1e1e3cf7800,0x1de01280300500700b00d011015021823fc1801c41ad47498a89362059c114494d324a464410185ee908c7049b14956f5088f905d160c10000e05),
(0x28e137e1a1c1380007a07b8003c1e1e3cf7800,0xb7916007207af4077003a00c01401c02c03405a04404c08608e00710653a1c9901466b08f748238022b1086462e207ba01428d13bd8d482473256a73580914648022b13dd20888f905d158c10001307),
(0x26611fe183c0f0066000780f03c1e1e3cf7800,0xc7913807af48a78f5806a00c01401c02c03c04c05c08608e0071067301859250b7286121e008bc4d71d004964b730ca531a74acd22bc04186426c40e7c12a348af4016d609cf904646c410001207),
(0x103c03c007f83fe080f80f81f07c3e3e7df0000,0x8047c08188a86c401a01e02202a02e03201200e00a00670300303b03f0880e1c227220a4846422b82303c2203c7182c8c295e0909c40c60310c8f0c220299cb62628048ed329285c152034ec31630191c0909e1001308),
(0x5e012fe1dc000f040787800f03c1e1e3cf7800,0xe5cd10f3e0c0180280380580680780980a810c11c00e20c641482c8ba0078e009322e79022418ed915515bd241b9ec88241808e85bd51034d228870011ee8864c001006),
(0x5f01271fce0000f63800780f1c0e0e03cf7800,0x4a307b9aa498a4620eb1882007c0201bdae00f5e122d00e5eb18f00c40a40180280380580680880980b810c11c00e20c055190f7096162121901c46356a399ee2c0126456322a296c9010080e0adac515064b1c082e4551d2662cb0039e93a0c853c8048d82584c75c58593a007906a7a620909a101150a),
(0x43c13fc18781e0000f80f81f07c3e3e7df0000,0x396bc0158a8f8300600a00e01201a01e02202a02e032043047003883424cb0494e69d842bdc380242885ab9018a4bd113960090a2e091e3001304),
(0x7815981d30023848391c10701c700e1c73b80,0x106867804200c01402402c03c08608ff06007106629e2082d446bd2c93dc01202718dee0b200926221a62013dd20c18531e2882e4d5104c8006e7c532095af9117051811000d07),
(0x67015b01d60000f438007a7003ce0e03cf7800,0x4a307b9ac5a928314e41882007c81a4861193dca4b16838c413148d003d804e070945ee62d4941c62098a46801ec01b0323c02d03503d8347848ac03953c02903100600a00e02501601a0220430470038030a5eb0208c1a84e634eb51925400c7544ac83a407a56a20241635c8435840482e5a9210412f41143288208b5e81b085134625848992200204105c9a81a441041af40cc2290221a1644c9b10103258c488b5e9190490c9105c5a2202285bda3484e62b9f20419150c8148a408222b031610),
(0x6e015e01dc000f040787800f03c1e1e3cf7800,0x84a2f73167315494348310400f700f10816c1a44a7c180300500700b00d00f013015021823801c0180aa425eb0998741cc92c9b15c1421b2040c9cf044c86a4af59c10518e982ded0218531c104c9aa2ad0d3996542a49801072acd2045b050d90045cf90881011009),
(0x84715381c700438503a1c2077000e0e1c73b80,0x72c79068a7007ad70033159f0600c01402402c03c04408608e00700686962672d470252d619072c48b02cc44164079e090358472d22404e5325e8801a492d6d2a4d1248f0435682260791a256a4e54496e344836400273e418a86a8804f748306212571a2091d6d00130b),
(0x81e15e01dc000f040787800f03c1e1e3cf7800,0x1ae00e62d2293e0c0180280380580680780980a810c11c00e00cc74c16f6810c2844c8022f70d2420dcf6401214428395269020a7ace85bd50034d22904f70e209060c001106),
(0x670147e1ce0000f6381c7b8f00000003cf7800,0xe6ca307b16a4a0e6290620801f4067018840118943bc01d00600a00e01601a02202602902e043047003883398b2039e96216533a2092d0c49c437c82d8a600229003a6456b8861892f502480b4853814b325e8638a75a99203dd130c897aa0068a41011208),
(0xf815b81c70020761c1038070e07070e073b80,0x9460f7358b525073148310400fc031c0ca307b9ac5a8c520c4141d2007d804e0d4f00c62e00f62c1e100e58f00b401802809404805807808810c11c00e20dc0635644950638a006be2a20ca15818f728c8224a7432405384b0a4430a5b2041115398b8824441526104103b5e8524667ba0c248115946a882097c82d108613b64a8a60802140a),
(0x33014f019e01070007b3800f03c1e1e3cf7800,0x7313077804a00c01401d15002c03404405408608ff060071063644047ba428046c8820e7905209ccb7aa0093625001103),
(0x103c0fc0007821e080f80f81f07c3e3e7df0000,0x6c400600a00e01204101a01e02202a02e03203b03f00370320de0742321142c5c50d51de67006414825782307358b4aa407a1c7001004),
(0xbc0143c18781e0000f80f81f07c3e3e7df0000,0x898015828f8300600a00e01201a01e02202a02e032043047003803424ed3494e5c58523dc388242805ac5a15203d30390ae78e0090a21001204),
(0x10700f80001fe07f83f83f87f1fcfefe0000000,0x4424104563e200300500700900b00d01101301701938180181d81f8c8111630382466b1e87024b54520888a309d6661083308a70c0128b5899222a0396f001205),
(0x60e140fff00038000783f87f1fcfefe0000000,0x4a307b9ac598a4520e31052007f81218e5183dcd62c620a50a398a4003f80904f28c1ee6b16941cc5228620801fa0480f88472c03d0397a083c03500600a00e01d01601a02202602e043047003883188d12c8277b8888820b7b02a1244f74412098672296f92190025b13101208ce22b9ef110e309a4588150049316bd88590e30984593dc0031408),
(0x80ff40ff8e01c0003f83f87f1fcfefe0000000,0x1d03df837207ac83c00600a00e01201601a02202602e0328030030430477040710ca8224cd64112045697a8a4048273086f709e028c2659d843101208ce22b9ea4c5720410c734832a0c103c47715cf19882904e0001408)]

set_option maxRecDepth 9999 in
private def d18_18 : Ds := [
(0xa0e140ff8e01c0000783f87f1fcfefe0000000,0x4a307b9ac598a4520e31052008102218e5183dcd62c620a50a398a4004041104f28c1ee6b16941cc5228620802000880f0117ac03988403d72083c03500600a00e01d01601a02202602e0430470038833101208ce22b9e411a20938e178ce61342f710a3008878983278c0e3980e7c8452346e110e309a458818b922008bd4d49067088c57ba40031508),
(0x67015f01ce0000f63800780f1c0e0e03cf7800,0x8ca0f7358b4a0e6290620a800fc00781c5601e81c81880300500701480b00d011013017021823801c419981715698a1e0081034bd4b2144a4ae406b04e0a1cc69d0b328a902d8e882455190720c29148116c1463b20b2c9cf044440410d7a869090625064d8a608011109),
(0x480f6071f0001c010391fa387007e7efc00000,0x9460f7358b518a920d0209c010404249ca307b9ac5a86209cc92910008181504d8e22a20a00340640f5cc2012241e712f3e0c0180280480580e407808810c11c00e00ca4904ca73c511b8050916a609a310d460c9cf240a309a055bdc20494f30c902c4321212d7b20091e2b4258f5c4126c0e571140904c268c0268dc12ac8c31e20835ec2a48810cab341cf0aa478022b7b0480a543881e2348b0218655088093dc102170e),
(0x900f4671c0e04075e021c3c001c0e7efc00000,0x6b88347ac03d0297a400d03953c01900600a01201601e02604304700388301586790491a828644077ba0a924a03048c6a44a198a09122e5a9a9080641256f330a48812531d6a6b8c55352b7489100c4579a006864b001408),
(0x4c316701f00000703c1fc1e001c0e0e1c73b80,0x12845ee5b1aa3992820c41280210085439460f7358b5250419cc2094010a04289ca307b9ac5a907314831052008482130e5183dcd62d441a5073082500420108a728c1ee6b16a4a0e62904118020e081538c24f7316d4a90521cc31040103028e0ca307b9ac5a928398a4188200828145463283dcd5b1273148a40c410040c0a1a204af51020e60379140f0913103002a07aa7805207200c01402403404408608e00700618022b7b0a32094502492339eb38620835ec48903425ee3b4925440429d2693a087a8e64c144900ae7b80852566611a572545048c83b485201ee8256661d2a015127b8ed3148082a4f719674aa20439f23b4c42b9ea8016691de72a09154132318e97a20a9122508170f),
(0x818f4671c0e04075e021fbc001c0e70e000000,0x5a06ae38f59068d70f48a7860801a03232000c01402402c03c04c08608e007006a4b9f2030a831d0f3c0120a86910c4859daf906003154d4add22440100c824ad0639404418e57052250c4579a00905ab001607),
(0x4b816581f0000380839e3a070e07070e073b80,0x4a307b9ac5a927314881882008302007d8e1cc22122d0036011e70cf20b00f50f1e400e401802808404805807810c11c00e00de24a861448f00044f70d878a60002dee23526414ef88064828c2285e11a8443c53001d2053dc240d612157163e4d800c83b9e09096a6a5f000c9149845081af7116a320a74380a3c84d4ac687006792962685e252461448f1020ee7824a68d624386d12d493c802185cf9220a8a46f0a052545303886173e408aa08011712),
(0x900f6071cc008c0203a1c3c00fc7e7efc00000,0x211939e85a8a4634620a4e6004181110f0945ee5a14c694893986208020c04a3100d80443c89079c72463403d0398ac01900600a01201601e026043047003803710cb2a4510b40c802497a86811df002d920a06710c45611ee584c07440b6c88a324ad882477208a324c51342f72c8300de6616009056229882748111b423105cf9118b818419006f730d02ac86138a190e2078966184b22400f1888190185818c592dc413471094c368a205924e021510),
(0x98076861cc008c000781e3c00fc7e7efc00000,0x230939e56a84162d0649c8300420111531849cf4b5420b16629068380212088998c24e7a5a83158b51c4120c01040405cc23273c6b2082c69907495400838202ae3283dcd4a98b1050720cc500424094331941ee6954c588241a4e830021004a0b8ca0f7346862c414a8e5310010702115c6507b9a943166290620a8e008201086d4e2250024065c900f60310f00e6231e700b401803805807809810c11c00e00ca36bdc75c4c9005702bc0438983089660488f2b1ce2916368626481e122c6c2c04703200925ea12027088652480f5c0c55c5ee00da6490a473c72598510ac12198a2705a46c4123b90649545589a1049e61b9f2011905a0470ba402362b519250820b1b08911de111163901ee819e222c6c2c83003c8130e4012e05208cf285721b8042c16330a2193c6409851049d028c867ba0b88642081516),
(0x94316831c600860103a039e07803e3e7df0000,0x11849cf2b4c91058b42883380214088538464e795683882c6994920c01080402bc6507b9a54998b1050a20ce008501144e128bdcb29d0c6882652483004200822e97001b009109051158072e4007a778f3000c01402a02403404408608e0070062081c48a90b30c807b94d118ac58c4b2064a7162f021ee635472988573daa5b044080430a9727b8b1200ce7b58b495042bdcc5a9a220404534257b98b900805bdcc120ad5014d7b98b49504185f2038442ad4d9022c71ca82244f7409252c251b240835e929887291cf5b0325340111624839f250c4a8906f7417208c4b7ba059062a041513),
(0x90e160e1d80098000780787f1fcfefe0000000,0x394008adc01c81e81881aa5e3d000300500700e80b00d011015021823801c01818e7b50751566648106bd6649d0d9022c724aa3acae78cc4148270384438c26916204a24d8022c5bd406bdcc51d2641482900617c0f13103228c4689e0e001509),
(0x3ff03ff07fc1ff0ff8ff9ff7fc00000000000,0x4a0f52507344a41882e6b16008600107e5183dcd62d4941cc520c410042c007fe04b00600c01401c02402c03403c04405405c06406c07408600608e522548188e1300811a0403acca2a0a71988290520021203),
(0xf801783f007c3e01f01f03e007c3e3e7df0000,0x9460f72d4941cc5690620b0011001c21ca307b58b510620b8e62a50008780611e5183d4943883105ac59cc5004380109f28c1ec5a928398ae6906208021a0005f01503d00600a00e01203901a01e02202602e03203604304700388308c4b291b17480d2b06b20a41700830b452015d16088d8b83201583041204),
(0x401f9e01403df000780780f03c1e01e3cf7800,0x12845cf6ace62a9286106208022402e219460f734831054943167314011201017ca1173daa188262916941d8008880388e5183dcd4a0ec3148b50c41004440045ef7007202300914800c01401c06202c03403c04c05405c08608e007006a4b1ab28a21781aa60d691483100c8150a4982dcc191905b6400a44d091631260c9016c535320446f2086d6064022e0a041307),
(0x60e1c70131c000f7c000780f03c1e1e3cf7800,0x46507b1683a92d31483105c008a81640e3092d8f41cc52292d1882e004540b0471941ec42567334a450c4170022c049239460f735283998522c620a8011800c91c6125b1ed50c414a0e6291c0088803c0e508b5cf62d2521cca18828004500164728c1ee6b1673292520c41400228009638ca0f62daa4a0e3104c5238011100471ca307b9a9430e65948310540089800d8c0740580680a403802801a0b22b00880980b810c11c00e00cc56396d440e10250c72de58a820315cc041415b4ee4b54041de60952863ce092d457314872e4049e26399d052e402a5872ada8901265392092d4e320ef61ccc52e4e824a84398f2c8075192a620ab9392689d8b320f1749504ad504312591e2609100e),
(0x4f01bc0107c187000780780f03c1e1e3cf7800,0x25183dcc5a928398a41882d004700660718494f290e66392858c41680226031239460f735883ad46290620a4011a00e81ca307b9ac5a928290e3104c008c80548e508b9eb53587324a41882800458028c71941ea638e62912858c416802260132384a2d425c522d4c398620bc0114008b1ca307b96a4a0e6694831058008b80318e5183dc73358b524a4188280045800ac728c1ee525ac41cc520c4158022a004e30258208148b003502d00600a00e01601a02202a0320430470038030292b43cae605ad332402ad27428e9581a641552619ac496403aa2b6b1450450133ce53ae0a449a6625ac520122bd2b3a12a32e0c915c7021e9639a15894c6a8eb881e6914c76a1905c8b1498e86262b9160d0a120c),
(0x13000cf0001fe07f83f83f87f1fcfefe0000000,0xf838840458308a07c402202602a01a01601200e00a00603270300303b03f00c47884aa224cb5362c702497a0a438466140128ad4d03e2c72249001404),
(0x5e014e1fe0000f03878078f03c1e01e3cf7800,0x4a307b9ac525041882b398a008d81803e2d00e60f22100f5e916f1e53e0c0180280380b40580680780980a810c11c00e20d2a1b0320116f72803611ee0ac4920c2a1480f5c527434107b245899078820c7c8ad32dcf9044302924011606)]

set_option maxRecDepth 9999 in
private def d18_19 : Ds := [
(0x3e01ce01203d0f00078780f03c1e01e3cf7800,0x25183dcd62d28398aa20c41004780ac4318492a7b58838c41718a4580234046238464b63943104c523da941c011102017c6507b52a620e3105c62916008d00588e128b94b60c413148f6a507004440205f28c1ee6b128398a458c4150023a00e238464c6b9673154943c8310401120001fc0244200881a81e80300500701680b00d00f013015021823801c01882460caa8a6007044b20c115498a4c84b011ac7b864138320457062d491824e789a42058010d524c1c41ae2a74801608830b0524c57051062506408ae09071209),
(0x80ff40ffe00078003f83f87f1fcfefe0000000,0x3d7307a083c02202602a01a01601200e00a0060328030030430474ad8f6c01154903104c07952441c83304e5138127aa009222f6ad89001204),
(0xa0e140ffb00138000783f87f1fcfefe0000000,0x1cb00d5e820f2213e0c0180280380580680880980f40b810c11c00e20c22344b273c67218a290467011ee531eb6c41044929531eb8022d920e4184c22c9ee022009362f5a989001306),
(0x60e15701e00000f3c023800f03c1e1e3cf7800,0x128c1ee6b167328a448c4140023e089233bc53c03982c01d23c81403d784f838a002900600a00e01601a0220260430470038037acca2c4f24c10853dcb61649881c5920c051d2d594ca6a60e5c9e70bd9004488124618022d790a230ca67414f925603a50a798eb915c0011708),
(0x880f5381e0004381e3903bc00e07070e073b80,0x106805ac58f2007a978f39051009139f0600c01402402c03c04408608e007006849c6a93e217094938d127b85108c32009e75a2095c00d7c883304ab0418f69824114c563db0049712212360a2051e4e001507),
(0x8c315b01e0002072fc03c0077800e0e1c73b80,0x23283d8e6ad494148730c41002d00d1831941ec735662914849c62080166068518ca0f7358a41cc522d23104011f03068c0801cc4c39a00abd00de40c01ebc201680300500900d011021823801c01a0ab72487919e0214095c8cf3a90871587048c922dc73151204569211eb2820809947535ec80045090684b9e69122b39430035f151c6613904894d25a40731c892c570749021b1ed80221928c749110044b2798e97ba089162403140d),
(0x5e018e1fe0000f03878078f03c1e01e3cf7800,0x128c1ee6b1694106209cc5500244066039460f7358a4ac8310507314012103103ca307b9ac525041882b398a009001803c0e5cd10f00f6211e53e0c0180280380b40580680780980a810c11c00e20c8b4c8031054e7a5436064022dee2b5f0030ca424e418542901eb8a4435c804505cf4a803611ee0ac497888b185524c403205c2925ea8ad076bd91048b030d6249020929cf03140a),
(0x1f0000f0001fe07f83f83f87f1fcfefe0000000,0x128c1cd62d4943c83104e62802482010f74a2d641eb525073148310401231007f80e822c184503e001101301500d00b00900700500301938180181d81f9ca390211110262460838c4609401880c31152441d6a6c59203d2e4106609ca280251021305),
(0xa0e180ffb00138000783f87f1fcfefe0000000,0x4a307b9a941ccc594831054009382058e5183dcd52507618ab20c41004981024f28c1ee6a9283b0c522c6208024a0810f01101d72c0357a0838884f8300600a00e01601a02202603d02e043047003883188d12c82723dcb8024d8a189728e404843305cf2b84438c26916204022d5bd815092111a25939e3390e4184c22c9ee029b17c0125a588031508),
(0x87815981e0002382e3883a3801c7070e073b80,0x46507b1cd518e958c412910005a818a0e128bd8d720c93ac620a8a4002cc0c10ed71108073049008e6867807af58f2000c01404202402c03c08608e00700606bdca624a821d097b81259c4a1814b3258f414e43a02c13dc302564801af8a826114437c50e925670a9ec80244418e50a5703c9e813865335ec80224928627b9313c0325886e7ae089262102140b),
(0x8f015701e0004701c780780f1c0e0e03cf7800,0xd7110807a072063008e6877805a00c01401c05202c03404404c08608e007006b049af61927414b0035f1584e23018f72daa324a81882923dd0549032054290229838e66bd900497128c898aa0e905e2001507),
(0x6600261e8fc0c0f678180700800001e3cf7800,0xa00602100e51424401601a01e02602902f033f8300358313c72091808b5678300b74506914a8848e68b960620b201a0a59d8e001004),
(0x900fa0718c018c0203a1c3c00fc7e7efc00000,0x25183dcd62cc55248340827004a011126032a7001b059158f38e48879009121f0600c01402402c03c07a04c08608e00700615b0a02092f38ca47b8110b567318a2685ee590600820613dcc59c66189e12ae44700622b08f72c260188288dae049e5185cf5c882340a3139eb612418010753d32045906adc6196049062201160b),
(0x9807a8618c018c000781e3c00fc7e7efc00000,0x11849ee434c41a5855082b380254088a39460f7358b41d4931483104012d0444cc6127b92d418aa62ce2090600940202e65183dcd62c415250731483004b0101571941ee6a5062a9841882b3802500809b0115b880401989472480c88c43c79c02d00600e01601e03d026043047003803005ae788ac59ccf0156660ce1688e08352f5110362c43900a6205ee32c8d1b9e1008a373e209144459801688ac31de958970005ee6124321a0f7143114867429e99022c835c4114310407230c861160b9062e05150c),
(0x9431a8318601860103a039e07803e3e7df0000,0x25183dcd62d452250730c41004ac118a32845ee6354b20d2839841280254088539460f7358b5106941cc2094012a04229ca307b9ac5a8c54a083104e00948201cd2e00360c22d20122100c4ef00e5c81e600d40180280540480680f408810c11c00e00ca41306d5380b781aa391e85b0a60146d0b16a239e4048657b9ab629c309052041712b84a58c25912001b84a0c8112c1620c8a373e2a82ca09288f7344c1b84b50c25912201b8b12416a0c8463a5e89022d830620bdd25c55028c448162a5864e04170e),
(0x81e18661300057355e0a1a8c10d180630001b0,0x128c1ee6b16a4a0e2098a418025c0806b6bc88c73c78c78411401d02102530c30402921400600e32c33001601903d04304700380333d875212428c041b8c863e4082944199cc7c8114082f8257201cad23150049067146028d243a90f618475bc2d2c930018af6024809043011808),
(0x17811d813b006f84e381c10701c70000073b80,0x1499460f7358b41cc520c41004bc02f0204a053f0682110833801b02115863880867800c01402402c04203c08608e0070069191811220778100330a95bce450c498b8320418f18932031e871c252364f5c146044a6221b20417150d310418f909c110e4e0a627821e52022a92d063b44e43d900482348d310418f9384101160b),
(0x4f000fe0983d8703c07c04000001e1e3cf7800,0x41e008b4a2c21e200300500700b00d01101681501981b801b01a5127ac0651dc5110ae08d6d53000111030ae2e82883848228b9a060c4c035d124241001105),
(0x718031f0931c338203983b3830381000073b80,0x4a307b9ac5a928398a41882009781c6065183dcd62d28398620948a004c00c30606a072338062d70808638b88a68032820a0800c01402402c04203c04e056006906d305842a1474808d0b0a6428e9014cf945a402989798922b620531220814b9451070cc493cad8a127514c9029916be44021607)]

set_option maxRecDepth 9999 in
private def d18_20 : Ds := [
(0x19c116c139806674fc0039182600e0e0003b80,0x944a307b98d52ce629062080260019c14c91183dcd62d4731483104013000b60c0839839a4483c200a816818814a1e012a5e45441614c7c18de1c21c80cc00300500900e80d021823801c01be00906232b482080ed33d481904101da67a923208203b4cf52468120a99018f3b8c449512031e771885722244c19203c437c82b882076b8a463e408262822130049c679ca119a276c9620288533cee4480c48da77ae2090542021d0d),
(0x81e18c6120305bc539ac0043630860630001b0,0x4a307b9ac5a92839062098a009882098d831af1e900c40448500840740b4c90c100a4450018cc0c300380f405806410c11c00e00c2263cee2c810520cd624a478d60599ac4148f1a40322229634b23404c7c4e1919c05082c7a9c5902274b48f1c8114416322e00920a93342c3c41251845710666960b6264801180a),
(0xf8133812f1d5f8103a1c0070e000000073b80,0x1725460d63dc941cc520c41004cc06702b54a307b9ac4a0e62906208026600f819460f7358b50c41399252200132001c9806816814c0800c818c4801afc18ce24824218e00300500900b00f011012821823801c01948979cc042e4d031801),
(0x4e1e8fe0603d8f0380780400000001e3cf7800,0xe9460f6b16a4a0e6290620802680ce019460d62d4941cc523c620b8013300711b4400891201c810fc181eaca2c200300500721200b00d00f01301501681981b801b01906a8244e90560021701),
(0x11e11c6136c05bc539806043630860630001b0,0x1123c60f7358b524c520c41004d4038c328c1ee6b16a4a0e41882628026c0126341e5183dca4adac314831040135008f0bc639a35c010b98012c52004c42014816c54456018b1208a7c191e18618210a00300700c80b021823801c018c887a62092e0d080ce2bd83508e34ca285c0a4334897c9ab800688a84b9002c715e65812a40d8d310a41820b934c92a0e2338af6482a001093ac6c215a6424105c866231a628961428ec900c51202b3c80a63832009ec82a27031d0d),
(0x633023f0a61c660303b3c180e0200001c73b80,0x4a307b9ac41cc520d6a1052009a810c4df000560e0e800d40c40e5c40f11213e0d2606800280180480680940880ac0bc00d40d820482e8a468818e48964a42d2f79cb121a405b543145c1821405b0a4338f20292b408205325048d11011706),
(0x1f011b3136605f85c38300071e000001c73b80,0xb54a307b9ac4a0e62906208026e01f010313a08844981a000d8184848903bc00a00601201a025022043047003883105527b208181c35441063e42704e5900c44456d48164514cc3a5a810c3272a20831e54b50761a44581280099251424189510418f1ba41011408),
(0x4ce00fe0983d9803387384000001e1e3cf7800,0x116350008ad0016a622c200300500700b00d01101501981b801b0194c9720eb7aa401110e08d6d53002090a302e0a8b8446818e8c82381070904517340c001205),
(0xe00be06103003006000a9aac14d5826b0361a0,0x4a307b9ac5a928398a41882009c0380552d1c41c210e16e1a410d1a214f1e21e40e81e90014035aa1c71cc0054065eb1ec00d40e40f410c11c00e00c6c6c9ca7a0c0219487918d90e200b92011deb6c8a75b620925c5089046c0cc9006e508ef8024b2a5a11256d91df02c42363600928c4720cf4100d6146e5040f3a5c5189ab0358333d0e5148079cc21956d0b88a43c6c6c8d0015277896d90620011d0e),
(0x610b6047c2303006000b62931b126c04d061a0,0x4a307b9ac5a928398a41882009c8184560522416e1a51a70035c70ad0086081c51491040cf1aa1cc00140640d40e410c11c00e00cc090dee485623992e88c9269c0b2a1ed139520b0027b5808852a314a87b94c04830124e68488f6ac71131b143e40504ac2a9c2902217a1647c8e389a0049cd0011e392e2913dca0c41229981129c53224d780453358a73c3102c1123dc961847531e82c811140203352e7904708ce47c92389960824d00446f22e47011812),
(0x61896161c3803006000b1a9c18d380660c19b0,0x8464f7358b52503208a1398013903015bc238800cc4c25a2dc40e01080eb423480de382006a9231615e00ab5439809e01a81c803021823801c0190609150f729ac63d120446522d406b0e51988853820819ed591231041133dab2a482582067b92313022325c15b64788184540a3882487a4103bdab5046220d0c6bdca048a15b6003bdc9308a41c8087b98d504477256d80246482277b5650a840194e4635e85392b6bcf1018520918a73e4089603231af728a80486c53d049022580c495b432044f0309617264081a27011c15),
(0xe089e061020c3006000b1a9c18d38c060c19b0,0x1011ec16e12f0085c418e18b1a404d0075a11c81aa0034064055eb1a91c100180f40d40e410c11c00e00d627c0c1938e0499c942da2784e06b92830c4f09c086c0b20102a10c2641c4b6c9d1030927290f81623035613b92f30c45728806b1e830c8a43c6c6c8b0024c27856d91e20001c0a),
(0x610b6161c24c3006000a9aac14d5880b0361a0,0x128c1ee6b16a4a0e6290620802740611589079c4bc00980888871089801912063853489469001569c5b04a871c00d00502172c6a44083bc03503904304700380359d2e148112c02e6acc128ce8100cc5388b1c50f021cf091a7308604340a748c1188822822192da941c297080d5a0a33b907308650824d321ee0358a1a4853a5c25b64188060204cc6a90f708e97056d91600080a311d0b6a5c5004c23a12e5b40c6bd062146e5118a73e4081a23229cf6b0c81c8093ada290221814455b4e84c82e0314f4124089a03012014),
(0xe141e0a1040c20c6000e623370060268cc61b0,0x7b050c78c63c2280290256a423472c01501d0190217a868468c00e03900603d0350430470038031024c6b941324aa63620904c2795271b88b6c412401ac4a9c2299e1039482b582305e71b8806aca97a0835b4ea448117a8c27858d916004a08e1adb23c0007a4c470d6d3a0833bd2a448116898a7064081a25001a0c),
(0xe023e01903803806000ec2271604e0e1d83180,0x14f14916e0c812f1a70064cd1c60015a20035aa0045a916c1c70055eb1a800e40f40d410c11c00e00c89721e7048ab6952879d6d912002356a3bd0e015275a1c99022481507524c4836408808d59de8195c9280eb6bd0123920798816b0435388943ceb6c8b10198272a4088e01328ec40a4d8022a331a24062380146634481c4300314678a4088e01001b0e),
(0xe00be0610b003806000d62530b0a626b0361a0,0xee2042251070e812a10d14d1a21a41a70014035a91e21c40054065e908e04f1cb1ec00e40f40d410c11c00e00d2b6c0124188f1a1275a8d06c8114a1f03124d580686c0d200ce9510a07a9c71358608dab0912e43cc03b04e548112c02a3a4482c1b2044475382c6c8b0019287916d90e2051d8d120b10c009411ab50e20819823bd52040312ac887264080e26001e0e),
(0xa521a4c134013c060006623303066464cc61b0,0x18a18b1c31cf14c20114912d22122720800448f08e00848d0074065a91a11a304d00d40a40f401803810c11c00e00c45340120bdca615ec189ae504c003c6a219013b9a06b8e550c2613daf11c28314125154e6b1e2904c0285ca131f2040c23024f634a1729721b08971e08888cc785ca916202246d5c810444ed504e2418a093ded704122904330c8b7a64082227001f0e)]

set_option maxRecDepth 9999 in
private def d18_21 : Ds := [
(0xa423a41903812586000ec2276004e0e1d83180,0x40420c39219025e44840a00299a18e006bd23523442d80089d41cc00abd63503dc01481a81e821823801c0184cf635ca102432a54b6a1e70488b4b0ee241f2044411c01233d8a701ae2894933c61009ac1b94f0a4c07a149195c40b40f310451854c681ab521e7491c572c486264f8022333e209302e688044a90f3b9ab29c89522408956d7312658a408be054a1e75b6448018e33c4b1c4300156d811c7025e87098f348110c06e619e2586238012b3bd12044902b0ce50a4088e01001d15),
(0xa489a46106013606000b1a9c00c38c660c19b0,0x16c04d1e400252a18b16f0065ec0075a41e100350908d1a10055a81ee00a40180d40f410c11c00e00c4b219c97c4300208a815d268c0c3a42a148106accb1312e0c8117c022041e9734e65910f802432b9ac181887b5c7228a23b8c14be4082c851c4127350a61d2f8024132d427802a114ee32dae5904c0c9f00442b13d2e3c0113184a5b42091d2f001b0e),
(0x245322a94c313306000f820f300061e2c65800,0x7887101347207847945b08888202242a82382bcf8362c4346886a08181b833c00d0190350430470038036a427215ca1980030d6d51c850a5f00442b121c660066635213a8a44964b680c33a907044c56ac684bd6f4b8d1048e542e2081d0c4bcae395c68a5f240d6160de480142939068816d7c8e92898d70e009054459d2f2b8c304504539a230e016004c72870048910a0d102de991e05001c10),
(0x265122a94c313306000f820f300061e2c75800,0xf08678b61030a29040268579050370d40770d0806a01a00c08608e00700692b5609206651ccd5c8ea400a44a0e0925ed595c66394f2443280c4e6224f12c100c5ee91e00889015b22093a03789618b8b03b1035c9ee78e01588ec045cf0a04b9322081de971a2092ca869487520660492e8824f81c4862c411a9d004991230910094e90e0100140f),
(0x2531940f42613186000bc2871810ec01c73b80,0x3a052d0897806a073149070e30f31f0600c01402403408608e0071067341f24b8b16ad2b23cb1048d03846f9311103942521ac900450906313e414440e530f0044897156d31d647962091a093a5c47c0123456733dab801c98906f4395104982098e4796209260b00130b),
(0x25999487423130c60009e2c30c18660c0319b0,0xf5e512a3e0d6c1a504d1c71c52081e910e001803805810c11c00e00d4793d0008d8410145424e3091ed32e4f8022428dcc72a287c8023840f6b02e51845380645b5c939905088f2031af4394e8820f92c46094070bd0a7344361923792209160b00130a),
(0x274126a14cc13c06000e623303006268cc61b0,0xb61040878570278c5867077806a471138468d08d19f0600c01c08608e00700641adaf90227821d00499133c4b0a4121a1ab51cc401cc44b56a4146e8816180c4463dd1049902bc4b0b96193c8c044705bc8c1c9c78222f8824b81d8470d90049d133c4b0ba0093e2410d8b00150b),
(0xa419a4c132012d86000ac2274004e4e1d83980,0x25183dcd62d4941cc520c41004ec14847128012e79008e48b70868a41109138a61130a28850978022f2803203ad40d4806ad0826805207a00c08608e007006363e009054e3080d298813a1497844e50d8f902066a96403d02384a52024952de869d4009c44331e3681e8194c43a92d1198f0b9521c4027b14e6982090c0a09047199ec695320216d892076a84409c66049ee0c80263e0688c23340127298d124a87ae4089e04011f0f),
(0x634162a14cc020c6000e623330006268cc61b0,0x38431c39831644e014a9200ab9600c80e914010b4211a39e34601280301a81c807021823801c019ded8a17271003035881242a315c2629c190206895682386f4c8f000825729e68824c03947305226b0a6005227298d795eb111878024e8b801489057998d0356a4148e49c7053cd193081188c5135890a8127107202de982227001a0d),
(0x256123c14b8126c6000b629340026184c361b0,0x579138478032970978053050268a6006aa18450d0901804200c01c08608e007006c13d4e80245886112c82b10dcf630b10410f909c13a4113496d2206b880ef90d84725f0005912ac43739e8802250892c7c4125c12e2306b8824f8258371045882087c82e6058f93951008b000160b),
(0x158125614b8126c60009629340126184c361b0,0x89881c02d13480403d88400600e043047f830038832a1ed728520b008508c13958d900a2331ae5481142e2092606791c37c412740ab124293c4045b643819d0049f162c29110d000dab92627000e08),
(0x258925614b812636000b1a9c401380660c19b0,0x14c12d12e06f22400f56c18b20420708d0af20304a1a41a900a54100d401810c11c00e00c2233ce34b40a5a90d64805390c31b1ae53d122900f4b04e0c06b045ee0c9644b220809320056d81a277c4105904c0b9224ada190227818a01988c6b94f43e2093a054916c5a44e0c9e689e0e8024f88d644b170049313bc4e0a62092e06789c100180e),
(0x25c125474b8126c6000b629340126184d061b0,0x25c2d801a814b5211440a28619615a09e4424467c1803007021823801c41bd64725921c410490271adb103cc12998d72a48101eb2306e9262082df03440960dc4639e82c8111402d518a092082184a1635d20444f43e202ae011b08e5a48e1c9e789a0f8024b88d84725d1049f0124ab62e009262770de400140d),
(0xe141e0a10c0c30c6000e623330060268cc61b0,0x5344b400901101501d01902168468c12422872c7b003903d00600e0350430470038033adb10486e4a082329c1636458008b548678012f899ac4142f5004e09526131b2045441a1ab51e40824c17a9c26c8ac01c8e4bc605a24d502054b44430c20689e1399454b949110239022d80443624b06c40a00170c),
(0x256123274a4d2536000a9aac4005880b0361b0,0x5045b04384bc53081c8848282340114300354b888c68c02100600e04304700388318081331af439441c9ec3450e540861b58e53d100152a935683880121a207a9d01c9895c8b101de27048c729f004871329a8382452086111c2a4c8116acac3440e53e4480dd00499133c8b1918e93d5100cd000160c),
(0x254723274a4d2536000a9aac4005880b1061b0,0x881aa1819e09625c25e014a9800cc4a41421c1de34611a40e010803007021823801c01b548298e2204601152a09d126ac00635ea71903290222992a448076844d900a64a0ea69d010292610cad00462298e84a8061848c6bd4e414499014b68507191ea74012345816a92041cc518890048d153d8e1b8d10410f20e4c00180d),
(0x253925274a4d2536000a9aac4015880b1301b0,0x20308f00440a7e0cef1c922112d14c0ab0ea10e226207001803810c11c00e00e0f91dcc48d6488d0f500c5635c4114120b5683a92c73d069022480c866346e5410f01c4089649505ab2014e1a1e5634c41a2403158a73569916203bc4e08c888024c698ae7c0127448962cca43580298430900508c4742da9508e84a96d904a070208794c922c6c199640410f53900184862b9ac53a0093e244b166001512)]

set_option maxRecDepth 9999 in
private def d18_22 : Ds := [
(0x2571250f4a1d2476000a3ab84017080e073b80,0x32c5805201a042a6006ae48750870779f0703916000c01402402c08608e00700695b640884e378948031b220cc22c52c92cee1402f4adb20446e104e50410f538863b169886401386f3a012635441142673d12040cb230a119d099022d589d0019f222ca960469508e88816d1a54b6c412088e543d4e6b24430167902291bc30119ca7a200915845a6203b86f140230c9220454742ce113c608a96d4b086594105390f001613),
(0xa489a461020d2636000b1a9c40138c060c19b0,0x63c4b47b80097240214340157a401969000d53001d1201287ac50402903503d0060430470038037312458e2093e024aa0092cc76854093d0d604a21a4c27856d91e2042a0590082604642824c6b90f50ca463d0e548111b54941ca2784c032d513a64f08041110c84aa208346a7140d63c874354941862784e049c4f0adb23400a685e229d009180d584ca4bce5111cd8159200de8001a10),
(0x250b25614a4d2536000a9aac4015880b0361a0,0x4a307b9ac5a928398a41882009e009456022240ea1c912d22514718b0ef1c822220400a5021a422614c10e00840d410c11c00e00c022902742d496a56d9020511dc17c0045c467625c6010a3635ca7a00d52507290430bdd24b08b1c4d049d6d148112c02e63d049022680d71009f02b8ec488a0904e85b52a11e404adb12c02019824635e87280509847425ab511cc43e4081a237c0127446b2258b88249815e271d30049710bc4e3ba2093e064916c011812),
(0x254b25474a4d2536000a9aac4015880b1061a0,0x350290ac62c4b4530f837243a843879c2a033c8908888140430470038035a58571e4f8022043dae51883605031102c6a812318626048a921a003424114c941d491403101dcb79527900ab6c4500814810cc5634813006d6102f43946400432058d7280a31d031102c6be0093a235b12430062231ae53d0f8008b88d2c3b9710493013cae3ba0093e235b124001410),
(0x23a114e14bc12c36000c1a3c400581830319b0,0x106897113115075904004203202264005246901825006a830a08d1802a03a00c01c08608e007006943ceb68a01701076ac124984a0907253a25831e60a0f00356a4984600d043b585729720b8498a1e78092a59e00686484c00d5c90f1382c229c6796438802081d2a5b5031044b525a0821e74adaf3c00814820408a14a96d79c483c81052c296ba209320678d64001a0f),
(0x247914b948f1233600091acc40198668c001b0,0x44a900a48e3e0da91c91a710d0ef22720d0ab14104a208005401803810c11c00e00d6f926208304e0be20805c262d093806f229cd615095c8d1041e17088c6c94e280e81ac4e9243033c1121d8d1a0b2538062b52a588811800a18487321ac2b4121a8a809c4439192035c51a90b80249899e2704c12c00d5a8434896d79a209060900170e),
(0x2345212b460d3306001a18bc2301880f0111a0,0x469129020c58549030a78b61150678a28032a30870d20d3857802a00a04206a08608e00700646150f71a4088c6e282287c9812118f419c590e007b9443b24b8022b729871c03103d40835663b12f12dca61e4f14430488a7305a8548070c00a7262b909f1338b01c98a23a2093e033916c00190b),
(0x2351232946313306001a60b320c0680cc441b0,0x62c53c8948a881843833c03513401969c2bc0216840150060430470038037b9423b2408ae0e784e25c9910400d5a0e61bd2a23d62530f2045d0089d2616008a1e10450f338a2531a0929061892123cd1040a150a4c335e42a1424840113a4c3451003d679014e4c0911be2093a0c588e100140c),
(0x258724a74b0d233600099acc401986080c61b0,0x44611e25a2c201489601a95e1942983921dc34611a40c410003007021823801c0184124a9a539902115063a5520b40f8812c8148b1b80111cc5425ab531c458e4f3c1117c4125c0ac3392f58e4e330104c4643c0087a9cd6118353a40822277c4127418922c60684622a0c74a9d00499143c8b1ae2093e05619c900160d),
(0x258b24a74b0d233600099acc401986080c61a0,0x350290ac1bc62c4b4f835307243b83282bc890818888820043047003803029a4088653990c729e78024440d71009f23312e2910f930f0538037b132711638022a69e400904828deb249c66020988022398a84b56a5358120872020e55b5e18804991868040f26048d7340a49d05208613a9ac0048219500684822a1273280513c2d59cca4b505188813aa40190f0021ea7358f8024e88d6c490ea414031102c6be2092e05619c9001414),
(0x149925994b312c36000c1a3c4007860c0319b0,0x4b872489403562c1288a08b450401169401d00600e016043047003883105106ae47482297a2017080b6c42952c113950d128853990c901a34c410405cd589ef8024e8b126595690b8527a20788c863950c6824a029ac41ca1208620ad4990227821d0049f1624cb2896d7a2008864900130c),
(0x9066901ecc0040f4783800f00ce671e3cc6000,0x40a1a009a018bd635c01eb061183ce21e00300700b00f013815801a41c54072d281c0878a812824eb7350f008e1198855b10e830f2028c92c5409352b811c38c0684814b3b5d18110b749a902a2d1b8909014b49d107ba4049945838ed44a25499508a4aa021676b9aa04a295c08e1c140945276b96800130d),
(0x229320e945c13c060006e32307008460881930,0x38a09a41245000cc54258014a4a00ea1201299c1d621e11c41000280881a821823801c01a48a2850081e4d6395210620819e93888a284cd9004a725f0048316081033d2e53101531af34009148203b569190c8514c12a8023b9ac48d062156d90227195ed5c80e2450c3400a7262290441882067c98e541e972a219090c00180d),
(0x278122e145c13c0600069b2c04c065830361b0,0x2d800e812804b1629e41415c01a89a21e19c3424103467c1803007021823801c01b08b93c715400e58992785c08a2090498d51103399617944e440f1024cd60243290ea7c40c0c06272c8333dac2262a701ee0904c8820b1ac4e905112bc10089f2596008a1cc23e433400e54483649ca89a007ae0093e287098100160d),
(0x24c923a145c13c060006e32306018460c819b0,0x1e122422900962814f18b06f20a14800a4ae10f1a100d406403401810c11c00e00c20634434bcce50dc77960092cc41bcee4400a2496a0198d7a4613888e43cb00447259d06228ad482435bcae440112486113e4c34550039f0049915384b089ca79a209320100160a),
(0x26c123a145c13c0600069b2c04c065830361b0,0x2d831600e808812b4200c81ac0229014c11a34615c29e4144467c1803007021823801c01ba2f905821c08b5c44c0c9c8815e80496d38522515cf0904c92e208114e6bcc08258312dae3c4122a02e6064f22c111c1c0895ed590231198d726009114313cae440115c82323e4c345500384b7c825802287106e9315133c1000180d),
(0x26c123a945c13c060006e32307010460cc19b0,0x18b00a5e300340d44d2040ce14f12c2282252211a10ae10f009401810c11c00e20c044adae404a61ae2090e0863dc420e4f2a1cd89d62539af326016006b048913b90f2844093209799ca331ae4c012128232bcee42e44881f1049d01b0815b1e672a2080642089f261a2a801cb20e4089dc57a1f0049915384b0898193cd15400e00160e)]

set_option maxRecDepth 9999 in
private def d18_23 : Ds := [
(0x26c323a945c13c060006e323070104608c19b0,0x44a01abc205e3c609a7c1b823863d401294c29015c29e1d600ea5811a444408021823801c01ba0033e412096c7c4087488c1896e12c31040af231cc249e258620801012a88979c4d22e408bcae1c10133d2e53242800e92186a2c9a8004cf6b049829c078e08702212096b438f100d8479407120255192e6858090a097a9c6602097994b0b8435824489dc879590044225a9c67ae2080c8c2bd0e740127c42412d81539ac102067a5820c8104bcce53a2093e0312d84001915),
(0x94c188f1c6002786038cc38001cc0c01c73b80,0x418018816bc200681e81280a95000300500900d011021823801c41886992191704103995202daf2b085049e452d07498624492c885c0838690458890a01395847b56a34801122495c1c3044434822c441d2088696220093a21001209),
(0x99078b19c0c038c62191e23010ce6e030001b0,0x22920c00450d1cd16e14f0453e0cc322720a0c1085001803805810c11c00e00de838d8b509210216d0a5ee2306022a4d1822833cae09da204186594c588e00939476b161488123bdc82991104081509a36aa408a0c42a4413c81059985718b2144101b88702ccf2a0e408c411156663a079014d902254989018443600e833cab00150e),
(0x8a0f380fc30030701c1e02c00e0700e1c73b80,0x3207a06316115093805ab21078f2006ad3800c01402402c03c08608e00700620be4068d895a961035ec49444194808ae0c499ee12d444b00d08de429e48641d10184f6ad4c4c823018a861e208124e001507),
(0x99814199cc0083026198183c3319860c0319b0,0x65cd00b60f1e300f5e504f2231e13e0c01803805807809810c11c00e00c41044f072d2f52926595c2885a020cc82b9913b403649af019043942058c4e7a50a3900c73da831ca33a08b18992039ed882457192450d50049315b4460aa20926061142d00140a),
(0x940f8a0fc30030761c0e02c00e0700e1c73b80,0x16e06d1a122b1470cf1e412720c001802804805807810c11c00e00c0673c89620a75808b73cec09446444123c0ce2b489049ed5050238dc53c90b81220301ec4ad4228483214f242e0e880c252d2c6be41181072c88d33a208190c3962093a0400120a),
(0x98998a87c0c03436461982302311886c0319b0,0x61842807ae59108c0906087805a928f50d7076914000c01c02c08608e00700662c9300446a234a689240835097106082d857b8e83bd6a0312410c2703dab62482185d0330b2434911b01273d63120e429a298024e521a01a0e44b0af32c496296d7c82701066595809220e01cc22bda450d2e80223434866154d4c8113984509a0091624521ae00150f),
(0x89998987cc00433466219b0030d8660c0c61b0,0x20500450e0c900f56d00b5e50cf22c003801805807809810c11c00e00c225c4126a0af329257198d1c1f13be4c580821850209506901ab8bd495c41028cc46c1322b98d1c48a334b20456a1242a802299346521806188ad7a42a5a6202aa01619cd8b4ae3492150a0a8018d88cae325cc52132044901aa00926257198d00130e),
(0x92999199c0c04c3586201b3030d0660c0c61b0,0x104807ad70b19058c28a7915076803af0800c01c02c08608e00700662bdc0830490a90f204623a96c0162081a417094d315ae12a40886034a14773e4c200eb4b5e811023018ae0c94d641311900a3c9884aded889c191566440c5936008a42a1362059608708c12c00a6c522305c288241820ad32cd0048b14894d71a2091602535c100120f),
(0x82999819c0c04c3586061b3030d0660c0c61b0,0x11c00cb9a1103d409e41045445801ebc200880300700b021823801c0198b10c012509cd1824a23dcb61d24181cf924ea5b0b1029b0608c1718b10c810635c26c02e148a7322247b96a3b24048cb1020d00a84e6b60041627309c1344102c9ac128228024189ca833450049b13982541a209160c1382a00130d),
(0x92618867c30070c419b060c030d8660c0c61b0,0xd7006a052e6896906047915007ab68023108f1805a03200c01c02c03c08608e007106f594660482912911040f21848e694c25052b63e406c06e248e942a246c8f004523521e05b14908ca4318a14894c93d600142913167339e67b96248645601b00487149d48220f26c4100904300170b),
(0x92998e19c0c04c358624183030d0660c0c61b0,0x23004276801203a47044007a022b6864892805af0827915106000c01c02c08608e0070069639f200caa3108c5b9e34a0075006b51dcf69109809d2684a78a0c62c9b0045c1609b029cc89444e0bc094102352d8760243539e6494834b2405b9ea3902d92e00895061112a900ee78d6c024440b166395ed8010589cc2704037a8eb6048848a00936272a0c100180f),
(0xa10f608f150038070009c08711c0e70e073b80,0xd48759078033160e78850073170d20e20c70f2000c01402402c08608e007006079c8870d81134221b5877c9c8038117ac26614e4314925be2e50203721a778a41600d10497072889294c97ae008aa44001507),
(0x2b801d80e3004381038838070e0700f1e73b80,0x128c1ee6b16a498a41a04138027c380134ca307b9ac5a90731483104013d1c00780cade25e006c583c8408360020a9829e25601ec5445c25a44821202280300500900b00f8118019c185f14820a288835c80879ca9328821a6215424f700207b06e8a550108698aa017ba40009ee0c1441c525322270496c690498806e7ca0a094c7820125918d021b09),
(0xe061e027150038070009609314c2658b0361b0,0x128c1ee6b16a4a0e62906208027e0e00b88c00953c4b468c02170c42888478c43c0156283a482001969c72c7b003503903d00600e04304700388330e4a2020d5b925106403bdc86b0287258d1140f39810725eb41143121d12864f381853bc2d6010e9080e4184c69ca1781e7115ac305c8131a879cb20b803345b004964524483bc2c6c8b100cd17c0124916a011c0c),
(0xe00be061150038070009609314c2658b0361a0,0x4a307b9ac5a928398a4188200a0038054025c422514818b18e22622414f0015a412d2020ee1e422210f00548e0e918a0034065a71cb1ec00d40e40f410c11c00e00ca87080d63ce60802e431a5189e738968616008ba416b10e280e293d07634490c4b0015c869de2905806bce610ca8005c0720c2634e50bd881442a3824f814418824c69de86b8077c8442982d72062304ef280277898d048a872187789458860009dec6804e28d026480743a01895883bc4a0c4b00288b7a64080e26012112),
(0x60a92299c1303807000b808f03c06e00cf5800,0xa38e30850c58940669028e6057913107036006a278d40042f0897801a04a00c08608e007006c4094193c901c54b449e6602098b48541c29700c3121d16b24020c2b331302c5ca93da3325c4288e101dab19885702491310e0c8112406f8824a8258642de858a20829890be20932015096800190b),
(0x13c01cc0e1805181438038874600e301e7bb80,0x25183dcd62d494106730825005087002669460f7358b524a441c620802823800f8ac5bc2b08b400d7908a853c810f8342452c8385308347300413a803d8b84308903a004500600a01201b01f003303804088bdc4194424465050c017b841191508b8087916c8a6403b4c51c1514082e049eb4b5ec900e5310201a5cf1291180861901ee82a280886d4440f829c2445ee18150904ad340e09308b48dee42a0290620021f0c)]

set_option maxRecDepth 9999 in
private def d18_24 : Ds := [
(0xe023e01909803807000ac0a701c4eb01d83180,0x878f1001266800a849028768b71110f6002a978e30e3802201af58032650d40e60850c5006a07207a08608e0070060720a3090cd63c201146e419ac78d067898d906201b1a2039040bcc95a9e7902058900e48ca40ada7781ab090a33b92f0390511023799ac419e2902238040d58ca40a5e7705027998d90203005c86b06533c4c321c2902238040f38ca40ada9705ac288cf438604198d148111c0207242428ced5bc6d620cf1482e014ef5392492da0001f13),
(0xe019e00f09803807000ac0a701c4eb01d83980,0x25183dcd62d4941cc520c410050c1c046f2866867110887801245002ae28f5801ad29060e39040f49030022f60650d40e60850c5006a07207a00c08608e007106c43a230c8027980d58ca40a5e770c023b1a1419ee119e7185c86b004041ea6acc939550048913b12b2812e53567091e5199e1131b2021c018881438cd63c85048ef5352e590a092daa7a5c75922e8024a3a4a1409e66364088ca77a9c92496d0098d33903905e001200f),
(0x60b96067c1c03807000a60b30cc66980cc01b0,0x43489863803d614428414f8362831c6a472c01178478c23c82083000600e043047003803431af2c4061482573580918821854081de54b088195ae402462086182d477c9312306a7c8710418b425eb40e208052c5106081e4a6adc900c8f3a16d49543011e7625cb2a98873cb10183212a0093e2462d0900180c),
(0x60c5602bc10c3807000b808f03c1ee030d5000,0x6904245b88944b488433c81062c2bc09c6a07300350150390430470038037a8926250b802270496d72426115f002d113114c485ac290e31024e1b10e214510bc0979e262c1ab0294f9312b41626804828b91200dac7c009644c45216f5a12c2c06a0450c6bc51048811bd899288b041117b1238022b229092c00b79e4a899f1049901a88b42d2779a209160a001410),
(0x60d160a9c1303807000b808f03c1ee00c75800,0x2060cf12d16e2250af1a81cc00e40d401810c11c00e00c4c4383204490189920050e892036202a149e38920c0446f720a1589f1049900a84b42a2093e0562d097c0124442a6244f42c500454c485f1049502a16c4bd891401150568540127c4cc5a12f509215a19004591049101bc4a0a2009322478941000f0e),
(0x60e160b9c1c03807000a60b30cc66980cc01b0,0x31401e80ea5a01a810adc1d421211e316350398008c424467c1803007021823801c418c0479d8972caa190f10492e5156f8824c809685050c1283279a2580c8089e4a6adc910640621d12c0c8105ac902258190f816201258a0bd681c0110a58a0b240121d02c4cf42e4a12590045ec4c942582088aa2093e0462d0900170d),
(0x60636059c0e03807000ac0a709c4eb09c03180,0xe10379028850c58179120c5007a969110b70848d38e39010d40e6006a07208608e007006d33900908a3205ae41c24148033304b33d03886007024c698651102f8004a884e85b16964947891e083e2012a035a12c7a172509208b20f5a24a3b131041eb41e208092c5296961e4f2c490540125c4af4b0e88024f885424b1310495023ce85b22093e035096800180f),
(0xe051e029010c3807000b808f03c1ee03075800,0x3d6012a8e1da3d421e35225a31c006808a1438e25039800e80a9c23963d800c81a81c81e803021823801c01a4cb6a8ef902054956d51df2044cc42c4a244107c988589438022f9006d63902291e102daa2bce333924720406b1e33040f390ab6a5ca3310278640892036204f0a8911c00c409e150e24801019004c6c47022cea7264089a05001d0d),
(0xe00be06115004c058021601334d2658b0361a0,0x25183dcd62d4941cc520c41005101c02a878a61131021129121011110c78468c48d5800ac50c70b4002a01ae10f20a78032d38e48f6007206a07a08608e00700603396a6a4a478c0e5b06f490cd5158d8824809dc21010c6b8ef290206a8a33056e23ded60c46095c801c520218d816213896c4062d9020f6a82428cc0938865352b74871001e7115c8684cc121c7634b20bc02449e763625805497add11b0d2211696aa4089a0301200f),
(0xe089e061160048358020e06038cc63860c19b0,0x18f12e1c920420714f22422616d00c58900340758a1e400644b04f0055a81cc1e100e40d40f401810c11c00e00cae5bc6a6a412219ac29c2e4004f4098d32cf20c40e7a5aa30d80914e1721e2049ac3014d4bd6e110252914d4add21c40b9022d820612086e5940f49c8d5114d4bd6e90ca0831678c829129020c808636078980d0b8453a1eb325520116e81623001e0e),
(0xa289a161180d660401a0e180070361e6cf0000,0x28419621c40e41244c4500089d6098016a5c01cb483543c8006bd800a81a81e803021823801c01a4126b1ea419c73216f514f1049a188d4492ca2740ea6352b448d00088a2adc3886002160088c4b7482272ca460e21800258004b744722056c228713c00249dcd60d12041e17288c1c4104884e5c82580c808896e90471010b0001a0d),
(0x8c81a86126014e058020980c2b0d8264c361b0,0x53023c0197b868401513403501178c01d00602d00e03d043047f830038831a1ec044ed30483231e871a27801ab8be40118a8088320392f8162a125aa0b971048a441dac88203918878810f6486d310d000dac91e28001408),
(0xa889a86126014e058020e00338cc63860c19b0,0x4b05a452c81089073c03900d70489853001581c7a801d13813c6905a003523478402d03d006043047003803740b22307148544282239396a6a42c7a010338ea11549791cb90e207824b73542204af0494d72c430954922dd2044702810f634e118966180872a9ae7a56c90522438f03442243cee341ac00d4e5912f916000898f44810344e641e20905a25b16d518872c803780a33114d72d2f7020463d211894e9020f88c2a1108972d52040b1184486b24089e06001d14),
(0xa051a029170144c58025800313c1e1ec075800,0x14b1631641071a804e00b40e40540640d40f401810c11fe0c00e00d502b10991a2b704838024c79da24adca2c011448c76c4920056340a286160b74927509877864089203440124c4c772d494396580226928223bd92040911a8d1040a85ba4900120a),
(0xa015a02b17014435802460301cc666630c40a0,0x14f00840240752702b00a5ea0ae00940440b40e40d40340f410c11fe0c00e20d248820352dd2426033a912245cb4a18772e4082a31430705ba4a3a5a219deb2c82402891021cb80e49285c77c403648ca1c0085ba299112b7490488143820700448992dca00150a),
(0xa055a02b17014435802460301cc666630440a0,0x14b0ae1c822520604b1c620212712c1c516222100e4ce1ea1a800440340d40f410c11c00e00c0d13ce3320ab0b4433bd65904804a86b7400c444800b8456b067799853bc2e148113040f395666b062309cd610b2041e9244101a96e920255bce314811680a40998d79dc211d8d32cb20c00a5b810192498a14b7492488203420700448992dca00190e),
(0xa851a829070144c58025800313c1e1ec075800,0x1d231e44a1d640c006808bd420e00aa9800cb503dc01a81681e803021823801c01bc12214c37354b5219249a20815c479d4d62c43080aa43d2e5c4d2001ac589e708dc40888f3b8700498e525e8902068948f39861589ac0102b634433be400358512c27191ee645f0049215092a72d12044d02882379dc49022c130ef0b8712400c0bce080dc2510223b592040911b941430b0045e9001611)]

set_option maxRecDepth 9999 in
private def d18_25 : Ds := [
(0xa9018c0f24614985802038603e1c00e1c73b80,0x1070b2036805a00c01402403408608ff06007106e549f10058248c869020c6c4a741511031a481e46189320be2b501c112a4e5c5e900cf0049116b0a431c856b20092226000d07),
(0xa9818c87243148c5802218302f16006f0319b0,0x24e29841a24641241c342010bca01e81681aac609a44200300700b021823801c4188279016e6a9e9231a94446581a4059d2f189016a90d1c88f800cb2986e9148c6c011139710482f51d2f7354091ca13096093d2d390430c08e444659192c7824b734263944208227929ae7a49004911694cc190c590d116c00c00160d),
(0x8d01a80f24614985802038601e1c00e1c73b80,0x4ab49168a6002a07ab2005a04200c01402403408608ff0600710605b84a6852343c437a42b7480d51cc57124c6c5104aa209382c1c0421b9696aa41880e543591040d2214e6931b041011001207),
(0xa901a80f24614985802038603e1c00e1c73b80,0x568a6077806a01a770b2002a03a05a07a00c01402403408608ff06007106721628349ac0404372d4d4c82f01cae6b08889a00139697c41208d4e548114898180e064a2276389229511041ac21e46001407),
(0xa981a887243148c5802218302f16006f0319b0,0xa58860e78448e2805af2803204305067006a07aa60022b1910800c01c02c08608e007106f7354091ca13084e5c4e193d4049192444104986513d2d72cf20a80b4b54091c61208a6238726222d8160023228519c31a22d800892b0c3444106b086916054a2261b892610c590d116c00c00180b),
(0xa8318c0f25814385802038c03e1300e1c73b80,0x14c00b56600f5a71e800d6091a120d20e3e0c01802804810c11c00e20c6e5a5f104822538117a5023a981539697c4030c843525e272e41882083b592238d1291b239410599e8619c58820a424ec3c928338b12408082cef320ae6b0f271909240b11852f1397104948331a7802249154e5c811784491886e929717a40100130e),
(0xa8398c27258142c5802098c03b118264d301b0,0x49c71c73c49471402d03d0115987a069c53003568482483483800600e0430470038037adaa2c80410c2068c440bcc542d87938c848e048998d8912801c7061e49419c389201125ea72e458800508c4a6a5ee59cc86b24080e242816e0bd23135450824b7352253c60231ae33d053b20091e244a1c600170c),
(0xa831a80f25814385802038c03e1300e1c73b80,0x10e00b40d5ee1692262283e0c01802804810c11c00e20c697b971028520a5d10c80238d8a004441a9a95b9e9548117058380885041b23ad0f31d9002125891c681e49419c48958c424b1041c751989448ea33a008a0ef3020d611c50b972045e91a84a08d82045ee5a4497b97100d520b20091e2572126000f0e),
(0xa839a827258142c5802098c03b118264d301b0,0x29601291839e21c24a24e38a7c1a983902cc21e2d21dc34e008c14003007021823801c01a5d22c4023a9810a9a97b962020ac88147804c9438e84c9867022481060836472a1e683249419c488ce55b9a978a41501a09216f3148219d9224410499c83820d6150e1a4825b9e96aa4128187938c8492238142092dcd4894f640067446a3a50c71a4752131040f004991239093140b705e9189aa001811),
(0x8c21a81925814385802038c03a1300e1c73980,0x29845a21e34e09a342008acc2d201a80a81681e803021823fc1801c41b0f24a0ce244b01896e0bd320354f5888128e4d500419012e5c1511844e5a5aa90e2039200634b23450c8024789526720414bdd2045501990d6120091e25001309),
(0xa823a81925814385802038c03e1300e1c73180,0x43c82872032c5301344986885a469c7b802d03503d0430470038036440e3c0485192102d027354f48e29449ca38d828322033a04521271adcd4bc520a80008ca25352b73d6d510451c8017b20033a2549d48619c48022a424ec71a47520104c58849620838ca3a60013221338ea625123a8ce8820c88247811c8498f0049912b8c943a0092621628e2001210),
(0xe00f604f05804c058006c31809c0e4e1d83b80,0x6a04b83b46907a07105a062831c0397ac0357b032479083c03d00600a0120430470038037b80c6c825190436364072c2678907248ab4822d8082b701ac40de603cc41882b6b1c35ba4033da20b0854c8ef8810a8148979e008a24a001808),
(0xe019604f05804c058006c31809c0e4e1d83980,0xe28c48c50d28f28768b78e50d40f40639079058f50022e48f6006a07207a00c08608e00710620adc06b1037980e5a8411b5e6601c81958d4854f119f104823635683bd30891659280a6a50e3848f295077a6008924a2a8ef4c012444905448979d889144c6b9e61c82b00dac719e29056012ccf0b1b21c408525e780224914467c4619356e616009122f3a12a00190f),
(0xbc026c0b18031860c04380721c0e301e7bb80,0x72c8308a88107a88b04bc5c06a87304240418b403d8b842c8903a004500600a01201b01f003303141b20bdc0444642a64a81c0c7ac028a02d83dca1b164915c9818070a22973c436c00a49c067b2446948a3c4c092ca960a287b860941a1001a08),
(0xe019e00f05804c058006c31809c0e4e1d83980,0x6246947145a06288848188307945bc72800d6a071831c82c6980117247b003503903d0060430470038831056e035881bcc74192b244126c12a31d848824e80dac719e2905600816a1386d799895190c244107498e88e4032849081e6205ac10d6e588710482d33d835b80d6064233d2a315848ba40814e96aa40822242020f3b90929942599e163643881054bcf204151208cf88c326adcc001c10),
(0xe023e01905804c058006c31809c0e4e1d83180,0x1e200c4025670ce0ed18a0015890066220035a81ca14f10b0c71e80045a60055c91ec00d40e40f410c11c00e00c0f30c2d6144e5808a6a5e7621c5608ce5c8101c42033c4372c8c68566408e3836209010e590ef4b5454a8c76162093a006a82428cef4380f4b541238ac435e7720659016473d2d50492030ab331a238e21801865b8490c47002ccc68a4088e01001e0e),
(0xe00f601f05604305800783c003c0e1e1cf3800,0xd40b30d28c50d3807a428f50e49078b28c48d30e5115916006a07200c01408608e007006072d2f231a2184e85492d880ae3002e589e4535831b5845b8520bc0531e485a9b10412a8022e2c90c38dac0088f5864e001807),
(0xe109601f05604305800783c003c0e161cf3800,0x18a0870034851a70891c70025e61ea22120f00760b20c1a51c91a61ca00840440f40d40e401810c11c00e20d472b8d204510496408362821967496289020451cc952227615d20410a3020e2bcf24a147925e574006395d00494d4112c7447201142484227186b6b0047802323dcb6354212dd10488f08d846c472008eb28500810ce2bd2a3802e589e453583038c1411e919daa3be284c810718620c8047b56e609647858d90e20001d12)]

set_option maxRecDepth 9999 in
private def d18_26 : Ds := [
(0xe103609905604305800783c003c0e1c0cf3800,0x4441482cc31429c19e15a004aca3124464024042481962581123cc002a9e394006b9234a3d434c00881e81a81c821823801c01a0ce2a9a9901e71b5870b96f20800338aa6a5e819c011206d611eb71c11425aa1988503c88184e26adc06b10223d611b92a2b8d2044f0418aa6a64081e28395c60450448d4b1c1ac23e4288562091f1049901898478e008864b00220d),
(0xe109609905604305800783c003c0e160cf3800,0x29070433c5b46385946245980096282ac4b021449053c79832c53000d69472402169872801d01103d0350390060430470038031316e0bc921c000188e1411ed6386e5a08f3b0016a54481d85049d163e20839720a84b240116b0a19096f8820d618520b04b7064088e04002208),
(0xd409283905614305800783c002c0e1e1cf1800,0xcf10f00440c5c812c08e1e80890cb0e40035e61c71ed00a40e40f6013e0c01810c11c00e00dc0811e9129880b81023c615090c4aa20338b0448e54b55101c865a0f1040b23110d4a90969de570206290c38824969d6853520815e671daf88e400a1661304a5b8239020f5882c691f11c80d045e4308eb285282b8d0044f25044f231cb8024300190e),
(0xd00b2ca158c153040636000340d98668cc61a0,0x650560958168778f49121030a71111041f0608608e007006d88105928474ad408b96d214e64201172c6469d2a6020973cc408c4d8824b2a0c74a9c37a812404ec22c1131d492150d7c0126392408c4f090434ba4c801ec404821c012732002044333d2e5b485418f10494f8010c0912313960891a5418e9515ac5862011a4921e00429f1748664b1a188202915041add1040f252446796009062c001013),
(0x1cc02c309e000780f00cc00781e0e0e1c73b80,0x35e42081a416d1861c816c16e1e622800f41041140180280480680880ac0bc00d40c887aca9300f19004e7860d8b103399605408c4492373c31601b0908c74c90c281705212a02e2771644001706),
(0xe00f610f0a6011870003c18741cc0c01c73b80,0x35cb1041eb00850a20f18b00d62c1a41241c622900e401802804806810c11c00e00c85348e85b5408810f20c2d72582290d23a5608b607316447c5ab0404e4846f4480c690b0045ab49a47001706),
(0x1c1803060103c70c207b8603030f8778f031800,0x22a7808aa80042f80062670072e2910828801200c01c02c03c04e0560069068641ab73c470808a048692c0cb898a9728121bc8d089033c612031648c0cb2a823024500c80b7110338e3022e4050921038881b2050984a491a37c6458186b89c9012829001837c5c50b44600150b),
(0x2c5125294a311b0401b181c45000606cc441b0,0x25e45015e44a19e24c00c99001695221811c00a814808803021823801c01b1c911c327c011392204b910648684a8e61b640290c05bd49134242be0571a2b48a410186b410ac6a54f8022111ccc5b991049f011c29709c662e2083e41001409),
(0xd00f20f94ac11e0401bc007c13038180c31980,0x3285148907a40256ac2b861800949c3a07283bc4041208300060430470038030a5c80414c5bc420ba4080d6f530ad048d11a0ea229038812513426089f20406b7258943600884cb3a9a54c904500c78ad226862082a48402216996549d40431a351c460942e43d4c594408214168a2082e4900150c),
(0xd0e123874a3118c4183061c350c606030319b0,0x5b821403d5380197045bc6ac42830c03983048c00600e0160430470038032996c040e470de60414c591e3714a681d6090dc479c409058d7a1c9314127c0e372d845a0cd802438a8646c0112a169518ae9020753d6c020cd2a54c21c6039043634c82a4a64b81038de4610666962082a4b00140c),
(0x239951874a3110c4183061c350c6060c0319b0,0x13472c4b05b468401179c0396148247284bc00600e0160430470038032c41073d413316e7c8f1004cc5888082169515a618da642d2a8024449e4c6804408d0a5a200334a470c223c4127258d799ea92d90714115c0111a9e42b4c0610437a0a931c204b8e87b583128c37122082e4500130c),
(0xde01281f430d03c5800780f003c1e183031800,0x11821c01a8983823c641801488e10a00700300b00f013021823801c01bd66715801a48a3154d4c4103c9095024f82cce2b1a023867598450b6209144640ce408971049ac23860489e152cec439e92386a61566020ca6a62081e45001309),
(0xa40f144f02e12584c022c2276004e0e9c03b80,0x670668f58640f38c40f48620e59f06a2106907107800c01402408608e0070065226486c4075c12e3c96c83d00888017998d429c3005e41994e131a7592457c5b00244f331ae54823010a792cd0021b1001507),
(0xa4a1146702b124c4c022623360066268c061b0,0x618e30072e58e28668d08f59109079070d5806b06803aa18c40f4805207a00c01c08608e007106943c720418772caa734cf1482c0014b09ccf2146d115ca634d20bc022b1e66ba415008343530044f25a2208264372d8440dc7882065b122619e172a458806b4c90d88087810f1025a890e0b001a0b),
(0x940f244f02e12584c022c2276004e0e9c03b80,0x670c48f58d78f38c40f48620e59f06a2116917107800c01402408608e00700642a2496c0075c52e3c96c8be00408017998d429c3005e41994e131ab392457c4106a44f331ae548230148b91cd0045a8001507),
(0x940f604f02e02584c022c2276004e0e9c03b80,0x1e91471eb0c420f00a5c91a71441e718822e1af1891a422d00d401802804810c11c00e00c2f31c606b04e51d64915f16c0090094e099ed6106429e4b340116a04f3046e53012690a8925b001d71001806),
(0xa40f604f02e02584c022c2276004e0e9c03b80,0x1eb14c1cb1a71441881e900f4c414700e5c822e20f1891a422c00d401802804810c11c00e00c854022d499723a56c838f2021f113cc11b94c049a48022792ca852402538267b5841a8cd60241208a31002f339486b0688820991d8572ceb83620920a92086f329c19358000190a),
(0xa4a1606702b024c4c022623360066268c061b0,0x1d0396186014b563d619031041e41428644241800ebd239034601e81c81a803007021823801c41958d7b942904c03024e535832904e7c4b203162484e08352a5b08f1b1ca88241299e232a259002460c498022b90de8390eb525b00488f18986785ca91620444124996e2306233cac6814193870044f24112a5a1323c41062dc4001a0d)]

set_option maxRecDepth 9999 in
private def d18_27 : Ds := [
(0x2459940f02e12584c022c2276004e0e9c03980,0x891cb1e71ab14718920d14500a5e920e1eb0c81ed22520600f6213e0c01810c11c00e20ca73448b93500805e68824c6b8622350a598f22c0026394179a43881c0899e81242b624ee2441062de80894e6b066049e53a1a98022492d70435322c48e3894e0b1a393cc03c012245a92a16971e4b640087c4226480d73cca19491025a891e0b00180e),
(0xa461a41f270133046021820f3001e1e3cf7800,0x5b40310390295b85bc0358a48ac5307b8f8300600a00e01601e0430470038830888a1a5ec6c4083c9c95b0d12c0645384f6482d00c8e90551031e2189920be20229c463dca8806190910048f13392c58c8c789ca90620001508),
(0xa521a4c124313c040626023303066464cc61b0,0x268b68951008969139040c48b78042d08e5806af71108a6005207a00c01c08608e007006d0496a7a44831caf635ca1482604223110325b92c7b5c8329622840050901394cf6346b61e008b921201e2385062a9cd732268024408c4c340b1008811b8839316972227810727256c3c1117b42811ca60494e105ec9020589890048714316e4b20093a251848200180f),
(0xd019604f098070050c26002701db04e1d83980,0x1a81e122112b1ab20c1e51851c812f1c51e820920f0ca1eb1c70045ed00d40c40e40f401810c11c00e20d50044b2431643ad0a79e0089644008cb1bc2e6b1252224b61df00296a79e112490928d8d008cf925c1089b20306f3392b3bd44882458206e4b4cf1482c0182d6092e90e2003cec40cab235c5429e78024b890620c8067b1ae4ae009122f520e5001c0e),
(0x940f248f93012384c021c2076008e0ee073b80,0x758370c38d58c4007a032f49078650a20c4916800c01402402c08608e0070060094443bd0a5b423634477b8125222082e44714e62822f4352b21cc55a2496c006245288960092cce2044c901ae79d43501e70b58511065222496c171019282c88e3022b814c9041a88924b00150b),
(0xe00fd00f098070050c26002701db04e1d83b80,0x69c7207ac6a06107a031c7108a44a86ac6280358340397a432879089803d00600a0120430470038031b1a033c324b84b416446a9e7040021a9ac0b8cf4818d219e11892e131ae48c267c80880227929a5590a4448ec8022e50de61392c901a1001b08),
(0xe121d027098070050626003304d98464cc61b0,0x30621418e11c3d638634e00ac4219440c010bc641a2543d2356018b1401a81c81e803007021823801c41998d89432025c23c0114486b2354321e28641ca048226c4ac938cf480ef539630a1a45c0113c86853488041e772cc36900f3b101235cb1a01072de76912342dd2041e71b481309c9636259006753972044904092e099ec901a5001c0d),
(0xd023d019098070050c26002701db04e1d83180,0x6a03b881453069c0250196ac88800d5bc31c4ac7a08080117200056b80157a47183287b403503103903d043047003803015ac4102772de1634ce48de22800e5b10329ded2454d242484acc70392413586185e83adca90225810cd4b8471c4300008d620a35b8ef0b1a5119e970c0d320470c5d20400f3b101234ab72d0a79e4081624199e2039240b1a64898d9022180da712cc89022e809c9699e390580002010),
(0xe103d019098070050c26002701db04c1d83980,0x5303383b43b84bc8088140095b46ac88c0257148044a800500d69c7943982b07a47ac62803503103903d043047003803829a5945063a5655b2044440a7c8056b10409deb701ac30dc97888129d4e5c81124101635207990270c0e5b10329ded2114e5822861cc560ca120811749ec0442a798822a523800cc6c851088c16362090e0900200c),
(0xd019e00f098070050c26002701db04e1d83980,0x6a08946ac32879400d71469c6144a87203b88847a031c8188307a47ac01162803503103903d006043047003883540112c90c590e208cef33920634226c80c1bcce4c54d2ca074acc803cec4048b734a02358828d6e3bc808214f3b0a95948b921877a8102a0ef54811241645396081d883146f309c96480d0aa008924b2a1870396c40cad79c824858d900c38bce48ba009290b2982d6092e90e20001e10),
(0x861f461fa0c10c0187987bf0000001e3cf7800,0x22b1cc14700a5c51e722e109001802803805807809810c11c00e00cc5448ee8298089d05919f103550080871894e7ad237b94222641580cc4c011414ee69d096aa0079a45001206),
(0x83c141cfa061300073873b7821c0e300003b80,0x128c1ee6b16a4a0c520c4138028a084c37a85b471002103901583c7b403d39002529800600a01201d01a0430470038831acd10482f121c9516447b00d3c0855452e801869086e7856692220540114c88f634a032c833850e788475b8664482f01cc57910a925c0480cc3b54f220aa69a20815247b04e7c4120a167190aa8a64c3c0cd01150c),
(0x44e14361ac0100c079879b3c20c861830001b0,0x6380217305b47940098a482803d23c0118048840252140297b433c30c03900600e0190160430470038033acb0049ee120204bdc3521a6214ce7a907488a100d8f935305101109d6513dd04480243dc1596478800a7b8693b4c42907263d51334b0718490a91229c011024f719653a1e121c62044d02906d332408aa09001c0c),
(0x80794319ac0106004f84fb6c24c26c04c30000,0xd58b60c70d78042072013138779140718e60f69051109028439008a7045007a00c02201c08608e007006a60e00899cd49c0e1ac8c2a8291014f71925690e3025ee3a90d2186473d25418430808f7190548861008b122dee806487206b244b20a4475348c90209899688004e7c4b2084b1009ee8224b001c0b),
(0xa40ba461930122c4c0216213600a626b0361a0,0x9460f7358b525073148310401460520aa5c2dc3101d0014c0800ec44018b142da25e4483121d640428840234e3d801a81e821823801c01b98b2c0114092742d86848874ba230492d7ac2651110011d119d6c494ef73582504c071d224062b8018d79c81308a09290b649c43a620811287ae4080e266bce3118325140849c71041cb611c7496008a04b6222023a06624eb731724092081e2e3a64812d9004590049d10a0e912620922067118b011a11),
(0xd007203f0ac060c5302c001300c3e1e7cf0000,0x1c90aa1491c82271ab1cd0a80055a900c5860a61871a822d20f08a00a40b48b3e0e2300e401803810c11c00e20cf0044d25b94c4a60089e4a721eb0b1aa7948e1880943e2e5c9b001cc84c8e583a2052daa7c41249103340123c5ca42d263a6486440a7404c6948e1c82f020eb929d14c006001e0a),
(0xd089203f0ac06035302c001c0303e1e6cf0000,0x16616122420c1a90ae18620f1e91ab04a1eb1cd00740540d40c40f40e401810c11c00e20c0d30d0f2adc922d523c41012029191e5634520b8065396788248825455b22092026135f11c802485646024f29c8a71860189c16b1e5590c78816e549304348b188af88640340123c5cb4a9031382c690af900208bcab219aa1192b72a008a24700180e)]

set_option maxRecDepth 9999 in
private def d18_28 : Ds := [
(0xd007221f0f0060c51826010300c601e3cf7800,0x3ca44a01ec1e45a30a012a4e010816b4e11401a81cc4600300700b00f021823801c418443901c4635e9602497b885098468022591dea620497b58470c32020e6915b072c11340123c5ca2ad026342470de09255104172290e341d0b929d1018b0001709),
(0xd08961290ac06035302c001c0303e166cf0000,0x7105304b83145b44bc8906187a412c33001d00900d7ac0354b481003d6286ac031015039006043047003803102057a88b61c2b929f16c121409500496c488c13aa408162c30502235832bc520b80b8024a89c291186463cad1482e028c2485102c40b5a44609e2053e0d289c141243880445b1b0049f10888a6b22080645001d0c),
(0xd09161290ac06035302c001c0303e165cf0000,0x12d12e20404b1eb00240c5ab00d40540f40e401810c11c00e00d6a89e40804c24bd82704e39120000c4e0b58f2ac8e049ac410e530da5138282447200870005ac93e243a9cb04104331220bca488203934208358b219ea12e0092a270a446088e57a88b640011246b2bd4d880221bcb004592204446b22090e0500110e),
(0x8a0f450fa061060303b03880400f0f01c73b80,0x7b451453c59003983c7987104b05184b48a859882c02d00600a01201a043047003803100285b9e51a9266a987812457c46f72c4954828009ee3216a4846031c922bd8b6aa0429e467416c0446a481ee1203259a209120a61da5001708),
(0x8c0f450fa061060303b03980400f0f01c73b80,0x7a05b873051083c71079843043482c51882402900600a01201a0430470038036c5e5930e9322021b9687aa41480065356c204a2398e4915ec5b550100647b9690a14429e467416c0444f7292b44823018ec9357104085001508),
(0x8c614527a031060309b09980400d8d84c361b0,0x41e016c4244e008a8e38641221a41600ca862182dc01e814803007021823801c4180ee78cc16288b218720414c5b4e142e4a4b802794646acee33011515ee9292b009013987223d8a82da542c0a489e19396a1bc853b8d20006f718856acea20dab640123c4c27b9495a24128090048d15b46c390d10356c91e0300160d),
(0xd00f221f016053051826000f43d801e1cf3800,0x3d23d43903cc35031424c35635e30c7c1b9424a3d0018b4e30a10e3d645a41c41e01e803005021823801c0199e58024862d2a428af3c0125c4c103c826b1c940c011adc9111ec680433bc816352e10d2e6b0040c9eb41a4a6c1e70446d605e4138124a8cb9219179410001d09),
(0xd409221f016053051826000f42d801e1cf3800,0x1108930d4004a06a928979060f40d58c30e40f30429071078f58e38f6805206207207a00c08608e0071066796009218b4a8a692e008a90c3882088e4d725840b5e40446b121283bcaa8024672ca6922008b16a3a20089e4672d45315e7540124316d74472005023906d6248f1482e025911c804308a11392023d921b42831de58022a92c4c68469711f20196591df104148001c0f),
(0x80b94619b8010c009e09e1330cd80668c001b0,0x18e1af20508620b22616e2282292061cc10f00e5ed00f404401803810c11c00e00c0b7b8ea2a06d2014f7216938da433dd0048a4124253260093dc1208a0188814bdc73216c2364089e0a126000b9f1348a900c440994573db00499138961431624055073411644126c1414096d409613c5f0030417b8b10493031930009cf9162100160e),
(0xd00fa20f016053051826000f43d801e1cf3800,0x38e3d43903cc35031424c35610a30c7c1b9424a3d0018b4e30a10e3d645a41c44801e803005021823801c01886f2358970241520d25b8af3820103c826b1c940c011adc9111ec680433bc816352e10d2e6b0040c9e85aa466c1e70446c6808f0c84e4a8cb9219179410001d09),
(0xd409a20f016053051826000f42d801e1cf3800,0x12930d40958438f3001a928d38e40c30f59021109061070f40c28e3805206207206a04a07a00c08608e00710616bc8088d624254579cd00311258dc023e41535823401154965430e83be00919cb6a80e3094d61c6879a008964851d8b00c4a0bc8d625c833a2a5c81079d2c88e402184508dc90b1a223e40418af3c8105c5427240f20583935ae88e400a047224416348f88e40001e0f),
(0xd403aa09016053051826000b439801e1cf3800,0x10e1da1dc21c004a4c21a30c35021e10a446390008802c0430a1c838e3cc006c4424a3d034e01281a81881c81e821823801c01bc124b96150d0d7b5880adc30254059d88795a67286f2382c6c8490201231de56a9cb302482bce9531610492e78d426350792e008a8ce2ac11515e749868031aa191e20a5c37242c6888f90069011f10984b6a0c579e4082e2a209ac1c0127442d23e2012c23724821b93004991088310118d90e09002211),
(0xd409aa09016053051826000b42d801e1cf3800,0xc48960052e38768771008428072012438c28648868878d40930720660870f3001af40928d3910805a06a04a07a00c08608e007006208d097018f234c08a8af3a5614002b135c938d0f402463bcae5b5440ba2c4c072008c0920af3b1695242b6344088e4f088667258d011ed0adc910e2023c6c6a5e41482e011b04c811385c2031aa13c811a5c641de59022a82c8c8ba40824450b9847894190e0000230f),
(0xe00f124f01e051850c26002749d804e1c03b80,0x3d439819c25a31e01eb4e01a81ca483943503083d67c198841a41c41e003005009021823801c01ae008a24a695e4244102c90c598e854890045cb79c01798497358b1b0c97024128c823c410249455990a8022891de45940133c4c6a46470d8d089c9901e6001a09),
(0xe121126701b050c5062600334cd80464c061b0,0x63840c4bc00972883c8346ac7a888402183802501571c48c71830c7b003160c03503903d00600e0430470038832b1a97984e0a0004a04b33c6d214ae4b4cf1482c015e6405c96344043ce58024a72da7549700450470d6a91e008bc881922080e4a49ccb131a6724b20bc0a8022891dc47ad869162048c44089e6005ac925c5001e0c),
(0x504f224f01e051850c26002749d804e1c03b80,0xc50958e40638f5007af4062006a072e50920d59f06c2116914917800c01402408608e007006163483101e6725864b812094641002f3092e6b163595e7891128254b882488114779466785c903452621e792dd16c00a001907),
(0xd00f224f01e051850c26002749d804e1c03b80,0xd38c50e40958978f50e3807af4062006a072e50920d59f06c2116907107800c01402408608e0070069081ac33c8228d500490c5bcae2002f3092e6b1636192e048251904279a4163403724f0045525b888284cf3b1a24806e22e478820542545882049292732d077c5cb9354080de60b9226824c001b0b)]

set_option maxRecDepth 9999 in
private def d18_29 : Ds := [
(0xe103125901e051850c26002749d804c1c03980,0x40a3021dc1da004ade38c24a3d2002b1c3d819a3d418e446006c0235630a44401080881a80c81281c81881e821823801c01a8b14481062c876186e4c8110904780228915ca6ac9100cb23298b4a200929a579dcb735e609c501a004880659254c399c0831aa11de8090ad502284acc7735e609c70120016b0407990372510049e70adca68d8d206209184900210d),
(0xe109125901e051850c26002749d80461c03980,0x24ed18e1ab1851c716f1691251ca1c60c50035ea1ec00840d60500e40f6013e0c01810c11c00e00c6c6880f339280acf224011429a51881233d2c0b9ae040cf3894d404b1040925b0e653c10635425b9012c410248e95b1436b12678a4170150045122b96f3a4c2204a393220001b0a),
(0xa20f604f01e051850c26002749d804e1c03b80,0x7207ad38c50d40f50620e50920d59f06c2116117107800c01402408608e00700634b8226b24033c014a86e635e612a00912282ad874998d04825190426348f300697046c6844e4c80f310b10414792d88001607),
(0x1259e00f01e051850c26002749d804e1c03980,0x881e91cc1eb1ca1a81e80095250c518a1c812b2060ed0c72091a61851ec00d62500e40f6213e0c01810c11c00e20dc08b1aa11de80a0ef8355202dd1135800a5d27986e044cf3894d4044c6c8667b820496008924b61cca7822972c4a0a1a888247795ab728f00449251566409cd605e690e20001f0a),
(0xd00f121f096053051826000f41d801e1cf3800,0x21c52c6280394986a061471c7a04ac61869c720494f832287ac8b483883c00600a0430470038030046b724447b1a223c034b981934f1049703354828443425c063c8d435523be205ba0b88248828e56986e4858d111f2021a692dd1041e7001a08),
(0xe00f121f096053051826000f41d801e1cf3800,0x35e62051851cc1260851c71a800c52b0095e81ca18f00f5861a71c81253e0c8a1eb20d20e20f001802810c11c00e00d100496e2bced51cb14481052c8610523038cd611e68bcf22a12b640ea6c5c591100800235b92223d8d51d902224e282283be2d549cb040cb641289022f28dc9691e29058000200a),
(0xe109121f096053051826000f41d80161cf3800,0x1293006a01a450c2807207a928f59068e39078e60f30968e51070468d38958c7802204a063109f0600c08608e00710678022892d45718aa92220810ec32cd14481029d2a2989062e498814c045e4309492840f389097186b6858d8b932189e45c0114494f334e68820591d2b6294592e20810cc38dac491e2905c07824e4a04b199a2724047b243684f0045122b56e509247858d90e2000200f),
(0xe1091239096053051826000f41d80161cf1800,0x69c00933c71c6385305a44b45107ac0317b000d6ac79872802103503903d804f8300604304700380342dc68024d3bd4c095c9112438800f220497046c6892e882447846c6022e4a8462142e1218d08e4f801a0825cb121e709a20816476292b5c0114494f334ec045e43094928489048716b045091839022e488a1001b0c),
(0xe00f130f1a0051850c23000741cc0f01c73b80,0x868c70e50e4106806a968d3004b070920e30850858f3107807a00c01402403408608e007006e0498d7a0c2385897a0120946413c05111ac3a4c10bd06181cc6a4472adea80244898687c80973441618eb929f104085001907),
(0x5419221f096053051826000f40d801e1cf3800,0x8b563d601c818b0a31e39041c38e30c41841e3d010a34e3dc01281a81ec427c1803021823801c41996c448107952a0b923131a4049e83bcab545a6040226c80c1bc8e4b41112dc943ce15c012345482bce2634047864970d2c88e40118257bc11725025b4c15bcb23360988108802277954672d10048d153ceb2892123dac88243001b0d),
(0xd00f221f096053051826000f41d801e1cf3800,0x18a00340d5e61ab00e5260850045c71a800c52b0094871e81ca00f5861a71c81253e0c8a1eb22d20e20f001802810c11c00e00caa4a240890cc58dc90b1a223e40440115c8a63bd4b334b20452879c0219de40b1a9728ae5c81021d8832e4888209395426b02379120938647b04e4c82d01d1234410595aa316478022a5b101131a07254323c29715e400d8d10dc9691e29058000220e),
(0xd00f230f1a0051850c23000741cc0f01c73b80,0xe68958e4116806af68d3004b070920e30850858f3107807a00c01402403408608e007006c4bd00904a3209e02888d61d260b9af4024138cc20bd06181cc6a4472adea80244898687c8097344161cab929f124006001807),
(0xe00f920f1a0051850c23000741cc0f01c73b80,0x22610a1e412d1a612400e5ca1ab00c58420d20e10b1e622800f401802804806810c11c00e00cf004572518ad2018d20c2973d021bd00634490c9c6396446c40b7c06d600487c92e090a7919907c40a001906),
(0xd00fa20f1a0051850c23000741cc0f01c73b80,0x850f20c50d30920072e50d58062c21169070858f3114007a00c01402403408608e00700606b0c97050f10cb004552590ec3018d20c2973d021bd00634490c9c6396446c00b7c46d600487c92e090a691d917a810001807),
(0xd401d01f540053051826000f43d801e3cf7800,0x2943443833c00600a00e02179c01903979403101601e03d043047f8300388320c324ba2c101ac7a460904c428a074aa28348ad5a20091e2a599a5001504),
(0xd501d10f540051850c23008741cc0f01c73b80,0xc48560770578072f20052f3077802a03b10807a00c01402403408608e007106521d869022a5bd881a840925e173812635e3388c11392f6b0234480c4bc6092082284e62c88a8bd608408d544a692d2708c12409c97b5903a551315ab910aa8820f5c88731ca6911517ac1000150b),
(0x81f1818ff00010706391c0f831df0000073b80,0x1150968c6803306007207a042c38e58f49f06860e3917000c01402402c03c08608e007006b8c94c4b86d141b0015d252c8c32e297498a1b4504024e79c83304b06c98a724cb2c4226480f5a0674841142dec50923202076bdca324a523a407b4e64288e32ca081da853023688113ad0900180b)]

set_option maxRecDepth 9999 in
private def d18_30 : Ds := [
(0x802f8187f00014c0279580b313d6618c0c4000,0x9460f7358b525073148310401470402bad445025e39640801a81881cc4c29e38244840c44e09809c01e804803021823801c0180c2505af7218538932004881b1eb6924c545d00248712c296480f1b60093a255a9866b9258820c32d432024763d61489696289269e23838112b42a5a1860824513dc441ccb4ba4d22990044081342a29dcf3150268540919ee5c0124c46a2358b62871041c46a550049b12adc93322092e076a5c4011711),
(0xe019e00714c05c07800298032b01826b0361b0,0x14e1ea1cc1a522600e40f5e71e800d7e0c01803810c11c00e00d4712c300453229983492209220b0890e395e9045ab3b2492a150044608396d61cc822d8448e2092206190af331b002dc95c4300158a31cc81a49104970614e2586009262a00110a),
(0xe015e00b14c05c07800298032b01826b0360a0,0xce0cd18f3e0d4e1e71a80ed0a61c52231cc10920404906b0ab1a51ea08b02914b00d40e40f410c11c00e00ca20c0124b8ed511e610c126350e3954d4c8101442c5a146924901c4ea2bd32040311250a3401112cec59d924950a802298824b830a652130048f11214b2ae00922244b0e6001d0a),
(0xfe10e1f1c3c70f3f83f8000000001e3cf7800,0x4205a02c03403c04c05401c01400c06407408608e007006d6443200de2710e672d055412f0048264811535632a010499cb7a8ef8010e915a761805404e64b96f520c08164f5b9472990c382097adc3131640aa2968041238608ad8a6a9692024140ce200100b),
(0x461f261f4fc10f0600187b0f000001e3cf7800,0x45e008c1c39628a014a1200b00d00f007005003013017021823801c018c4e6902a925e041d8d5c412340a223a406bd4148c095082d7186521ccc92db02a011001305),
(0x857182f17000b3819c0038f8101000e1c73b80,0x868c6887004aa1001b148909160c5807af08768052a5877105000c01402402c08608e00700615be005388248ca663c8754928011e9401470944610dc96c4105c82663d2751644400236c9c98004b8896e935510c003001907),
(0x300fc00f26616600cc33001f07ccece6180000,0x9460f735873148b5250310401480002f818c0c45e0c80cc44844c00680300500900d011015021823801c01880e694cc40483081ae391e61a84988248839445956f83620321493900c338a340921188a6734920b003104e09348f299300491162caa22e0092a2d41d26011209),
(0x3981498f63e1838180003b3831d8e000073b80,0xd5a122100650420d1c90c7001802804805807808409810c11c00e20c430496e684ef4188a925b1640053154d4c012644830b5c879c4092ccc8814d4c890298a74a200931a4001306),
(0x2f2a810f0c0cf047999a330301860c0c4000,0x106067807b07004313914075005a01203a06b15004a00c08608ff06007006952cb10490e3b549800c82c44e0a08a19e008898141e00228721442a4c0063962290503881825c0f2229c26962082646001407),
(0x55012a810fc007305989e23c00c061830001b0,0x840640f40940b40e40740a401803805810c11fe0c00e00ce24851102cb231c4661568906203162a902022046533d300442311048880cc2c8f0090cd2a60092a23001006),
(0x2171e01719805c0780023807260700e6073a00,0x3b401d80c8b88bc3286387a042431c03971800922c7b003503d00604304700388310d4d4b8f10482533d6e412406b12b1c9488b0e0806203b923629e20114873cc1608ab8024c395285196c3c94889a004ad87924d102910104ef5393104861045ea4b96238dee1142c6c8910262092a0258d8700160c),
(0x62e129e1c3c0c0340198630c30d061830f7800,0x4bc5145bc01938468c8a08a883083800600e0160430470038037c46b2325012823249f004521709076356e308a102c0879ca2331a101d69431a1288c629d409358e5a42f92e0089043641e460e41545227c40c1c16a1102f0c5220418458c70049f14848250a2093e0b1b08100110c),
(0x2a8107e10fc00f305999e23c00c061830001b0,0x4a307b9ac5a928398a4188200a48154040f40440640b40d407409401803805810c11fe0c00e20d0712829348ab014c438d0a8a6407117168e40825ea4c5a5010ce40c4144011599e5608325c4102bccc41ccc2ac520a4062892152247881cd8a6009308f199043a84991620010f0a),
(0x60666067c0cef0078000780f3c1e01e3cc6000,0x43852c01e01602600e00602e03603f04300378320d2e5481013c2950d845bc300456f04a303a58a42a00945e3591898bc075416448d89802517b06b22a2f0117051c6c4c548231320416f000d08),
(0x2e01061f0c3cc334198660cc3c1e0060cc6000,0x14c4201e80c81080700300b00f013021823fc1801c4189322a80c1ac81444103c9e430ca20a4aa88243230c5009f159d8809a208164f62047440123c5a6795cf802458ad0c398e823c70045d2694c2786008ae4c000f09),
(0x2b8107870f0cf0c5060198330c06078f0001b0,0xc38032e3805204291804b10806a00c01c02c03c08608e0071068385825a6406aa0f330ab8c88d199b11b8100944f402413a5cc6ac448024f8accc28caf1b88d880cb819c278600936253022d2bc437102579990045a470df00487159885618a27860093a2d00110b),
(0x2ae119e133c03c3141981a03030181830f7800,0x67065003203a978d7823804a70806ab1845916106800c01c02c08608e007006b6246571ccd900a643cee4b00b51ccb531256a24083c2e13632224683a96961845080cb5392c6a007280c571d2c52d0d240121c5a2705e28024f8a48a18491040727b02e10162305a81a4872adb2021c732585021a74b02652de30b84d8808983e00906292286200150f),
(0x56012e010c3c4334198660cc3c1e0060cc6000,0x2103180c88c01900910c20480400e00601601e026043047f830038033322082cb213c2324151048e1408a61202f9022c821b0011e389e4e001304),
(0xd2012e01083c4334198660cc3c1e0060cc6000,0x640840f40b40e401803809405807810c11fe0c00e00cc5932201202758832644051988b43a2023c726c0e209163602498288851db00447271991009e18164b000f06),
(0xaa01601f803c0f0078199a3333198060cc6000,0x1e80480880300701a80b00f021823fc1801c41c245619f149d485262f902022b8c41c9b10050e3884e335444c83101e008bd0a6196541c6f24011649646096e4364088d8823c70049713994178a0092625000d09),
(0x51812b810f0c70c5060198330c06078f0001b0,0x7a24825004a01290802205a04206a00c01c02c03c08608ff0600710658022653c4408c415392d04911390722c01153d863164388202205ea5b22090ce9412304994591023119b0009e18964e001307)]

set_option maxRecDepth 9999 in
private def d18_31 : Ds := [
(0x66601e062b0cc034618060cc0319861c2f7800,0xd000f44900240d5ca1a31c910e17100b521001803805807c08c00ce0c223ad0094583501ac829e64956e335cb2bd524c004829ee8b503380cd6396f514124922e0c04f40ce0480c12b58e5bd474060274643511202bd4b731a13110090ce27460100130a),
(0x940f320f0781898130230307260300e1c73b80,0xd58062f5806ac4007a930c20f20a3116917107800c01402403408608e00700688820792d24314eb80226238b2430120b5e9208a35240c7482611c61125e3535c0931683b4d1048b02148691db002d11025e6185cc135434bd8e6a840904e64488e2ae20814ed312008ae4800150b),
(0xe00f320f0780898130230307260300e1c73b80,0x530e5801a062d4007af20931078c40073070e30d20a3115006a00c01402403408608e0070060225e8284ec334eb912008990e2840d4bd8e28c821b9927a440534236380a68a49784c7812408b96a2a8127a5cc388c34124b88205330e443ccd8824562cf0044d2438aa20daa725e29058000190b),
(0x940f620f0780898130230307260300e1c73b80,0x2988b87ac4b071803d7b883c4987906a06905188b403500600a01201a0430470038031b9927a440534210352f638a3208a4348ed80168889aa58c016392f502414b98611c636a9c978a41601653b4d1040924208691db001571001708),
(0xb00f620f0780898130230307260300e1c73b80,0x356258018806bd63d424c41e01ebc839e31001cc5c38c34828c45401a80300500900d021823801c01910669d8b802451b992025e153448241b1048e532cf1040d22a50a589aa58c016392f344103c88e5a8aa04829730c238cab619b00488f40daa725e290580001b09),
(0xb061622706308e0106206313380c0264c361b0,0x14c0c31cf1a70025e70055ab0065881eb20a22120f20c0045231ea14300c5c300e40f40180d403810c11c00e20d70044f24188f19cd25a010611a320e26902095b9078022892d83311209354e60ca412ce468de8902063ad836c01233d09748b10046a2084a6b92f2b0320196c1b60079e48001e0a),
(0xb099948706c188c1982183432301886c0319b0,0x20e00c7e0d281c71a112722120920d14512c1eb1ee1cf001803805810c11c00e00d05800cb4c47221d8d501e92086179c430824e6a985849c85a4911980d208617a0eb6162091a0a5b909298f10414470d21031c77a5aa18a0b334b2438911c10569a4b88d243390a8022b48cae5024989ca13080a2086e614e679a00916247212b00160e),
(0xb099b08706c188c1982183432301886c0319b0,0x5b87a86a002902582853c71c4240315146284b07ac7b873c00600e0160430470038036824b63d071888050c444bca7330ec7352f1482a0162051a015a50e339122a96988200398257a48a1b8a0810cf4286e59a008b90a1956938992039aa7a4264ae45521d004420638ef4b54311a00916247212b00170c),
(0xb089b061060d8e0181a01b1c380c03860c19b0,0x40e2183962de448250014b142823d434829e2983123dc01881e803021823801c01906093d2d515cc035cc51882285e3010e55352c73da092d8f410e3331aa310e51824f2392f548102c4624ae41521d0045300103118948709c89054b045301390a802274ac2e8024a88c4909050048313a90958a00906295a90e00160d),
(0xc8e11599680d90307821828c4c198060cc61b0,0x47860803ac49f06f48d18f18251070a08b6882914000c01c02c08608e00700610418b525c23348343d52031d139dd25a00f219456c4106492410c2b4c1e2049a6095a95418b88c400996849600789c1580cd2a92e11c277494f010a830c4952d90045b20a41062cad788c1644125350120866289e17264082d6081d217b4c2289a662e209260100150f),
(0x15990a6764319030782182cc4cd80060cc61b0,0x22d1aa00e40858112310522e20f0c7001803805807810c11c00e00c51049666942f4a0103286f61c8e7010b3a5e430ca0331657a4e14088363950034f2414c170a2093d2b20ced4401263945044eb0b8464bc266944f4c4125b9e859e2091a0500120a),
(0x5e0117999c0c0f05e60198cc0c060060cc61b0,0x83812400901903931c02d70c50488c41402900600e01601e0260430470038830816313545499c25860093546495cb130320353051a2081641435e269410345670bc4d5c40671602904646480873d275112f71d43432400b4b233a2b800432022c91dc853c222b8d004572688ce2ae208364100150c),
(0x560717999c0c0f05e62180cc0c060060cc61b0,0x4a307b9ac5a0e62906a488200a50138260e1ed00e5c300258f00a56910522b0c7003801805807809810c11c00e20c834bd40438eb600ee7a50c50d64029a45b062485ca48c44900ee431079322019486795b2040c27862b525c762c82184015c9a2041454994c91dc020522181265158b404e240c11649e9228e00a1c7128c92b16d902057185108c0a7a5877202401140e),
(0x58711e71b01c3c079c0600c001c0e70e073b80,0x41e3c80d6018b0228e45200900b00500300f013017021823801c41a8125bd25418e43a2428820a1a4204b9ec51964094a05bd845052e31c110a16d5092310cf243a2d082074064278c106c4ac7ad4e4c88600c51021c783641001209),
(0x68311f31b01c1e05c003006019c0e0e6183b80,0x3983803100d0351ac58402549801500600a01202d01a0220430470038833b6208187213c2c0490e5904a194433b8d0045b20956f611c9929a0004641358659dc563d697208092861348ee8b44081e2081a4178923001408),
(0x6419c1e1680c9030782182cc4c198060cc61b0,0x11489c4bc02961c03903550400900600e01601e04304700388329812744e17ad053024f8b9674a0c08b92b388a178926696008864b2822e329e23850e3c94f00cc42a02c5c92a8820d1256c3362080642229ed431c70486c045a5524e14084b602066c8314882569a009262b00110c),
(0x42e1586193c000f59e061b0c30d06183031800,0x431050d70f68d78e5002240864082861803200c01c02c08608e00700670482e2b4c84adf0028314b4821a9267958490dc0106436a1e782e20391c35a4460944193e008a0871be205060c111a3244121c182505e28010f89c612345004831391af40a009062443da300130b),
(0x4b815187930c03c5f820623003c1e183031800,0xa62c22a00f4c718f00240c4064c3221105008401803805807810c11c00e20df1040d22a88c1b1477a006724253a0490a972031c67c8b00454448c608ac8769426100267156c19c88104115c86821daf815a690d514912673d0504987510727c4100984500150a),
(0x560756199c0c0f05e62180cc0c060060cc61b0,0x1af1ed04522b16900240854710514b00a509207003801805807809810c11c00e00d2a0496c71c28124125b14243881316476ade188a04439e93b243500a082cc96a027135667164088a0143e458820430ce62c9f00444809c01438e25192560c0a7a5877202400160a)]

set_option maxRecDepth 9999 in
private def d18_32 : Ds := [
(0x93c15c31981c1e07cc0038601800e0e6183b80,0x6bc3884a88201980395a002d58401200a00601a02202a0430470038034c81063ce4414ca7202088ca222da33b8d10485008dab3ba00906222a9ee42c926240b8824e50c81288065b5471302818c4671e209060d001308),
(0x32a1c01f6701930007a01acc4cc18668cc6000,0x1059050770578461130249140908c19f0600c01c08608e007106f8854290cce5904f0c8112b8c358443590ce9022f7c40b1b8ca0904d4a8a831e0c90031049e21ac86728f10218e91203744087854222c6e1282458e4f8810a23470044f262cc168a008964900110b),
(0x19e1061f433103378000780f3c1e0060cc6000,0x7c1c5c45a3dc45e20638e01e982004808b1201488a10e29600700b00300f013017021823801c01a540885c258de462cf243ca0838c3205c28824a6a56c348ae400ef82a20905c21a48f0250f3a963611c0591e3624ee4290c6acce2c8f00114d489c190e20001a09),
(0x21e1061f433103378000780f3c1e0060cc6000,0xc4807207a818032042062608012022052228439159f0600c01c02c03c04c05c08608e007106c5c90f04146495311b08f905c25220091d8d595c6505d24888f880697024a8bc6b2310c6acce2c8f00288f189c192620001907),
(0x5981061f433103378000780f3c1e0060cc6000,0x20d00d4c100c40e50300f40640858900240440a48714b2253e0c0180380580780980b810c11c00e20db2044861a04708620909ed51526524520ba2f2006c802457190b3bd0c6acce2c8f00088f1a9a990620001b06),
(0x5981201f433103378000780f3c1e0060cc6000,0xe54b10320700f40c40640240a4872252093e0c0180380580780980b810c11c00e00de9338aa6097182922905d179003615d25990f800ea4c811709e480c408b5e3328292be209060251526001706),
(0x2d212aa1730133000781982310d061830c6000,0x6316114821893105003a870b1865005ac40042760a7870880804a40801205250802a00c01c08608e007006d3a849415865816c1b4884b94093a012098f90d113204d0a8f0048ad59909616475000163d6221dc81922090e0f70582001d07),
(0x35412aa1730133000780982310d061830c6000,0x8ac28483020440400942c48c8a449882838450c3b043803510c4bc01502d58c01101d53c30460c02102901903100600e0430470038033b0ae6c8064256950da432e407b1070b44b300ae914d144801489e723e02902237282d4a14759a45600417401279c68211f17481018522002408),
(0x98614619433103378000780f3c1e0060cc6000,0x62818032042c48022052228012a59009139f0600c01c02c03c04c05c08608e00700668016569c2c121491822f2484e0acce2b2007a247244121b5c23850d8024689502384cc6ad0f3c8b00104e0a9a988243001707),
(0x201fde01433103378000780f3c1e0060cc6000,0x1c81e810a0618200c80480881488a10e4527c180300700b00f013017021823801c4190704b412408e10342b121e3290cc8814b938cf2a571049e851985718a77a22092e0c2020e6a50238467041cd590a830db004828118851bd8b90229338aa001709),
(0x2067de01433103378000780f3c1e0060cc6000,0x430cf00e4044084873e0c0180380580780980b810c11c00e20d8b939e089925510107352811c233822d7148c42c641a9a98024288580899c5424ef5a0e6716209320b001106),
(0x6199de01433003378000780f3c1e0060cc6000,0x3260807222801c02c00c03c04c05c08608e00700641ba0093527520e5740061adac438ea6a50460d60205d0008e96a861129a980223910c543cf10417263d26881450b04b000e07),
(0x83300f0e801c6603c3fc3c18060c0c01c73b80,0xd88d70e88b7805ab3054092075000c01402403404405406606e006c06429a4773e0d030c72c89178190695a09118683dc7081264444e58d421a4088adc1928857c0ce381886b58621dcf8c245001307),
(0x2f010f0f4660787403b30018060c0c01c73b80,0x7b803d03101d0152a03a802d035025598490884f8300600a01201a02202a04304700388348241431441146f54572004e230cb0049d1690cc3a4125b10128c821a5ec520520ac0e2bd87248103444b6292f4482301e0091a2d795c4001808),
(0x83300f0ee01c6603c07c0418060c0c01c73b80,0xe4114054074a800940f56600b5240ea1a13e0c0180280480680880a80cc0dc00d80e048b8e5619a0940a7718927b40c398912c24f601a18a1a093943589d20092c41065084685263272c0208cc98896c5340e09464101886a4a463da0938d03896e526289046000170a),
(0x13c90e4717807605b020980c23010264d061b0,0x29835640e21a24a3c621c3d42d07c1ada31e39809c38244840a003021823801c01856f488a68a9a0088b20452f5b9410454d7adc52088e1c58d922007b0649020671de82b54e1022b7a4205b92d31482404096adc628c48088a09062972daa0898b014cf4b9411354e5be458806c6c9c77a080800622050f3392d00160d),
(0x420f11f117806605b0203818260300e1c73b80,0x22f00d54f22a1c810d22b22d00c40940e7e0c01802804806810c11c00e20cc85153102cf2610a7719e88824c7b550038640944764886045484942219a005bd2d50a009046d53d2e2a1e72022e33582186497add0029053b8cd64891009ca68e004864f00140a),
(0x420f13c117806605b0203818260300e1c73b80,0xb40540950b14f22d20a10d00e6043e0c01802804806810c11c00e00ce6915808a88941d8449548782263a0892ad92044c4744250418d43c853b8cf44412630114954821de63a1444c40b648c56b1e8802249384f4b470029d20b6008ba4f1904500130a),
(0xf9428716c063059822180c230188600319b0,0x20d22a1ec10e00f62c1a818a0ed0ef00440640940e401803805807410c11c00e00c478814d4bc325998b226009154831532040e853165041ac3a0c351088795d0034726110f30c106b1c540cae3358b040825352f59e21900cc1a48a440122a086715ac90e0000160a)]

set_option maxRecDepth 9999 in
private def d18_33 : Ds := [
(0x980f41f18f0100761c1e03c00e0700e1c73b80,0x1ab4e19e014c163da29c00900b00500300f013017021823801c01883038c097a96d63e41582051904e3a17101146494e874811228a93254d8024138d02102041856d625ee88247419454908e2a4c08b10b388697a98d80640001209),
(0x99074b198cc104364619823010c86e030c61b0,0x228478608012f18850969118f69f06e2867113905106000c01c02c08608e007006952ca88808393a0d2bcd23c44a09c46915f0634014aa4d70224320ae225839022852cad90620824ca3994791530734116c01109d4233ca418228939e95a8e204830595e662620929cd2186502ccc2a0e90b842099e56364081c091282e6aca831ccf888b20b41000160f),
(0xa80f58718f0100741c1e03c00e0700e1c73b80,0x6207a05bf06d38e4916107800c01402402c03c04c08608e00700688820e91cca2a54983a4088ce243c126b16120cc24441271cca2a4898024d50903385a119c4083d2b538864941161d68001207),
(0x47c18b31898100764c1b026001c0e0e6183b80,0x4183981540d601681eac200300500900d021823801c01a1c5390126256a0c4107b1ab11061122201bccb3b0a40492c52d0f708277998d80dc0030ef32c4e0a06c8820b9048228d004b08e7a96628c4779a2093601000f09),
(0x53c19c31878100770c0039e078030301c73b80,0x1a34006b07004a02401400c03404405408608e007006c7194704904494e664012715044a010124c3734e15bd52045822848e3820c918a92216f905408b0651046c8804a4bd0b5bd510106c1142312e0a6c9e1044085b5491b84c088697a22093601000f0b),
(0x197117313661598530003a4001cc0801c73b80,0x53867837001b14802ad20e60340808a7804256905800c01402408608e007006e7c870044c23844393c2d7222b815845a8c9382482a0ed3240a5b08f748310414238c227b5cb89a0018c4d7064f5c5306193241d60228a041025634cb524884980b5058d289ae93d710402300150b),
(0x29e1176136c15b0506021a0c10c860630c61b0,0xc11cc20314f1031af00652d0ee22920b221001803805810c11c00e00c05408c13a96c6ba2063e4a08c444a18b534c428c026b96709a057812c444121ac86500ad6196a3a428388120c0cf6b96f8824e8284408ca031d280b1aa5a0061956a6a4ec018e95b581408a32024a8a1c97b16d61d22418b203a0093e272046200130e),
(0x2bc117c137815e050c003a1801c0e0e6183b80,0x18c081c229e41645831c00e80500300900d011021823801c01a507298126b16a6010e4a96621ca63814b6b0690a12092d4c315043be008ba4128c8268069120e15bcc602c4d50d07485f1049d0508a1200c77ada3409217ba41882051a84f8820e20ca250443048303bdae5ba2093e0220ca100110d),
(0x26711c7138e16384038e01c03000e0e1c73b80,0x6bc6ac504029638f838ac83489c00600a01201601e043047003803035885a4c1228aa049ac59844194a432d2d62147005cb7b011208a31b96f640111482f8022e9050348862048315396f63a0093e291a0477401179c68124262a1475a644681f0049d10a04719006795a75256800120c),
(0x2f811f813f017c040381c0380e00e0e1c73b80,0x112006205ad79068c7000c01402402c03c04405408608e007006e8824f81865091286c80732caa218ae911b10410f2020879da1288cb549ac01c2812520928ed61506581a87a4e5591467c412740651102e880c1810451bcc4939a0820a97b9f2244101984500110b),
(0x1f8123f13f017c040381c0380e00e0e1c73b80,0x12b1c38845a35e3542da00300500900b00f011015021823801c41818f5b94220ca14a1b201ccb2a88110c900454e5bc700482253d8e5841038c4c7adca1896e53d920c005249cd0452643c6e5bd91048500ba2083e4130ca2001209),
(0x10f1267138e16384038c01c03000e0e1c73b80,0x1b150073041158063059168970d7803200c01402402c08608e00710656b96932904380c092567515ac20e2c788325b950200cf2b4eb429220adca7b223680c52480a3ad2c6b9f20c41040d222990a3ad2d248062024d62547594705396f6445208c500458f5864e00130b),
(0x28f1267138e16384038e01803000e0e1c73b80,0x6bc8200313b801902d6100298a88a07b44b833082c00600a01201604304700380369caf3024b491006b12b51426111cf9060089c481940b491476182d6990b4a8e524806215474ae4d401cf9062082069108698058f0454e2a90b4b1b2218020c9c363d7054422829c08bd8818a009062b78dcc00160c),
(0x187126712ce1338403860307301800e1c73b80,0x362d00f62700e629001802804805807809810c11c00e20d2020caa0b586114cd60244428e97401179c6b0a04401d48635c6594c5430ea5b492018a45a40763548310126b1095a8ae8022f9050258df0049d158ce240c4972a009062c00100a),
(0x895988b9cc004cc4662982030f1862080319b0,0x6846383a80315b473022448c3384a82b842802160c23078413c89c82000600e04304700380372a20835891482e6b241488115400b2346f49ca832c83901e9414e678062204e66150a634f004522705642c80849c6f30ca893d27010cb780811ad863950e8824a809ac4842253d92041113a9ac905227401100190c),
(0x90b98999cc004cc466281a3030c786080319b0,0x7a271008450748a18568b68c71f06a48f0827913114106000c01c08608e00700620a64089da872de0418eb604821a5a872e0088a41588123c5ed424307482a3258d2c40f1848c59905390034158b31d4f73649802260944f2024362cc829db1049305b82a134105b9e9308a123d47320b21b00e8024d88549309b0049d128949309a872e008864900160f),
(0x91e189e1cc004f0478281a0c30c781830319b0,0x52442463803d5b44a878478c23c83000600e01601e0430470038033a1f202d82304ae8024a8b1a448c22044eb73da84c1d20a8696448d20cb0031a653dce6904348411541ae92600890430b941934891c01103cc12b163410ee8824d80881525b1049d00a92312a0093a2c6912300120c),
(0x918b88b9cc004cc4662982030f1866080319a0,0x348168b68e61f06858570a4875067912103111104008608e00700680904353e4c380a63c5e99016323a0063642329217ad85418e3004872056c2a2437800b2346f49ca832620814ca2396d3bc8100c4562d0419cc07a58542d6404472320a74a5a482dd22c40678c0541cc15b0803bd432056c2a141148103b58e42a00884494358e22d85418f21bc07030a80904353dd1049b02a9223360093a21488ca001213),
(0x8a0f850fe00018730383c098460c0c01c73b80,0xed16e10412d1e41460087e0d6610d14e00952422a20b18e1e622c00f401802804806810c11c00e00cad93a20810e83002242d4978ccc031ee188295216639644540117b86a4bd0b1482c010a691d317c00d001b06)]

set_option maxRecDepth 9999 in
private def d18_34 : Ds := [
(0x1a0f150fa060187703830098460c0c01c73b80,0x7a87840210310256384b45188a841002d82c5986107988bc00600a01201a0430470038035c81053dc3388cd80247890ce79469500485c82c7886f60549921603c412341cf2b4807b0c30892b4286f62c495482801cc4939e5041b1001808),
(0x850f150fa060187703830198460c0c01c73b80,0x2c2006bda25e21a29c010814a0828c7c1b083cc45245641e00300500900d021823801c018c4f9018a4850b4a18f04825190442c4f0049a64b8a4348e97362081cc49156d7441003d86184495a1427b1495a24118085748c93b60089cc493565041d1001809),
(0x8a0f150fa060187703830098460c0c01c73b80,0xc5ed00340b50d00956e14612400a40840f52d14e1041663e0d841e622a20b20f001802804806810c11c00e00cc783a408b48f28d2a0ad027824c101641a12a63c27349b0045c5591120452c68ca222e40829ee19c460816d1a12c7a84d249d0044a7498b104092321ac38d497a16290580001e0a),
(0x88e11661600ce303180061803001e1e3cf7800,0xf48c38f40968c40771141161058073150970f1805207a768c0806200c01c02c08608e007006d7483104123410310394d2246c114ea42d269018f73644802270a0422381053643884c7525682c80c7b9af902092206733d8b428f22a404185e29022b82851048705382d2104d0456e8064300190b),
(0x63311cf16660e60303803980600c0c01c73b80,0x24201e8068d439e458310016ac200a80900500300d011015021823801c41a1320b81028883402444b98228da5049cc690e8324e65357263c912a81112cc33bd811053143e4e1820872a004888128c625b95004831780832858e52169001409),
(0x8f011b0f419cd871cc13c07801cc0c00003b80,0x1c401e9504584480068cc00ea8c014a4801280300500900d011021823801c419da419a20809c1344033c9ae114211022393567499c779951040922b1726a40378901214d23be20829cd186408acc23b02d1b8408b0cb39cd25441019444001509),
(0x8b311b0f419cd871cc13c26001cc0c00003b80,0x6b800d8b05200350255b48a801d38429839019800a00601201a02204304700388369e2091870138284814b93c64114ce90207235512ba0079e4a694c4291eb5480e4c1011c9a2045674982d1b8408b0cb3b1726a4037890108069111875990a7481033ce4894064b5071944a08c4659d818824d00160c),
(0x9981198f4c1ccc761c1803003018070e073b80,0x1069079120032c2005201a34800c01402402c03c04c05c08608e007106119e40131a84ace81bc409056d6393104145692462b9524be20312043264a7c40574062044324a14c698aa7a6008ba44001307),
(0xc981198f4c1c80761c1803003018070e073b80,0x83c32c0191a459072402103900600a01201601e02d026043047003883189093c40c0c9a20a9096348088da19246089d4810085399cc52d2f339895c0122bc83102219250a634c553d30045d22188a925f174005001308),
(0x8f0120cf419cd871cc13c07801cc0c00003b80,0x73402d8902a08b051802948400d4901a002500600a01201a0220430470038830192d41c651282f0418a22dc92a08554412724c83a5841a162805e068c320456611d894116562a0f900225c412621a919cd2544041146e001508),
(0x8b3120cf419cd871cc13c26001cc0c00003b80,0x107003b15005a720a4002a95090853004a34001400c02403404408608e00700630c9a20450649d0b5048c2c12f015e08114b724c87a96e4400c2a4896286858a0178109609720406f0a9c679e0089245188cb3b031049a362e20905024b4064b5071944a0a1255a9849020f00150b),
(0x9981260f4c1ccc761c1803003018070e073b80,0x81c02989061001900d00600a01201601e02602e04304700388362cc72a0927c0083b1ab902037898f9120029cc85b8ca7a600916244822152da61944c8024f598e441462044324a14c698a97aa009122e001108),
(0x97018b31419cd871cc03c26001cc0c00003b80,0x39e35c01681ac18018a4200681280a80e94c0cc00300500900d011021823801c41948a882467b9270804c1a96649d0100d22230eb320223c8cc8b4608086659e2083641001605),
(0x41e140e783c07000b995e0bc10d180630001b0,0xe6847805b04910807a92804a052c7111864865027801203200c01c02c08608e0071061489e7530ab3002089dee4918313da992c8c54410439472024d30ca9606025c80f3c5e90c04a616205882979dcb2b0c07c012545a922c671196562641701ea612008a5ab1bd4c92c896c01100170b),
(0x98c1460fc600c602339838983e0f00e0003b80,0x2b85a401d00d0154182bc790384890198884f8300600a01201a0430470038834ba4388028135477a02559206600624bc2a338115b51264410715241a5ee5c4020c9473496f00ca2204220457251867495a77322091208001508),
(0x98c188cfc600c602339838983e0f00e0003b80,0xa68b4803a370940578f21121109f0600c01402403408608e0071070691454c911638430482b71d464a5525c403709a11022b73d21191425b9e93a861901e03a8ce590450bce61024b28c810a84d1822f4adce8824d81524520697b97100832536009222c7112500120b),
(0x3381138f67009c730381c1f87e000000073b80,0x1c81681281e80c806c424487c180300500900b00f011015021823801c41b9f224011519651844c0292b43ce31010c905475a402191814292b38c325081163d2b01d2543da13088848067905a2331f0049d12ac8a320f262403308a1001409),
(0x11e30f290bc09b03d830604300c860430c41b0,0xc78978f58f60e08820e59f06f08f48750960770042b7865836902111103008608e00700635b62053d242b8c8128293b012281674a866714881a9e08a1d22256279e216c80e640837a2209392d584ef2c00c689c67c4101904b725ad79e2c74822040642bd110492a5bdb21c0116382431c2a64802440a353d0b215c9880081242a638a732d4f43924902236ba438022121deb53ca4182287248b0487143d4e4844091e05731a6001813),
(0x33818c0f67009c730381c1f87e000000073b80,0xcf00e40f4c70064094034672212243e0c0180280480580780880a810c11c00e20dd2041f132c8a2a5060958481da0100281a92b63ce62a1c7801249344304592524285b52591186040e8001606)]

set_option maxRecDepth 9999 in
private def d18_35 : Ds := [
(0x94c10f3116618783c02c000701cc0c01c73b80,0x3ac0356106080312b003d02500d02900600a01201a02204304700388370d2f440121442762de46aa46281008a92c588a3209ae9059100df06822f4304509063734104be229046e621f10485008c497a2009062e001308),
(0x1f81007f071c1c70e381f83f0fc7070e000000,0x25f8300600a01201601e02202a02e03603a04304700380329a4d881c278c8b5408c0352e43d09040f260943590b15180d1bc4e5c0085352e63ce533464881e2705900494b721e7688608864449905001008),
(0xc381007f181d838303b038380e07e7efc00000,0x3503d0390197908a88b0f8300600a01201601e02202a0320430470038830c4051c88b128cf6492d040c7221286ad8e8014f38e2020a4159945312412822d13c697ad8e6824782041910608b8ab3250d7316f90207001408),
(0x10f803070781fe078e00e00380e00e0e1c73b80,0xf80f8900803310806ad20b3895066000c01402402c03c04405406407607e006e06a049b0588e3484206c187111655044c8346092e2a338122bd043c5274b1e041945590e8328b02380f498a891e292380f001607),
(0x53c11f31c78060770c0038601800e0e6183b80,0x19c01503d3841a88b40314b402d58402501200a00601a02202a0430470038834a012731a4394cd31c320412340928635d2010e5301477b563409212a9cf4ac920218b8824f50ca2204cd540071242818468800475196d001508),
(0x9cc19331801d6604cc00398761cc0c06183b80,0x33034001a70803ac7090804a06316907007a02401400c03404405408608e007006a7c9ac01cab218a0939ec4292b2148c882485396952df0048c5391ad3c8260416278d0e905208b065139008a483289813b4d00286f12c230c8f104122434419260089dc6180c96a0e37898100160b),
(0x551f00101e00673c0303878140ce8e0003b80,0x438e58878052f40660a70d2003202201a07206a468e5007a00c01408608ff06007006b548107850248dc96a18b2bc910046679d6d50a002992d41c122418e628a86a5e0910433a9b0048313086a6ae2093e01001707),
(0x2abf80100cc00f1860783c00cc441e28c4000,0x44844c450008c4400c8048de05815c1de00680a81681c81281880280e81a81e821823801c01b1f2011c35a62a025a470d477958111d65234608190f325aa3c811711227854080e4c32d01708116c8ad33cae11d608a143430e4041f2489a42b0c09062b4154d498123c1c45a82f102438b0c142ce2048b06b94d4a18793e201148d199720c007405c553520819ee21d4d4c50c0308d1ad41889e0001911),
(0x803f043f780021f00f83c187600f0f01c70000,0xd4ea00958b14c1ee00c54d3e0de620f002801804806808810c11c00e00dae5441042d87488092214f68d813ae4e50225311ad5c011539879192c78d120385008c40905ea491053996f538ad2440e819874ae517b4011984f524a8211ea41402304e300140a),
(0x80670a677c0053301980780c3c1801e3cc6000,0x30a2d400c814818ada012c56016fc180300700b00f021823801c41a93201163885a2299093899203d60088e97ac662158849d6e344ad03a0851c8c7c64d1048b1994f4c803229e970a21681ac1a220825ca3b6209320b71d48001209),
(0xff00ff01fc07f1f81f83f003c1e1e0000000,0x1ae1a100a40740440180280380580680880980b80c80e810c11c00e00df1049d05312b43e2093a0c4b50b7ba068810c4b547309412a488180c7290120a46810c4b39026695800048e189a7599830c8a2019a461dee43620829895be008ba4b5352c00130a),
(0xc01f431f07c1e000c78c79f07c000003cf7800,0x440b7e0e2822a00580680380280180880a80c810c11c00e20cc58b240820e96804460c2f72d2a298ef88209621a94022e91467218640482e5a44878c225110f7012b104652010a73d22202411adcf4a8620482443dca4b6008b2457996700110a),
(0x381f00ff01fc07f1f81f83f003c1e1e0000000,0x2900600a00e01601a02202602e03203a04304700380310c32011a66156200de40accd3b1f0045d242d2c521315a810338af316483822450d2312ce4099a5601008854933cae3aa208224e324ef000f08),
(0x141fc01f19c19803382381806001e1e3cf7800,0x9460f7358b5250731483104014b0140fc1a45c41645a45645e00880300500700b00d011021823801c0180434102d73d6c19032029ae12d837ad8e68a412006e62dea14824025122c410699e720d4f1398b0c802090a30298b6b883129ec7341209e009162a4ad06011109),
(0x1f800018e0ce003f81fc1f83f31d8e70e000000,0x3d1bc02102989c8a47c0f8354400600a01201601e02602e03703b0036835b1a1700ea7c10c7024b6c0ea4258d0496e440e9798b1900835092162dc46812783d4c5c9ee0354849c0431cb10a8491c4034882539106001408),
(0x4b31843fb1810071cc10fa07180cece6180000,0xd78b68a71150e3002a01400c02403404408608e007106200c8173cc53a88028d0a138297a50e7ae408158410647782246946c8022b935c74984304831328ef68de56922050a410c40610d8f3a9a021d4628dc2584623bcca6c83100e20905aa33ce2000f0b),
(0xe6103e107c07301b9a5e043230180630001b0,0x62871051059009108b7827827060861822801203200c01c02c08608e00700650494859c89198a60c84850d203b1e753a0090a2132641280483ad4e78c44644016c0277a44c2c54e018a25850a924e0580692290d33caf8024c8a9a27048d7486b882087b48393d100397100150b),
(0xec106cf17807601b3a7c007260300e0003b80,0x20c18910e14f00346e00e5e40054af0e42280a62213e0c01802804806810c11c00e20d0b224b2034f033a2043e4d110253a4c30482812d420a90301d867a4a87c9cb8b600235c491588045f01bd2e544121302f749b1040641144c3bd2e548230150f0456e9360400170a),
(0xb6106e707c07301b9a5e043230180630001b0,0x4380253b80118a80317ac88c13813c30c00901900600e0160430470038833247201d6a285023bcac081ca8a58e9022f3c02d114123ad0a198897822b715a1208647a1cb88243834ea0985203131288ef4b94c90620380cc2b92810c22619e9882413a883749ab8a2007906d93d115b81000140c),
(0xb39069f073070c1a7a5e0432c04006c031800,0x29e3d601c81eb9031a3ca38a7c1bc220e2d425800889e38209c18644c003007021823801c41c58f3c9ca809a1190064c9672890020cc972ce51204778d81538114a4824056790d400192d239622850f748b1040460b4cb71200934af4280460de7588c1224ca29d721a00d3481072e257a1877a6201382d508ef232408a9c1014480992e23c6040da472d2539a0d92dcf430d12898190229729e7001911)]

set_option maxRecDepth 9999 in
private def d18_36 : Ds := [
(0xf00706e716c07301b825e043230188630001b0,0x20c00a40950914f16a0045ab1ea0ee1e32270850064c3002401803805810c11c00e20ccb391482c469004467958049e4a6083201daa7a5c27a5ca69c20931b002dd24308f184127894e2b0c720db1040ae5bd0079985728672040123062715a678c8569a0092e2800170a),
(0xec1d00f17807601b3a7c007260300e0003b80,0x940b40a62814f0074a60e40e10662213e0c01802804806810c11c00e20dd1021f220cac6882f48e4072a2c128ec33d21048627a5ca880619310d3b9710489029a0092ce45212570222799840946e8806f904ac688430455279987095a772e208124800140a),
(0x861e07e0f30030f987d98330000001e3cf7800,0x20f1f000c58700a50914710b00180280380580780980b80dc0ec00da0c025bd8a80467218a77a2406a5ca20d895bc520c0004b08b50d023850d04a2e395865c5c032da782185001306),
(0x30a3301f60558430c030008f5c01ee030f5000,0x71079013c79c82069852c1b889828c6183888286246ac23c0310350430470038830824510ce86a984021ac509c37842d41c609118a1390b240112bd2a2290d1bc311380b81949938af3c544435e3138310290d7862090864725527990b8022e5246f88164821f0049713b8ca4b96893cca045301298f0c4032490971de58824b819f1049d02194942e0093a2579949001610),
(0x30e3301f60558430c030008f5c01ee030e5000,0x19e21829a3c43cc2022823867c1b8c08e15c3883c80ca1de312356410414021823801c01c1f242d2a344ee0b5071c80a111804856c7950611ce693ca08316d4814c785c2190a8509c18810f1ac8e42c90044af4a92773172040cf285a828867530802214c138311bc0e7c8d10410922de951a20811687302d4024428ce2209c0885f240d44539a810e217816e3c4af91a004be2093a045a928001811),
(0x3087302b60558430c030008f5c01ee030f5000,0x4482d421844629a11c30830c34825044a09e15c34c3121de35601881a821823801c0194125b1a9198274991272de588203521a45862270040805ec51d062114868de1889c072932791608a2010490d628a3389e85c9c44aa208106f6a142885c07c0124c4e83396853a44144101bc887c943801c28ae2093a057994900170d),
(0xc0a8c218180d80311e2e003c700604ea001983,0x6bc24479800d7180251245a86b049019c48c2c044472c7b403901101502103d00700b003083f835c4ea6ca081242d826513880b405911c0cd5002410ce67a9251002e5a60e68d023840d3c6504840b40a0a6ca265802c130c2004901aa5132840092038c98d8264b61e22005678c9b04a0400b1410089094466001a0c),
(0x30a3304d60558430c030008f5c01ee03095000,0x44c40e19c29a3c840821840a3882501463482d41c409e0dc19e31235601880480680c81a821823801c01a84e0c40458de8608a3390d2684044298270623781482144e0c46f03467114860b2401910d129920c4016a0a438c4c50181310a26c86703d499388b444107a1727112a8820a23e481c0510392e3bcb1040d25a14e910500446f001c0d),
(0x1780c2601b018c0107a1800f0c01e1f3ef7800,0x4a87148b453884401182c04503d4bc6346b07245c472c6c003900600a00e01601f023003383091e21c1d28b0055bcee6ca26024248806a7c0527087150250705e45a4d22a9ae3810959c08735459182a7c1cc18089108809046a7b2306ad003c532340ad4a0077ad85918a653d6d71c084820f5458468c2200190c),
(0x44b843989c318001a1a58043280600680c19f8,0xb010f1700ce0a73e0d690aa1502281e50ef22b13100244e1c108c001803c04c00c60cc0944a8839ab7be2061a5068502435d12a4c458c0e42a47590a3025e0905a662225800c75be080944d531303c80410c31331107ac4d081654c9cd5006821d251398022861721524948b180ee4964852c0438cea449cc2a48019d259398850c0400170e),
(0xec03109f255098c4a630004e6c0068680f5800,0x3d014620815a1ca7c1a1e38a1dc20635028630c2d209a444414021823801c019a008ae48725e55b52873ca13020e588c18014d93d84285223c4680341012cca438af644121a445220e41bce0629014896f2c8ca401ae8152d62e2092206419710418f2b5268022b915c97a06c52431008f220c115312229d043020c5b52e2bd0d8024b328af43960805a6515c87a4c35b2008a245001511),
(0x5087240f265018c4a430004f6c00686c0f5800,0x2208a88bc61881c8381947988903a481083c031039f8300604304700380312992004ee234680458b199a552528394861c810626009222c598854322080cd2490aa78e41711a201ccb63531040b24212d8148b01871325ac5c00f2c50a234ef18a41881252187004911619b0045c892de500140c),
(0xec03109f265098c4a630004e6c00686c0f5800,0x1923cf8341033c50c6187143b86a049c5a4134888828043047003803582087352f2a8c98820c918e8194e41bd92044490a620832453a0861822a624453a08b040262bd2e435657a1c96c8d0008ed2386f0aa406ac460c00a749e98824c41cc32902a3b402591c37b0113a12230ca44822b60cc72910c04423488a441c69120e5248116212d62e2081a45001310),
(0x928704e7c24094c4a1b0007363060c600c61b0,0x901101d03d2b07a87982a07ac334f8338c89883083883c00600e043047003803602413bca410ccb8820d911437216374a0443da9888c57854c91dc0080ee6284933ca38022c5a1e44b422048e64958a7a40410c2c43d67020eb63525184848024b6352878c465480c73ca70916c925af40c1001c43099257a982096407b9863a910049714b88d1802f29d8a19922001610),
(0x84c710e7c24094c4a1b0007363060c600c61b0,0x29a00489c31001881ebd615000e90e1c629634c24209245841e003007021823801c01b01209de5208660b14f2a4d2388085c0116a64470c4c524af3b8260240410c2c43d6711952031cf29c27008613254c2bc412c80f730c7504e02bd8a4986220d724b2008bd0858e44725b0044644492f8820c5912d0418b90e2800170d),
(0x928710e7c24094c4a1b0007363060c600c61b0,0x13851c52c7a87982a07ac334f8338c21c89882883c00600e04304700380363cb2024c710c276292578a413000710c26495ea61cc92b142905e03282d102472bdc35b220821e44b42c53ca9348e20362092e04521c36c4104288e1956b8452d7a24351110049714b88d1802f29d8a1992200140c),
(0x2927069f460d4434061a1b0c2c06098c0f6000,0x5bc7248343bc01179479c4243ac43853c60c6a823000900600e0430470038834164c68201588c34bc51029c461d869020e5c50f2914748dc2885e01a431138e022144185e2882474a8b00496e6bccc400a430d0f1382c1c41271d897a880608c17a06b2146e3c94c4808f88c113b9e9628c400150c),
(0x291f06e7460d4434181a1b3023018e030c6000,0x16f18510e1c31c93e0de720d0095e31281aa0eb08e0cc08f002401803805810c11c00e00c687b5900488e5816408cad78988104871a5686c8000b9ac120c428c887c98d72e00194c170a203a64a2c41271d8a325e45ba4c6bd03040ca49caf1442e014c38814c13c2e00180a)]

set_option maxRecDepth 9999 in
private def d18_37 : Ds := [
(0x928790c7c24094c4a1b0007363060c600c61b0,0x8d04e0a70ac0cd1881eb0e308720520920a001803810c11c00e00db1049d0320ab5301209de520866582296bd0a1988d8024888cab711aa41a008adc32b56524410521c36a152710a08ae0038861324af53170049114b48e1ba20936065950a00120a),
(0x184e04a18940d8300e1b060f060c60183039db0,0x478c88d88750281140c48770e40073160a3916888891844864000c01c02e036006506f3b650429860141152169091c3124120c5681888e1260b6382889c1104829730821a1ed390a03406c525cc59e2290500831527a1a031ca04846242cf1639a6049e51c08c540ed93d0a6140600170b),
(0x215120a94f0150c4018e60c303c60208075800,0x4380251bc8ac02902d03903d00d03501d009011021006043047f830038032a9ed6480e345693ad035124d8804879c8e1c830024826856790e004a04d0a8723c00f8820c905622b848881241c03238470008e892624001408),
(0xa80f078f8581407580063bc00e030706073b80,0x34c258016b1429e006b4e01e81aa1a3d018e1923d421c21e450003005009021823801c419d0270c120a9a9021677b424114616a96813ce090cac6c5e672e002082d501e758c88009480b52f3ac620b64052ce343d27409520442e194103b1ae7916633a448820961ca3425a279e415002f4b54b4006c11600919ee591ac0814d41de9138626a5e75a241181842a6008bdcb314cf72e209120c001811),
(0x850f218f8581407580063bc00e030706073b80,0x1c50ae00d54c1a60691211ec3e0d262291c816106b22d20f001802804810c11c00e00c900458b728af309a979d68304031041240d2f3b54851de09052270c4379c2d5480b40c4d5052f3a24062dcf340112a48279e485a80168cce5c8892822c8156e045e69120c00170a),
(0x408f114f8a618200c3b0c18741cc0806183b80,0xed18d22c00b4cb00d6282090ea1eb22920f0077e0c01802804810c11c00e20c43039920992f40c4f60507919201b1c643c520a40c1180349e4f404430492673c2c40586481e8688e308cd2024ec7a04041d267314208d6a2c887881ae815495a2008924e00150a),
(0xa80f218f8581407580063bc00e030706073b80,0x348f41f06908f60a60648a78d3087114105107800c01402408608e00700616a96813ce090dca31220825872882379d4d4a240640892a8cb8bdc20b64052ce343c201386642ced48c4d5052f3a2400bd2d52d001b0468820e911253b20c8adcf3488a294cf72e208124c00140b),
(0xa0fa10f8581407580063ac00e030706073b80,0x3d43d8014a1241601681cc5a24c40e29841445e012fc1803005009021823801c418c12509e95a1a13a9ae1a4520a00e8022c91944494d0045d261ca9209e96a968904601352f3ad1208c03425a279e41500677a5aa00912099cb8820d491851a1520b52f3804533d8d802448accc2c889881cb8158d33e008ae4400160d),
(0xa80fa10f8581407580063bc00e030706073b80,0x3b44384841a47a87b0398f8381c82882c00600a0120430470038034ba48802263b1417a5aa5a003609c6511258022762002505c37a5a7100696a82f3ad05249cb041e66b1d104930418ec509e79216a005a310df201d6a6a02e61e492a811341c6549253820c8840a6a0ef489c300120c),
(0xa0fa80f8581407580063ac00e030706073b80,0x1140043139150638c50d40f4087093096116917804bf0600c01402408608e00710694306a38a01701d00153162888309a979d6830c011352f3ad1208c027a5aa5a241181d004931418ec519d2240113952c526238024c438e5249d1041e66b0485a86f4c82d01985911310416e00160b),
(0x10bc0a00eb1803077b004c018260300e1e7bb80,0x15019116122e00f62a1091ea10b22c10f1510ea001802804806c07c00cc0e082ac89700cf3bc125362120ca203d714b548104704b94601c8c42e07015667248c440e0920c44b9654ad4164807118704324b2a40671d4163c098c06b1314b8a64030ce200140a),
(0x4347903f8b8180c0c9b3019344c18187dc0000,0x1049138668c68b71f06860f58a40978a1845112800c01c08608e007106462c2d2be235006f92d80888816a4a6639e890820080a7131cf49100589a153cc3710830b451015927a401388a67a18e340123a92b7350243dcc314209242043c49198ae629b2344101ac87191f20444b2b580508e15a06e218ca4ad0d748f0000c438dcd12c2a00130f),
(0x431f90e78a318300e1b061c350c606030c6000,0x62d19048b71139f06a28a40860f5877097865046801200c01c02c08608e00700632290b4c80e6c001494487918e3b5727a81121865009833bd050992442c2a4824e80ca60b45101df260c82506004ba4833d4c59db22c4000a90b110ae30c0a1102b41466700a430dea0ac4d00160b),
(0x601f051fa2c064047830008f4c11e003cf7800,0x41c01081cc1e20e018b121187c1b0241841a45e00300500700b021823801c0181ac539e348824189a1221ee54803209cf43540904627298f448240094c6a1e33840449e008ad8f348a62b2494401171c82048236b14e796008a4cf62dc7001509),
(0x51f511fa2c064047830008f4c11e003cf7800,0x1e11c90ec0ef1ae22c10722d3e0e2e22f001802803805810c11c00e20d31041857996e3a62b641c7919a508c920298d13d011b58444802538835044e7a01269e008ae45799490a1ee5308710064102411b58a73d2772d90048b1301ac539e30892400130a),
(0x1446033808cc18c0107a1820f3001e1f3ef7800,0xca16e1eb17014c22120f1891713e0e2b12e131001802803805807c08c00ce0dc092d50490a2340120b94230ca41103200e30639ed4bcc70218b8944119480531d1810700898e901ea59c126a0af345217b99088c04589a801d6c3452f2858e7aa230112200150a),
(0x901f511f82c064047830008f4c11e003cf7800,0x7180110210393a04b88a0f8361c6248a80318b48b800600a00e0160430470038831314e7a0670808733e292c81062ca65c928838e08ae0089e45519e9344102c8e85b9206b14e78c224906f7298d1482402e0089da6525e51a9cf434520900218640231e86b8017b84d62c6a20c8a609e8905a000160c),
(0xa41f511fa2c064047830008f4c11e003cf7800,0x8b84bc0116a47344b051c4b44b8f834287a43b03bc00600a00e0160430470038031a9cf089b2020862c18b045476a4b1041924a0ce388834354e7864020c120b58f129c78022b9254679464139e86a8120802e5090d28d8431590044ee5a1263b96c80229914e58bcc08216c4850f729843880300160c)]

set_option maxRecDepth 9999 in
private def d18_38 : Ds := [
(0xe0290a9f030c3036018a62b01316018c0f5800,0xb78062868b70a78f48d48769130e38052250f58240f60808a08c0801201a06a07207a00c08608e00710666b0f0015e8538eb0449248c2e10a204864461d0b01de2724865b4657a2466b00e54009705ab23c6638c02785c93ad041440b0c92c220e9189a179e44580ac6a9c083d033414e896467b1a81a44f0b57221c0c548b1040460a0cf448ac6820a70cef0b92b911a0001c0f),
(0xe0270a9f033030c6060a1ab010d6006c0f6000,0xc7002a740b60c78868f48d38b70012f58f5007a440818d48072a18d50c1846006a00c01c08608e0071063901248890752caf4400e508cd62d208864710de4104124b86f3b56029d8d7a0460b9af724aa14026029922c4102186803ca972da60b0467a24572810634cf4058d029d0288ef1b56172640001c0b),
(0xe0190ae703c03306180a1a8c10d180630c61b0,0xf58c70e09108052022e58d38f48f08829140e39150a28d49160062c2803201206a07207a00c01c02c08608e00710600b1ab10ccf2b8d1024b20a8e8118b23c4024254b38a495822e284ca649e8040c428c6f426005308e6856d33920909e7229c0821ec1c9a70c969045a5118d1024b23b04a091e8041ca931a3001f0b),
(0xb051306784518230e03800532b05026b0041b0,0x21221820c44420e0d24462d2346456306014c5015c01881ab5435600481e89200a803021823801c41ad0d71a0079243104b1049463b12959e4e1a9100440d414811accf604116a5e5428e261823110b203da06a5e5628c218531049d019d6a42620916021a9c7001b09),
(0xb051b04784518230e03800532b05026b1041b0,0xa78348f58d28d50d1883803b140248d5910800c08608e00710611024d398ac53daf1102b6480a31010339e33a14b0822d4bca7121488024e891233add101d300a14b294e2706009262a4acf270d48802200b162518ef2b5d004871225055a4e2706008aa4500110b),
(0x11226c1181c0dc030a61500b013140804cb6033,0x30624615835e15c4541a036229c2c6392041fc1bca29631a31e2a20d82061e0048090003805801841fc1916c8a50710c2033d5128dae448044adcc9004309de8010d2895cd1c1a9931422840b70247418917a86b4b65022982005c83946a7c4043101288ce84b98f835325942c101505964c505a90096c54a046a420140ab92982025a1001c0d),
(0xe0290a9f17003036018a6230130601ec0f5800,0x5b872003171002969001542489079071c62c1288984b469c52460400902113c6a873078400d03d03503900604304700388303ce61b1a2704a321e407adc1688677c809709a1244282484961d4b518450a1f162401125e761223581487c4a693600615ac729e891a003358a740127a0a553a408198d7a00e4bce522da81ac8088e49385c2106438816a2312653810636457a0e38b4409048b4a98d894d2041e8002110),
(0xe0190ae717003306180a1a0c10c186630c61b0,0x43888471c68442470478469c6146a472c8a88b08a001902103d79400903503900600e016043047003883382457242d5a04628642624117ac477c809719a50920090d0f6b1ca202056b06e521e98804b914e6404223c96f8b8c0291ac0414e40e4f001c08),
(0x94610ae7c3003306180a1a8c10d186630c61b0,0x3a05b063801902983c00903103d53478c5b813478413c8acf8300600e016043047003883532487820519887119a58816990447098122b52e581cf42dac09043104cd2c4124ace7044cd589017242b698e22c52e024e669620909616c41074902204623bda688169904886c86c881ca8208e90d516400d00180c),
(0x94390a9fc30030c6060a1ab010d601ec0f1800,0x1130d08968d50e60d28e28e08052062a4807ac58f30740270022268f0907800c01c08608e00710678816d92502704477c409711630bc826054b90d204395163640316003110f6b02a114419356088dc439c4470e209052b2b1aa73d10048c5539e88024c699ec52cb2040861892e1b567906202c012635ee321415b48710e2970127234710484b0844b68d2e201e7001a0f),
(0x94790ae7c3003306180a1a8c10d186630001b0,0xe58770e6007a012d08022e08d18e18a48c58740268270032f0907800c01c02c08608e0070063549ac7a0a434064839409310f68d9272810290c809e468804e4b56480243635e85382b698e22c52e0044091e26725ab0896d2a5cf018e419506801ec9286403d102b54e6006260486715af00190b),
(0x33810f811f019c0103a1c0070e07070e073b80,0x9460f7358b5250731483104014c06007c1a35e01681c81e8068dc0de4427c180300500900b00f011021823801c01a18168a4051c697c0060c483289c47ae006b906394a47ae008b4cc7250268d6c91d40315f222e0d7022940d626aa47601ee88a0091426198a4939b15bc10011409),
(0x440f0f811f019c0103a1c0070e07070e073b80,0x2d0314b403503d8bc80489cf8300600a01201601e0220430470038033a19212c604b5442c16f045c60b58978d071442d0250c19e4168a2a7020b7a8c2204ad8820b91106494624bd0e6482a018a4935d103d70001308),
(0x900f0f811f019c0103a1c0070e07070e073b80,0xe40b5c114e1af1a700f60d22e2012273e0c01802804805807808810c11c00e00d408856c495043ba008be44194266c4105c888324a940d626aa47600624bd0e6482a019ae045eb91604001606),
(0xc00f0f811f019c0103a1c0070e07070e073b80,0x8ca0f7358b5250731483104014c019c0c1a01681e81a812c58006c027c180300500900b00f011021823801c01881053d0e605a34316388124534e3125c77a981401c082dea308812be0063a4130ca21892f439920a80962c111b647521b104172220c92a50358a2061e4a011309),
(0x16716e71cc1930121a46043231188030c61b0,0x18f22a1cb22d1ca1c716522700f40b62900e62c04e04f008402406401803805810c11c00e20c88886007ac6d71d8e2bd429062022df21a22e6820c49c0a68a458988d715eb0447041c46795cc905403892e33d4c04825309216aa4043090048714356f71111041eb68e4e00190a),
(0xf81178f1f019c0103a1c0070e07070e073b80,0x7205ad7837807a06ad38371109f0600c01402402c03c04408608e00710611a62873152008b0048915bcce699eb7362091604744107c882284c940da25b1479006261c3203d11496009122b799ae001407),
(0x3380c380201d638003b1c1c7f1e7070e073b80,0x127b62e831491882b41cc520029c3003f9460f7358a498a45a0e3104014e051d8c18022ba201ec603e201afc1c1a3dc45e3ce40225e44234e0e200300500900b00f011281801815817818f0b5c7224c810469048f0645c7485e29018e1a00783d88205a228181489a381ca803a0989c6509045312516ac0a83ce81bc4d7480c498aa3ac0d8122f2c1f26c4c450163126088b241700c5505608bc8d81a0f8b54091564021b0d)]

set_option maxRecDepth 9999 in
private def d18_39 : Ds := [
(0x2b81178f1f019c0103a1c0070e07070e073b80,0x25183dcd62d4941cc520c41005341801e05b16007ac7801a06ad60e08371f0600c01402402c03c04408608e00710647ae006b906395071343200d2a63c116b98609444339af5c412240a3121c98818a904a6249cd8ade083a2083e4411865011407),
(0x2a71147f18e1838103ae00077000e7efc00000,0x9460f7358b5250731483104015006047c1631e012bda01681ebc239201aad43823d80de2dc00c80300500900b00f021823801c4181491ac25710e608a261824f53983619e5881419080a2888e32c271b0af30083688e14b64f58205418e62494500d62485cf92620805023862053dcc38903080451a54f238c83c8107ae2d7242323d4c7144600c4571a209058a01180d),
(0x29f1147f18e1838103ae00077007e0e1c00000,0x128c1cf5a9ac4a0e62906208029e030719460f7358b5250731483104014f00638814b8e018b9645229c3da01680681ab823ce3c2010ad43580dc0de00c80300500900b00f021823801c4190076214d5992508865628d2244076b8d00492b7a1420449261466090cf580ad19c4808c8f531c5118062a14762e446800d410ec5bca930023208ec719e5021c09),
(0x2bf1178f1f019c0103a1c0070e000000073b80,0x4a3073d6a6b128398a4188200a880ce065183dcd62d4941cc520c410054401f02f6006af68e08f20f08e2001a032a58d6037067804a00c01402402c03c04500600608608e16392f50a4088cc5926006bc8e58c487262062a41314ef4c00b6c8842b4e6721eb8004c3c40a7a029190054982d721e7021807),
(0x98618661c3003306180a1a8c10d186630c61b0,0x1d4b43a083000963813413c82c784138534804f8300600e0160430470038037c80b53123310a50484679d4b62441749ab8820538dca636008924813cee4ada60940b0412e79c62604c0905e51292c5a083935915400e6b86221e280820113a474c16d044416c8eb881c981103939500458d00150c),
(0xc00f2b811f019c0103a1c0070e07070e073b80,0x350397b48a883000d0258b0f8300600a01201601e0220430470038034b1626a812444ef8018e90483309c082dea308812ae2053647220a96c40c5c905498ee8014f904a230ce088daa4118b4858e3c0037888a4a04d1ad923a80a62448802438858a11c710c1324212358a2062a4700130c),
(0x94618a67c3003306180a1a8c10d186630c61b0,0xe60072052d08062a48e08b7007b038f19159f0600c01c02c08608e00710690c80b1162f399256ac0f38c2a1044091e26725ab7c80b53123310af5a82c49885181cd90e20808874220438e4e635511052659df1048a1115c68812b91c8d63951041121b9b24441008c4411dee344125a424729ac88203920e2334b102d320a2009362a710e300140f),
(0x94398a1fc30030c6060a1ab010d601ec0f1800,0x14d16e00d40e5aa1cc0075a51c53e0dc11490e818b1e600444e1a104d0e3207001803810c11c00e20c0113ce54b88d1844488d3201deb382236ac4e0a12834810729a58b1cd91620804c243c125a989310a33a5c4880480b568348106b1c58a8411b891048e95856d1b92090a27340112c90c729a15b48710e29700225b4697100f3a4e468e2090961001b0e),
(0xc7129f118e1838103ae00077007e0e1c00000,0x7c1b840c82dc45a45801e806c4e21c21e18201080300500c80900b00f021823801c41a0f222c054b5c63150a3b1722340c184a2902068a84c748238022a78c500454f905cc001705),
(0xc00f2a7118e1838103ae00077000e7efc00000,0x1e91ed22a1c900e5cb00f40340d62c006401802804805807810c11c00e20df2031d01a0470a5ae9022f5a0873148962e416aa2e8014f9050338885348115a9ac498ab6254d91220628c12c0921c44c5088388205918808a9ab61ca9318a358a209118a00140a),
(0xc08f2a7118e1838103ae00077000e7ee000000,0x7c1a5c396018814b4e1d629c2d431e3d23da35e18200680c8c800300500900b021823801c01882f61d5200dd02998a22c510b4011ba0061caf508cb64889536202ba0053e4138d02315aa4b17224401008a34a9c439804718e50a44b194c268e205124c001909),
(0x700781f9e00c13010626003c3c198060c319b0,0xd28928c18e19150a79158023148c28978e3806206a073f0600c01c02c03c08608e00710628024d5392162d8d93920818251058b2a9a970a00314f2424807b627235e8182467144b63dc90343050c8792191019c5140120b92c5b546292434a18f044677b8b201911209c95356c8064000180b),
(0x9890561218d6030f03c0018030381060c19b0,0x4b883883c7248847187a443843c02901902d40403903d00901500d006021043047f8300380323d886b8111c0a64890a706279004a62ccd3c8310216e51de61a6401bd882480d740a25b14769a41801260a04e544f20292d409e19022b001908),
(0x6190df923316c001e31810300de0060c319b0,0xb6270ce18710c00c40640d40f40940a404401803805807810c11fe0c00e20d079016c33471218a7021e38aa4b12620835cc7c8274186562e4089166044722910a389ec905316c00e001506),
(0x5610fd921b160c0f03c001300c26064c361b0,0xe48f48e3806246046806a07207a04202a03205200c01c08608ff0600710683c96900cc47288b628ed3487101c8e1a5608a2465a5a823c72544041824a8a16969c458820d73032788b1041cd931e1001407),
(0x99907f92c313c001e07833000c06060c319b0,0x33833c62469c8a403d60c0310358946a423843c01102102d00600e01601e02604304700388348da6510ec44801734ab8820263c2d726008ac4f61d0a2a5e469a4020d123b0cb48147416465a80478ca64a14f2441238971041cd7864c001908),
(0x5590ff1386178003c0f000700c0e061c33980,0x1dc25e30a38a3ce35635229821a3d244e01ac4a01ec5619c21e01080680c814803021823801c4185ae58e2078a0c140120c46e6bd81734e38818283ce9720af248d10156e51d8691220139a51c4100bd8b49c056922a92050048311bd8d70a009062373d8d001a09),
(0x4c308f0001e01e03fc7fc40701c0e0e1c73b80,0x3c47a88988387108c08107a08185bc8a07284c401a02201202a00a006603003033037021c923ca3505674c14641644880c744930544802a50a02e2479e465a8a023cee449237c151709a160071701b07b03210df093a2c0880d001708)]

set_option maxRecDepth 9999 in
private def d18_40 : Ds := [
(0xb00743f102b180710c2c00787800e061c33980,0x1691a916e1850661e70641a61e50680055861e922a22322b1a81841ee00740d40c40f7e0c01810c11c00e20d069162070ce44898b0406f6aa4112d88534700bc015b130035421bc4f1820a6c82c5894d731618006f4b8f22accf8810729a447c58e024c48810c748e32886f62d4d90600001d0a),
(0xb08343f102b180710c2c00787800e061833980,0x14e1030661ca10b1452220cc12d12f1690641440015e516e1861681a61e90c31851a90aa12b1841a81ee00c40740d40f410c11c00e20c300484f1ad8a6988d2a189900672194828dcc8824262daa78e41800a4799cc4a8f2024c089e456910e3a5882b48f048c36c4320410232dc9522408bcab20d910c8103088a3150c748093c489734a879a4758070044321316d5058b0414d1be4200240e),
(0x81518129650188c1182019b060c1880cc441b0,0x1150c2826825801a02a04a03a07206a01205206203202204207a00c08608ff06007006a048ef62ca33122b4c9cd10e0709c910406e629ab08a458012d72cc46a907901638304e42d2f6982500451440125a5cd4858e688e88820f049c859882184a2521c17c8d1024b0044c263a4100170b),
(0x8055802b630184310621818c6c08606f0110a0,0x40801cc1220e19a2dc1183d201881480880a81080680c81e821823fc1801c01b8b019a245a64843985244121c1282c066891ae9254b63cf2044500a4d1039a3816484b9a42c012444c9244c38158e92103801c54c4d223891024c891603001509),
(0x20270299a4c100f290207ac043d0066ccc6000,0x14c1a41641e44c01cc1000a804812803007021823fc1801c01a0f0045ae929ec531f27362081d0e895063c24c4a9c58820952d923298f7362091e0820c2811df2025af6ace240e00910c51382c5c93002d300188590622001109),
(0x701982e7a8301c0121a181434c0186630c61b0,0x1eb5220e35e21e30238a30e456454004c5001cb82010b4a00c81881a80300700b021823801c4199ee9012b0944d388cc2a9320c4035364e4400b6108a69d6c03870418a2905a7025cf3a545644121202713d8652641880c51342b4c8117920090d0e6ad8a001a09),
(0xa18b0ab9a4c10cc298266203730066080319a0,0xd01d1982a87a8624f835bc6b072c2340b88908188888200430470038031a5e641407249650488931dc362c4181d40931ee6acc770e20216496bc103a143110203bca86ac430900358489799053b8d20458b52605532458022d704cd10d478010193c8b6a5e54486700de96ac24402473806222da9415e33a0a07a4246ad8e9062082445520075b5e908c44082031290c7b9a0591c3399057a4d1048ae2312a58a00905487358f001414),
(0x2a71053f4c6149840394c2071810ec07c70000,0xcf20d12e0055e612c1e814914e16f18b3e0d8106c001802804810c11c00e20c4334401715e4631cb898f203d30008680ad4f2b08b6a506900e4814f0048cc6bd6e48c447162092901030a723963305231390c53e41880417201123d4c18411439ea60ce200150a),
(0xd047053f4c3148c40994621318126c07dc0000,0x14e14912e16f16c2273e0d231e80ac0cd0025ca08916308b225001803810c11c00e20c68484856c55200d4b2b62091128639618024979cca009a14a0c470c0c23c662a44b08c914a0122b54b2896a0050c23c664bdac8024b71c411b88f548a8008a65310e905e0018871b1a2485664bd6e6b20091c01118a978d847114b934a94440300170e),
(0x2ac1104f4d814e04039602070610e306183b80,0x40e25800e81ea1e014810a5401a818806c5000ca5c012816c1c7c1803005009021823801c01b1e99022b710451864f10227619c113d4c4397100c8f4b971040b2611cb7a6208164c1a8ee344121202a4381138a4380462629c893e200be20832440b865182271390c53c23119c78810192820899cc53c6413a208324f1904500190d),
(0x1471d40f4621160503a6010770020606073b80,0x117917002ae20f3006263844001a07207ab70052c48b7915805bf0600c01408608e007106071d48789a3584051902b61d4f730127a54230c816ad323922041a0d8024b494e6411ab4c906880e480c48905e971c1110d0f4b8f1048294481138e02684208b0e97b4481bdc32896c92a2000180b),
(0xe805090f054412c14c28c26001d04c01833180,0xf30820e39079068348850a48d30e50330139070b48c08c40c50b20b2916002a03204a05203a02201a04200a06206a05a07207a08608e007006b048451b921221a09092c59c660898b70da8905e0138686ad92005ec0486e785025344e1b50f0c80c5806e32d8243c2d340123c4ac2292651644624113c00e1a82f1358b428e5925843401100260b),
(0xf005090f054412c14c28c26001d04c01833180,0x1a91ca1ab1051a60251c716910a1c51641cb0291e61491ea0271041650661a720c20d20e22100540640940a40740440340840140c40d40b40e40f410c11c00e00d8d41c6e1482f02c656c41220509311857a64050e0c79d10049aa3388a5c10693ca08896c9002f7350351246882054a0e68024a695e76258d50e00938c7781c3505e26b168002b0a),
(0xe805110f054412c14c28c26001d04c01833180,0x828530c50e38128d48850e28b20c30148f30a48f50138820b28330d3916106907110802a03204a05203a02201a04200a06206a05a07207a08608e00700610484970cab3b5a0908c17a467638121158b520e1402422386a795625b2400bdcd40c08695e113163704121b9222aced292498820a3a0cf0496c208c850d30044f2218ad501c3505e26b16800290b),
(0xf0110939011c033141a81a6007138c060c0180,0x6b1041e39041c3142de00aada34a3ca30c3463d04180168c2142202004ac201ac0201c81881e803021823801c01918b78cae921a0106289006629d64038c379d6d4300f1a8ae22d8d414126a06f0904b221a57316f1c8046a18b2ba401bcd0044f24a82c105323441059c4a001f09),
(0x281f109f15418300e03800a013c1e1e80f7800,0x1170d50022063160740f70b28f41f0707113917800c01401c08608e007006309c046b98292d49799c592200884023bd8e311a3191a7638520bc062be486c590028c86c0112b14f4a5c5928f05c408438af88207325420112309dae62c4b6482e69c602056f3b5c40094300140b),
(0xc9113039011c033141a81a6007138c060c0180,0x41c31441e0dc30e45835245a30c3d4008b4e3ca00a8c2142016ac200481aa0201081c81881e803021823801c0188303c8115990a4c01252cef138265360c4c9f101c2991a008ace251a2081e4950582231686b8b21bc0519971049a2605681102e2c8700110d0b16578dc0001e09)]

set_option maxRecDepth 9999 in
private def d18_41 : Ds := [
(0xb01f489f15418300e03800a013c1e1e80f7800,0x107802a760870062860d50f71f06838558b68728f40a70a7800c01401c08608e0070065918f05a1a95444e69deb090121918e69de3106401b16f3b4520900951e0e2c96804443048246b987785e76b9830110254011348ad43d231024121dee6ac40224613b1cd5856f3b5c40094300170b),
(0x11860801ec300c305980603c003e1f1e3cf7800,0x3601184183022e029829c7c1a9e2a200300500700b00f013815801a41886c8824e585e4209710bdac1c803135e464640584627b58e5c824004432900f7322b191af145720b808502474c226714aa038c9430ef8016e7b58309202001309),
(0x141f0a1f8cc100f660098230301801e3cf7800,0xf40c60d20f00b62b18e2293e0e2d22f001802803805807810c11c00e00dd23a50a8c0ac300233904b4b14f29a4e8820d424e35a9e960a412006c6ad4f1482400d6d625e290480440113c9cc2bcc322d426264178020194824adaf50c896094b905a000140a),
(0xa01f0a1f8cc100f660198230301801e3cf7800,0x1102d2306044b88305b8828f8383483c00600a00e01601e0430470038038b9093aa50330a22064c4bc0b50dc6628e5922208046e688806256a1024f1b5890a8868824e8250a395c7330ab801098ba20814cc49d483c41274166415837a96d60a41200ee8a90082ccc2ba20916093a90600140c),
(0x981f261f8cc100f660198330301801e3cf7800,0x1c922d00d40f5af00a40c58e00440180280380580780980b810c11c00e00c021a08d5a82978c4c52da97848062de20482821c6a4c9cd044652190793a008bccc2962083a47519281894f4b1b20900208ca4029ed5a5c7825008accc295d15981051d2800140a),
(0x16660801ef30000f807d98330301801e3cf7800,0x14aa0018a823207c1b9239600b00700500300f01301701b81d801b41840438a1152d2c091514b1e3148087025069cac32cce048ad51e084906a5a622905e02b412838e9428d0701286956661e0e048ed615065c1c0599a752125001309),
(0x1a10610a83c0190c11801183c30d8678a0019b3,0x1058f18378f39068728578a81171048b88e28d48478570107f06539020b50d18e88d20a70f29051158788980b48c4023000e016006107f06a61a5148c05590ac31c917a869010656c412524cc440f27ac400b9a432a497c403816297114c3480b290702a5ea919a0895645198e04924534a93320090d0e6ca0712c207b9eb920c78080100250b),
(0x807f19f18f0003f67c183b070e0700e1c00000,0x25183dcd62d28398620948a0054c110e6e6ca307b16a4a0e6290620802a40807f00d02103d6380310197ac50451cf8342400600a01201601e02602e043047003803310a3581e811c23089b2040c97a94d902090c44e19006715e81302b621f259cc02b887430cb901c4894a4320125bd833a5d20c4103b50a315f20106c12c2f219a500d8258404519251a04708023208ef5192502160c),
(0x8c0f18cf878021f6339cc1981800e0e6180000,0x107007b07802a052a4116032001a74050912001400c02403404408608e007106b18640131e651c016286b218477ac127998170ce200465121e72194021d4628d22404622ac8c5482f010a87a6009362a001507),
(0x987119f18f0003f67c183b070e0700e1c00000,0x3d00d30401942489c19001201600a00601e02602e04304700388313d26184b0234052482600d0f3896c2b8c09110f38c4a7a600936212988f02c6811c230aa497c4026c001190477a8c928c4a045e99060d001208),
(0x16780007e33e003f81fd83b070e0700e1c00000,0x25183dcd62d4941cc520c4100548033e317806201aa3915804282003284863800c01402402c03c04c05c06e076006d06b430a7901c469a0e43ced52d2c918b19008360961011464946811c303b48e0312b520e85a992819c56802819c4651524011507),
(0x8c0f843f878021f6339cc1981800e0e6180000,0x8340316bc02d5204988b001d38400d3a019889000a00601201a022043047003883444104c8c4395c522a20934697a1008a92169c862880b20d8a304ef4264e88204394c31156462a41780043a8c51a44809e0093a2b43126001608),
(0x9871807f8f0003f67c183b070e0700e1c00000,0x83403d88403163831c42401902141089c01201600a00601e02602e0430470038831882a902256992c43e4b39805710c57c8041b04b09d0c32e4071205011464946811c2522c6c900e643d4993a2080ced40023208ef51925001608),
(0x12670d998f0103c0e1b661330cc1860c0001b0,0x41a45c39818625420245e10a08e00300700b00f021823801c01b200715e9688c10248e18545418ee4894190207620299304081cc82ae2069d4f411c3182255a9e869c8a8824b239a819c05418ef48c440b5e65962081243001109),
(0x52070d998f0103c0e1b661330cc1860c0001b0,0x14922700d44f2251010044064c3047001803805807810c11c00e20ccf1c08c8824d2852f415c280187604b2339e910206289a18012f93164434ef5487103da460e0091a251c412590ef435450406c0b4464bc467142f4c012619a460e008be4500120a),
(0xa89913878cc10cc099b1e18330c1860c0001b0,0xc6804a012950f08228618b71f0681914107860842800c01c02c08608e007006a8024b334a470dab428f00486f20105618e21a4817282b4c012344a2045e9720cc284011b082399e54218788249789a120ccd2bd520416058941239e6395d1049266142a129c44ae209160600150b),
(0xa07943878f0103c0e1b661330cc1860c0001b0,0x45841445631a24a1923c209e20610e00300700b00f021823801c019066801653bd0d6bd4c2400b30ca663d2590202684cf2c0126888118c855994f8024d4022372561389498824e4314238401230622a0c77ad437122081e48001209),
(0x60711f8183e0c077e001c0380fc7e0e1c00000,0xf40662200c40346b00180280480580780980b810c11c00e20d2a8b98092cef42c1149de80b04a644015a468129e31196579201680c3704a20409268c4c6ae008be41001106),
(0xb06143878f0103c0e1b661330cc1860c0001b0,0x2d8288840294947ac88c21478413c01102121c00600e01601e0430470038837c01268d8b290c110229938c829c01230622a0c779c114a0ae188813a04a0ad3274407045687a82410de65948c1c9b0028876a20090e2b001508)]

set_option maxRecDepth 9999 in
private def d18_42 : Ds := [
(0x1f81207f83e0c077e001c0380fc7e0e1c00000,0x1171178f4807a06204282001ac0863835802402c01400c03c04c05c08608e007106402dcc3242819d2a5b58009de8118921b811414ed540124b1cb43cec5c90f0406912843934208b0ab325477a010231cb314671383123402092457981168d4879d8e5c8104944e098608924d00160b),
(0x48f1243f89e01876f010fa0760030301c70000,0x7b483801d5185bc0153a002500d4848a84981a000a00601201a0220430470038832824e22961388cb0408c29dee41861921a0894447844360228525af62ccf3c00e4c903106408952a4356c9020873ce933d3204503809810897100d25411e3125a853e4188001114666a48852d8679c107208900160c),
(0x980f41f183e0c077e001c0380fc7e0e1c00000,0x8464e7b16a41da931483104009d06740c5445a0148c8010818b0e21600900b00500300f013017021823801c018c2080a4b2bccc315a12480e1446178d22041ac22d899054081de85808c32ca3408e1640127ac6a124288824e3994549001190476accc2a92879e008ae4c011309),
(0x8b3140cf819c3986f010fa071800e0e6180000,0x8b08346b80358a800d3a00254a852028449801519000a00601201a022043047003803215f002961435297924562968040430c811328ed70c476994e90620028e5310490a06552c296a2047812852cac249f00354278e0091225001708),
(0xa00f41f183e0c077e001c0380fc7e0e1c00000,0xe40640340a58700840c58122b2243e0c0180280480580780980b810c11c00e20c43098126b08b2808c32ca3408e10046411dab330a74024e899454906192da0819e51316879e008aa49001606),
(0x180b80606300c5335618982c00c1803880c01f8,0x39a45a3a20189120209c21162542d821e22008a02288e01080c8048030078098018c1920a91dac78cae2a6127ac666808763e4e8280440d4c7c4f2011c341dec94144438037414b3b58f18081100f19216a4b0112a16a334490a56f896401988d73d923b550180855be4980c04335cc7c950220603bced941457100300170d),
(0x86078187c0500c31818a7ab31316018c0c4000,0x158104b881882433863c79079823489043411011810c11403d0090060430470038033bc684c80412c258a8666c90e640c5935408058270d6e910f00353123527744121c1620488178d4941d86748a88022a6b4a460cce044303390a6c012644ad8824b81d8470d90049d1534ab30e0093a29291ab00170c),
(0x85478297c0500c31818a7ab31316018c0c4000,0x22722c1c60ce1c42031a61a43e0dca0e81490ed14e0611eb0024430a1225001810c11c00e00d8d5450e800a69006639488709a172ca96c410230656aa261b02e04083938e9689618b1c8899650414d8b64558d8471e07491e390222585457c012604c2435652401163903616408355133901100af919283a9d1049b023165194105342c199c800190e),
(0xc199a18730c053351e081a0c30d9860c0001b0,0x8b48388248a830401930c8b059c42c61c43011402121400600e01601e0430470038033258252cb10c0058c9895a826141922446b29cc882a067164c891232ad428022c30d2463e009290e38dab7c4124a04708c817018f29cc85a4ad344100c8483bd8090da4139608b4c74b02511a00916244a96c00170c),
(0xc0f030f061c60714fab389858030c06180000,0x81c0352b801519081019801d3b800d3bc384039284890898f8300600a01201a0430470038031848b2a55212002049495a0e3304043a0c51bc4e09dae919714bc100046513d0752c8311d0652641581cf93600890c53958e9115103d10001908),
(0xacf053f061c60714fab389858030c06180000,0x5bc4388307ac8b47187904b8710f837984247a82b83bc00600a01201a0430470038037364083d313b0c4514489022160d0020ca95382c1280511168605e3836497b9713b0cc7c811729a4814622a48b4482a00c4651d0b486403adc36c8104bcc55386c901e48a0011944f41d4b20087418a3789c100170c),
(0x93f06cf161c7071b3a4f86026030c06180000,0x158a400d438718790f834a07a83b82bc00600a01201a04304700380363e209394d340ed8016e9218579061148093a0cb532204be4a71da610c12584892a9001b961110c8395ae9020f444ac20c475990a90520104a92291258c00089834a96641d6113460424aa20087418a3789c100130c),
(0xb0f06cf161c7071b3a4f86026030c06180000,0x940b40340550e14f0643e0dc60ee22a0a1224001802804806810c11c00e20dec9022e540cd38c22901265a90773e44882076b0a008d427a48629c413acc85492302c2268c054a144010e83146f13822095245224b1800372c2221907295cb7a2208124d00150a),
(0xe0f06cf161c7071b3a4f86026030c06180000,0x20c00b40858914f1e410e0034af0054a1228064226001802804806810c11c00e20d491303202cc33ba2043e4d310e551a413806f1312e69245621f0045af4488c2820e8816268c2552124104a92291258c0311d6642a41480043a0c51bc4e0910f93971041a500160a),
(0xe0f0b0f161c7071b3a4f86026030c06180000,0xd60c6802a57801a870a78320331f0705050870902113000c01402403408608e007006b1c948008a9204412a48a4496303e2093a0c29887010e83146f1382209d6642a49180011a84f490c53be2093a04334e5001707),
(0xc3811c0f381d6380e38fc1c070000000073b80,0x44a006a4801281680c99400300500900b00f011015021823801c419d2f0410571246314ef4352a800830c8e2039686252833cae248f0014ca7ae0093624001205),
(0x2c71438f381d6380e38fc1c070000000073b80,0x9460f7358b52507314831040154061c081c818a4800681680cac20128d418e00300500900b00f011015021823801c4184624381152587186476022a72c493bc88901c58992740dc08902f10c4952187885c029890049a9521602352629d6853d281904f0c4ee0206f0a44089e4e011509),
(0x83f1438f381d6380e38fc1c070000000073b80,0x7307b40398b883c0310358b402d1a800d01959058432800600a01201601e02202a0430470038033a504049ee28cc62c12d0496f510436222092dca0a0ef0b52c2b88041d239002f119ca6c810595868910793d2030ca222d9204543809a129810249af5a5430c982045cb4a8074990a78483290063942f5a149001a0c),
(0xc381438f381d6380e38fc1c070000000073b80,0xd40340952406a00b4064ca00180280480580780880a810c11c00e20d28388120986f72da49158654011315525be2d20203106209290c4ad2839412239e3314ca7ae0093624001306)]

set_option maxRecDepth 9999 in
private def d18_43 : Ds := [
(0x76017015e02840521826030014d5826b0360a0,0x4140d81da09629e0da19c04638a30c11625e41234235038e39001881a81c821823801c01942e802295bc47598232a20078a2c0486e6984a49171049f0184c7438122b587508895947279cc1802281be462400b545e33c9660822883ce392ca80c410095f238a095822f802468a8a858cb0049f1498eb08e2092e04099e800180d),
(0x74117205e02840521826030014d5826b0360a0,0x1050d38d40e40258e30410e29149118a48e3897806206a07208608e007006b19ccf244280408892d408386d33812335884a84478ce6882014256f5aa260a0b000ccf22d5104072414114adc179cc2495b170640130e823dc333560829f0048d15150b1ae2091e0279501095723a600889e35a9e488206920ef12d300443228e0092e24099e800140f),
(0x984b9847c060c2561186030014d5826b1021a0,0x558b38878b40f50a60c20458740778c28f4836827101808608e00700665a8430490f23140819ac4246e230c57ac6290480736268010951c845164d43871040a0885cb4b4443b545939090449069512724878022e2264d4155004550049b11b9092162093a026a487720b26a8e08122d8024e8950951dd1048f01212d2b60092a237212400130f),
(0x2456212e423d2336000d824c6001e80cc44003,0xf30440470f5067876803b14038862008a87048103057912888905051804a96815826000e016006107f06d2164a40466009f02c4cc4a8125c1895448f71d605c4c87b8b24c00c80de48aa47701a85488510c20320a493563008c1639483c4901bc0d19a45209410208a449ac30023128669358500482001c0b),
(0xc21124c12a104340ca0b83c004c065030341b0,0x6201a03a05203206a04a05a04202201207a07200c08608ff06007006163dcb43602901eb390ad18402344436c02b448ac286408bd0b3c0425c9f1041816940d4ace42b9ea304eb715a293e2012dcf615b00c80163dcb434a280045721f104032389874360093a2100130b),
(0x24c1e0872a104340ca0b83c004c065030341b0,0x9460f7358b525073148310401550610891c25e01880c81681480e80a81081a80480881281c81e803021823fc1801c41a4d15481078ca41aa269020823129221ea8824e80da09396f618241490b4b0b010c310b1ee5a1a51440272ce19018d8bc4e2b50f044323896e7b0ad90620121ee2b0f10ac0243dc561e418804e5a1b10482f60440936275b98f01150d),
(0x998218603fc8f001e0078333ffff000000000,0x88458c81472c6b061c7048c0f8370c61423868480c43489459c34401601e00e00648300302702b314e44404c04862438a1392436808571c660c0121002b10da471de83a0861b0522ac02095066922091c078a0ad33c4c0bdb0931d102969001a08),
(0x15900a750c12050853051054c18026b0360a0,0x1c722c1ee22f1e722e22a22d22b00240540b40140360b00940c40840e40740f410c11fe0c00e00c7004909519ec20e009212d7b086440127994e230658824c13527704d00490958dcc231c181d3203cb1001a06),
(0x25900a750c12050853051054c18026b0360a0,0xf4107107905106905805a01a00a05206a02203204a06204207203a07a08608ff060070067585055484d045f0049095388c1a2009308d78dc63c4126898b2a826802484ad841b951040f2585af422079446e53dac001807),
(0x3181022750c12050853051054c18026b0360a0,0x9460f7358b5250731483104015606088bd03d841c1de00681281680a80c81a80480881481881081c80e81e821823fc1801c01bd493c41220861440127348c31d69704c264412795f004512530871917244410139464401233da4638704464462de61b9e39222080549222009316f339a7011709),
(0x4e062c861d0c85448630183c2006078a0319b3,0x21e21839025829225c1543da14e38c2861e235e24628a2200d424819a041fc1c4e3881c634a22228c3d01d839e41c45a260362041fc1801803805820a61163499c50452562c6821e1063a2441a4f4800f5448d1b8ab33e2e2c1a49010603d266386822e0c1bd31900a43400c544873246b2c1e9331c391100040ef1a0ab626208a986391a3594cf5448d1c8ae030682452f900f0298ef1b58a04a312a06f3c2406b00570dea82ccd22d2d92901008ee002711),
(0x2272d8150c12050853051054c18026b0360a0,0x38e3ce3d031c1de3dc45e00280680480880a80c81681281881081c80e81e821823fc1801c41b9e524810608e97452b8224c23ccc8a5b0449c3799f1049105388c1a2209308d70de64441262de6734e88824b7b5ca21dd0049311188c7b200926257986e001909),
(0x12232d8150c12050853051054c18026b0360a0,0x1e21e71c822722e22f10c22322622d00d40240140540940440a40b40c40840e40740f410c11fe0c00e20d71049ca31c82426009304373ca13c412409ae5bd498024f28c4c70491049105bdc333c4881c9253811001c06),
(0xc085318150c12050853051054c18026b0360a0,0x42517b9ac5a927414c2090600ab000965e11e32241c51c61ea10e10f1e81cc18e18f2062281ec00440340240540640940a40140b40d40c40840e40740f410c11fe0c00e00ccc58e408b9a540c8132932045f0035e5530430a0ef902071890a604835a54692220839693c01231482010e35bda25390c19512045260b511049a462c6a33e009254e1902201230a),
(0x52612d8150c12050853051054c18026b0360a0,0x128c1ee6b16a4a0e6290620802ae0d18180481800980c3b88148ac88480888c43043871c7203bc43c63c73c02502103101d03903d0430470038032b0460ba4049e0a88248135e722d2c204cf6c06e03d82405ca81d204c0126086e7942a8824f58ce412130049e5205cc12600938657b086544124056f68cef10ce988081829f104950408811be2092a072086178ce9510311200f21d2a18a21401f004931610620be009262e19022011c10),
(0xa7d18150c12050853051054c18026b0360a0,0x25183dcd62d4941cc520c4100560002b316117115115916800a01201a02202a03204a05205a06a06204207203a07a08608ff06007106361031048c943d52044f0409a15c969690b1119d03441270d6c225088824b1b946690c4641c3922204c46b4a8d2441a44441233da46386e8824462de8499f10486e53109236209220c58d4601190b),
(0x227d18150c12050853051054c18026b0360a0,0x22700a40640340440940540b40d40c40840e40740f410c11fe0c00e20da782240885455c6467ad4e821a44298d7ac6091e276b82b60a2041580895096b86f322209308d70de6444125bdae510ef045282314e19951049107b48b1a2209316f339a74441270ce47998d88248831635197104910734ca2222093cc71b08e00130e)]

set_option maxRecDepth 9999 in
private def d18_44 : Ds := [
(0xd1812d8150c12050853051054c18026b0360a0,0x9460f7358b5250731483104015c06900c6506394f5b52839046194200ab83085632831eb729a941c82198250055c1241728c18e53d6d49d02214261802b4082199460c729eb6a507208c3284015a04103c6507b9ac5a928398a4188200ab8149865183d8b735493a0a60886400568084a328c1ec5b9aa4a0e628c811002b4042259460f7358b524e82984120c015a00924ca307b9ac5a928398a4188200ad00488e5183dcd62d493a0a61048300564004b328c1ee6b16a4a0e6290620802b20022700d01501900500901102502103101d03903d043047003803484c21964c80229194817c410609e4629221c02e03dc33a44c80480489917964e0820f610e90ba0218124645e69386083dc14248c80c407b04848dd02040e798e9132052012f28cf0039820a5e60a2007308373ca849190308092bcc2610100b80241487329cf5a6009322e098654886e54011784890416c215ee199857b5260c06e030cf6a4a3805c04c012645e519829041ae195ec21930049d1798851260093a2c218450c1018),
(0xd2012d8150c12050853051054c18026b0360a0,0x44e45021831a1de1dc1d821c21e00480680880a80c81281481680281a81881081c80e81e821823fc1801c41a6009304373ca14820b608cf704a98024f28c4c705300482e195e26014c10ce96bd013a8a890221589a8518f20448d1ad300498428dcf3260090dc1230cf001d09),
(0x3181d18150c12050853051054c18026b0360a0,0x1e11e21e31c52261e91cb22b22122322522a22e22f00140240340440540640940a40b40d40c40840e40740f410c11fe0c00e20e4b1948d8a8c8800871aded129c8018e35b1456b912514626c57038629514629120f0a62093e0e19022228c35be089023183865248465a63070569918442922093a0f3096900220a),
(0xa186902e10a182b20a26030013d6618c044003,0x9292b89d0c83883699e5104015b050c0c92a5c507641c62b48f188200ad8240a6498a14b3b20e3148d1bc410056c060a328c1ee6b16951d04198a20802b6009619460f7358b5250731483104015b0044ca9800880a81881a80681681e81481c812820822803805801841fc181267c5a58288c6a190799215080052dae31cb08a00a3b1cd1c12878147641e47250d3adf0191c24840462da331e22004e47c06d70921020cf815ae128200398750db17952662da520a32004e36b88f8092103587511f01242004187511e64c5a43b2036c449080c8640ad889410350c399e154802230e61b569100208bc8a1b5cc2a5ec3a86d70921001f01a8f16b90932da5220400c24c33e2d2a420128ef2206d5a4400bc6861cb2704023b56f2207010028798e56c942005a733c88940400bd03694f2708010160f5a8f17190c215a334a220046c5bc859003111deb68d04708013a06d5be400b84b31ca440e020056522066900311216f814ce12820415ae33e02504057ad881c9c10098f215a3924400a0cf5b4b200542218ec5b6501002662da5222220050f5b4a7338400a1ab798e580801418e56ae50100203c504718704ada861ccf228400816a2222d740a6051231)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_0 : ∀ p ∈ mp d18_0 ++ (mp d18_1 ++ (mp d18_2 ++ (mp d18_3 ++ (mp d18_4 ++ (mp d18_5 ++ (mp d18_6 ++ (mp d18_7))))))), StV 5 [(11, 17635291972269)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_0 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_1 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_2 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_3 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_4 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_5 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_6 (by decide +kernel))
    (batP (w := 129) (by decide) d18_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_1 : ∀ p ∈ mp d18_8 ++ (mp d18_9 ++ (mp d18_10 ++ (mp d18_11 ++ (mp d18_12 ++ (mp d18_13 ++ (mp d18_14 ++ (mp d18_15))))))), StV 5 [(11, 17635291972269)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_8 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_9 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_10 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_11 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_12 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_13 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_14 (by decide +kernel))
    (batP (w := 129) (by decide) d18_15 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_2 : ∀ p ∈ mp d18_16 ++ (mp d18_17 ++ (mp d18_18 ++ (mp d18_19 ++ (mp d18_20 ++ (mp d18_21 ++ (mp d18_22 ++ (mp d18_23))))))), StV 5 [(11, 17635291972269)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_16 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_17 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_18 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_19 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_20 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_21 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_22 (by decide +kernel))
    (batP (w := 129) (by decide) d18_23 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_3 : ∀ p ∈ mp d18_24 ++ (mp d18_25 ++ (mp d18_26 ++ (mp d18_27 ++ (mp d18_28 ++ (mp d18_29 ++ (mp d18_30 ++ (mp d18_31))))))), StV 5 [(11, 17635291972269)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_24 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_25 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_26 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_27 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_28 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_29 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_30 (by decide +kernel))
    (batP (w := 129) (by decide) d18_31 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_4 : ∀ p ∈ mp d18_32 ++ (mp d18_33 ++ (mp d18_34 ++ (mp d18_35 ++ (mp d18_36 ++ (mp d18_37 ++ (mp d18_38 ++ (mp d18_39))))))), StV 5 [(11, 17635291972269)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_32 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_33 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_34 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_35 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_36 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_37 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_38 (by decide +kernel))
    (batP (w := 129) (by decide) d18_39 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_5 : ∀ p ∈ mp d18_40 ++ (mp d18_41 ++ (mp d18_42 ++ (mp d18_43 ++ (mp d18_44)))), StV 5 [(11, 17635291972269)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_40 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_41 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_42 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_43 (by decide +kernel))
    (batP (w := 129) (by decide) d18_44 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e18 : (mp d18_0 ++ (mp d18_1 ++ (mp d18_2 ++ (mp d18_3 ++ (mp d18_4 ++ (mp d18_5 ++ (mp d18_6 ++ (mp d18_7)))))))) ++ ((mp d18_8 ++ (mp d18_9 ++ (mp d18_10 ++ (mp d18_11 ++ (mp d18_12 ++ (mp d18_13 ++ (mp d18_14 ++ (mp d18_15)))))))) ++ ((mp d18_16 ++ (mp d18_17 ++ (mp d18_18 ++ (mp d18_19 ++ (mp d18_20 ++ (mp d18_21 ++ (mp d18_22 ++ (mp d18_23)))))))) ++ ((mp d18_24 ++ (mp d18_25 ++ (mp d18_26 ++ (mp d18_27 ++ (mp d18_28 ++ (mp d18_29 ++ (mp d18_30 ++ (mp d18_31)))))))) ++ ((mp d18_32 ++ (mp d18_33 ++ (mp d18_34 ++ (mp d18_35 ++ (mp d18_36 ++ (mp d18_37 ++ (mp d18_38 ++ (mp d18_39)))))))) ++ ((mp d18_40 ++ (mp d18_41 ++ (mp d18_42 ++ (mp d18_43 ++ (mp d18_44)))))))))) = (T18.drop 530) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f18 : ∀ p ∈ (T18.drop 530), StQ 18 17635291972269 T19 p := fun p hp => (stQ (by decide)).mpr ((e18 ▸ (stV_append g18_0 (stV_append g18_1 (stV_append g18_2 (stV_append g18_3 (stV_append g18_4 g18_5)))))) p hp)

set_option maxRecDepth 9999 in
private def d19_0 : Ds := [
(0x41e03f00000ff01fe07f03f83f87f1fcfefe0000000,0xd02280b00900700500302181f825801c81b1ed4ba0a92e685401363d6e435262c46490262384e4344a314c32014468906198247000c05),
(0x1fc0201ff01ff03fc0ff07f87f8ff3fdfe000000000,0x180280380480580680780980a80b80c80d80e811c10c12c00e40d0538cc414c32035f1041cb62a69001202),
(0x181c2f801781f003c3801f81f83f003c1e1e3cf7800,0x1601a02202603902e03203d00e00a00604704304b0038836918e58c530c80629d0a8022f9a5317c8b341d46831a20906e92e60001004),
(0xfe1f81638fc71ce3871c00380701c7070e000000,0x1961001e02202a02e03601601200a00604304704b00388352e4498208625e2044811bdc569807320891306a0a0ed6241212dca62de454c102c8ce68d22906279a128048f35396363e0551a448ae6c001008),
(0x10f02807f7f81f00003f01f81f83f0fc7e7efc00000,0x3601601200e00a00604704304b0039037214d49d935c40e6b14b8a26991c9004c5278ca131061988d079412000b04),
(0x138025b01ab0181c020f50783800f7c01e1e3cf7800,0x700344a01680501881e80b00d011021823825fc1801c819cc88262e9c9a571ccd2a57344803142617c9845446a93e2c0cc9011d059b57271809001005),
(0x133025e01ae0180e00c746381c00731d8e70e073b80,0x24100c40f40480580780980b402801811c10c12c00e00c856c13372cca9047160a0f99e48315b04cc8a72e487c0116086199cc59ae444c5b05086891c337c011000f06),
(0x12e025b01ab0181c020f50783820f1c01e1e3cf7800,0xb01100d01e807005003023821825801c01a12072e6d61de629d2b4480674da79260b8b9a69948314c2a9322f808646460f9066a000c05),
(0x1238251c1a1c19c0001f40fb8001f07c3e3e7df0000,0x3101200e00a00604704304b00380352dc74cc10448ce4ad0a9820691c90788b26447308c857c22c98a41000a04),
(0x12e024f01b30181c000f307a078701c01e1e3cf7800,0x580a408809403802801811c10c12c00e00c8b8824a0cc70110619ad52009f0298ee6cc11449266c112616279b8839020f0cc51590707ae2a90662000c06),
(0x1b0027181b0610f00330207807bf003c1e1e3cf7800,0xc01503801c06207203c04c08608e097f0600720621c5c483e6b904907857274c511a911048e59a606000e03),
(0x1a0627301b0c11e0066000f80381f07c3e3e7df0000,0x8a2b22600680a80c402801811c10c12c00e00da854d669312039e408a2664a9ab9222d5a4f034d457c01170a61190707c8b30904e8ae4741a0d9a62a000d06),
(0x181824cc183c1780198000f80f81f07c3e3e7df0000,0x1c00c01402407a04406408608e097f06007206483e6293823894a283c7174c32235103492a9ae2c000d03),
(0x1c0c2466181e13c00cc07e000780f03c1e1e3cf7800,0x1300f01701e80b00c807005003023821825801c0194e97a8135a186629664ccf02c90c3c01242a2b9a4828cc2e93c6d81062985b274410000e05),
(0xc01eec01c381201c0384e031c1c771c7070e073b80,0xd5cc20c24c00a80480580e402801811c10c12c00e00c419806c444f04c58909e0890e622be0093573518866c8107966a590c55c5449b60f93072044479a608000f06),
(0x170023701a0e18e00c0f0078383f003c1e1e3cf7800,0x600a00e02202604304704bf8300390339520521d26ccc3206625c8107c4828b0707cd720ba4a3262899e05000b04),
(0x266243c18f0141e16184c3b3000701c00001c73b80,0x48c49400e816a420d000300500900d015011023812821825801c0190a759a2082a6d1be009303114dc63acaa8026d91009691483acaf334b222e0a89e66001205),
(0x2f024d81b18118e183808380390701c7070e073b80,0x40462c02992c82c93401201601e02103100a00604704304b00380310d123c5d30a5e65c592512059b4cd8317154cb220d32441e29ba21001204),
(0x9e026231c4c1346080073004380701c0ef01c73b80,0x89891081091802900600a01201a04703904304b00380352de93a0d3045c3449d168a6f804a7800864c97360d12741e188a6d000f04)]

set_option maxRecDepth 9999 in
private def d19_1 : Ds := [
(0x8b827301ec010760018013b2c02701c4e0e1d83b80,0x1039138e0804205304915806a00c01402407208e086096007006d0158a710e95a14d43d2471d65014f242e0d892692a62d3c9505cc87541688a665310ab82931448f320d91741e190a66001107),
(0xc86270c1e30111e0400003acc2077800e0e1c73b80,0x188128dc00d01138200300501a82381c821825801c01b525791cb3a0c03164d3913044d6d29d4672d2440169820f134c9228d52741e29862c000f05),
(0xcb027301ec0106e0038003b1c04701c8e0ee073b80,0x1480900b01c81a805003023821825801c018c33048ef88a0c1066e83d913c8665c1b251269894c98824824cb058df0048e28866c000c05),
(0x8f025981e181141c00751c083a3801c7070e073b80,0x900b00f01081c805003023821825801c019591041e692a642be0e9289134d821a5a19ae078a0cc8ba4a2cdf020d71449229860d000c05),
(0xd6025e01e601103c00f4380078703c0e01e3cf7800,0x12124f24a22d00940580680e403802801811c10c12c00e00d2d6090a5bc2e010498026b685434ade2429ae0b0095bc4c6a9c1400824c9b052e611ac4150c8d802693b22e83cb234d077c0124166c898629a4815c15269d12045869960f00100a),
(0x12e025b01e30111c027040783800f03c1e1e3cf7800,0x45e49a49c01e80b00d011012807005003023821825801c01906f909d164c014a9d302de6435841b2227c1d30052b01d13530ae3106c909d07cc016ad064c9533b8a0538cf5b4286240d61deb4b94141d71441a69166a3aa498acb06ccc63a229836655a88198062645f271d524c1a599a2b00100d),
(0x3e02c701b70111c180f23803800f03c1e1e3cf7800,0xb00d01881e807005003023821825801c41922f1360c986431c9917c1b31102732d259ba0a8a08314c2d8024c8889260e2f9b601000c05),
(0xa382a1c1903f9c0001f40fb8001f07c3e3e7df0000,0x1301500d00f010809007005003023821825801c41b94932e089b62782d113c9d34b54b54c1049e26920a314c2c93c808948f60e2098a41000e05),
(0x998283c1c03f780198000f80f81f07c3e3e7df0000,0x45849001101900d00e809007005003023821825801c419cca9adf0021c9089c82c8047c46d8256889a4a9b0830cc4f8b8a090cae7924098622000f05),
(0x7c02a1c1903f9c0081f00f87001f07c3e3e7df0000,0x48e49c00d00f01a809007005003023821825801c419d099366e5995023e209302514c70721278b66b928a314c2c93c808948f60e2098a41000e05),
(0xf80283c1c03f78001e000f80f81f07c3e3e7df0000,0x8a802a02e03201200e00a00604704304b0038831ba4a2822f1102d531305a26689c851824e145f309062985f174805000d04),
(0x112c28cc19b01c000e130f603600c63026064c361b0,0xc51149250f0805a01c07a08e086096007006973e4089d8440dc78c1269207320551048a28326d1320b915530c5a1545706364598889802481c4f3710f1448ce82663000c07),
(0x114c28b819e01c0003536560298032b01826b0361b0,0x24722a24a24c1e11e300180b40940380f411c10c12c00e00da78824514033539900450490e66222209187374182540113964d984459260a0ccf169190048c39a22e001006),
(0x119828b819e01c00034765c023807260700e6073b80,0x39a4544924983c23c801481680300500901e823821825801c0185a988d523881379d823254b0a0096bc409290160c20828ef698481a8114b5e1608c3189317b66051c2e6417141265918cb7b81341caa21c237b4499820a2a22091893741854441061a449b86209db304950494d20418e8a26400110d),
(0xdc0251c1303fe00001f07038001f07c3e3e7df0000,0x2bc0355bc8a400600a00e01201a01e02602a04304704b03d0038832903310dec90227419cf9820b9290a5992f7401338d91010a193662001204),
(0x122c294c1b30180305e023620621363026064c361b0,0xf0925123914924803206207a01c00c08e086096007006e545b064a622844153dd36c0b26200929d6c1bc8659e264c1121cc843c41230e6b8248981a485c47338951048a183a6d000f07),
(0x125429861b6018031cc0019801b0333118668cc61b0,0x2581c60c01503d00e03100604704304b0038035242c134ce045ee345322866a808095b4aa399ee61171641a890e6741e40834715cc825401249a2e984879022b44073688d1048a182a6e000d08),
(0x128c29701bc01803196004980196c13026d84c361b0,0xa70c1924007a01c05206200c08e086096007006e2c91154262584898b20d3c873308b2541619ba2812e0a8a0332c9c7348106a66389086932296c0f3188b20450182e6e000d07)]

set_option maxRecDepth 9999 in
private def d19_2 : Ds := [
(0x132829701bc0180619600438039581e00eb01c73b80,0x378f3925057126805a07a02406201400c08e08609600700658a664919c76c1d0922330904519487835d34c811031a47a0eb3292e94550984a32084373c3354572414d2645279b60418a6f70572541074c41069a44994620bdd35c552414d2041a999e2400100b),
(0x14d029701bc0180c190c04182193c0f00678f0319b0,0x45a01a818c984963c601281480701e80b003023821825801c0190a9919906cc037a5644358a19c0a5bdc09a1a1609409ad0f730490a9ee61d6908048190af34c126c5262cd91935c480dcb802471443340c8579a6d8264c1222082c323cdc25c012386289b8c42b073045b248911548e183a6b00110d),
(0x1120e8c192f01c0c0b80027a2783010c9e98c0f7800,0x91c7a488490c00e02d01600604704304b0038030bdc83cc10111645c00f71c4198ca66c1336224a8958e4352091a2a622408a8cd2cd295441243665330e38ae0414dd20c0327b84799223000d08),
(0x112c28cc12f01c030b80039a3980c04ce68630c61b0,0x63c7a48300215b803d02902d00e00604704304b003803105cf3cc122c0c139a459b9f0588222ae0e7ccf13106d8266c5451220e2a6c9136392273e27994c15c0ae7997001c530ca2a7260d61263138253cc123416d448115308998e020bdd32c4f23118e98d30049b1000f0c),
(0x99822f01603fd80098043000f81f07c3e3e7df0000,0x49a01e81a80d1de009007005003023821825801c41bd310410791a6c31d6f5450e84d8c4c41041e4f99865688910483371072015ed88662000e05),
(0x1300e94191d81c30063048781810c40de01e3cf7800,0x679109148f2921801c06202c03c00c08e08609600700647b92c8004198cca8824b395b34217204547999a5414c08a8f35c9a66cc1129e0b921219320274c911c0717b88998a41000f07),
(0x1330297011c61c0c060c4e180610310c7878f0319b0,0x41e01cc9438a19c016bc601880700b003023821825801c01c24f74e29208613146d5c8132454273d2c800279a1d0645123a45308833041cf8a647691d030e65882420cc1073e4889c91540cd9946b948d0544ad991c3001009),
(0x98c26261381ff00000f1601f81c003c1e1e3cf7800,0xe6047805a03c06a03202c67801c01400c08e08609600710674c5520402813e0f399135493129ca6521cf826601b1a2244130c9703cca87ba29928649018b0cdb11089258e2d7b261001007),
(0x97026261381ff00000f1601f823003c1e1e3cf7800,0x8f1cc245005a4a00792f003802801811c10c12c00e20d267214f04cb03864020a2d78d4c540a8345333c9ea449303be658986460972044336905168e4b985ec000f06),
(0x9e0260e1381ff00000f1c01f807003c1e1e3cf7800,0x478e6122802c03401c01400c08e086096007106951566982083b88c7b4625c8310124b7b6226066320d8d13d720c41079927896689286d880440cd72610620496d8b261000d07),
(0x13062a431330f801d98023013018761cf0f01c73b80,0xac4c018c9a00900d01101e805003023821825801c418db1021c993041740c43cd525c4a673e4b9a8872c0611259204513698ee7ae008aa651c4130c98e4093034d6773e2a914f0248b152cd370d226362092261000f09),
(0x12982a431330f801d98023020c18761cf0f01c73b80,0x1c224b00e626006a2b00480880f402801811c10c12c00e20dea04093314ed58d92045a998448144080c98b4b87059dc692a259916588204348f370d226362092261001006),
(0x120e2a00f3f818701e0001c00383f0fc7e7efc00000,0xf52e2241ea00480580780880a80c402801811c10c12c00e20ce954d6c93620409e66c013204a35b2408b50a4cce62c003209e19ba0693dc51cc311213102da79aa4c001106),
(0x1031e58719f8180e10077e00038070fc7e70e000000,0x4206203c04c05c02c02401400c08608e0960071063115e469e0130111009f31a4ea0bd0919c11589415b1267024a220a112e201a0a723d495a191048f37886579a209860d000e07),
(0x14a828f01a4c1801d98020c33c00701cf0b01c73b80,0x2801811c10c12c00e00cab8bdd33c8d02405308d8e4c5128490e4c4331306313269448016c1c782a4020562294f0349515926e21e00919d35c4a383422922698b2030cc4c7224988d3140a0d9864c00070a),
(0x14a8294c18f01801de000ac0cc0780600e0e1c73b80,0x41c3249304388348a48b401202901903d00a00604704304b00380343dcd2a88931c0e4c0d24122599ca78993044dd220db20458180a6b001204),
(0x1328295818f01801de000fc08c0580e00e0e1c73b80,0x37005af6915906087005204202407a01400c08e08609600700604b08a31d686be5173670114241bd046154649e601866e68a4a832230cdcd145505ca327361309464114f1048ce8266471a48824912cce3135c19c5925c0619b9a28ae4c814f14412499a4e00110b)]

set_option maxRecDepth 9999 in
private def d19_3 : Ds := [
(0x14d0295818f0180e1e0004388384701c7070e073b80,0x1bc8b47100259304384b803d01d01201602900a00604704304b0038037a12204ceb1a8242ca066b9736456554811634c920dcf826479850293a2884c25198420cd0373e0989cc584c8b7362c919b2045849960b001308),
(0x14542a981e601003c8cc406219b0c0cc46668cc6000,0x125127104124007a04a06a01c00c08e08609600700604adc75150f1b6123c50264c8b199716c1c29964162a09444f31c884540124a22c98c88882471cd50609d0048ab99a21000e07),
(0x15142ae01f801003c13301196608c0cd98668cc6000,0x24c1611a324922e00f40380b40d401811c10c12c00e00c459262b84c2c310f20454e9a20343a0d8a8733c8862c9714b262804879360e54473409310418598646000f06),
(0x787000c0e0c0e60e1838303b038380e07f7ffe00000,0xd9125009237001af8002402c05406401400c07408403e04604e00670620cdd2028832ad27735e88aa0b9c5ac2c260418e4080651424e33c8e7ac6a9810148804799c51c450086436080551166001307),
(0x10ce2818f807ff0000c706399c33831d8e70e000000,0x90433493400d8ac01901201601e02602e03600a00604304704b00388308df204ce41190c5cc30049a7720864854d7b811290ca9a4ae035f119d7363e414004208d670488c7a0489018f58c333a8ce045ed990a9001308),
(0x2cc24781701fec0043027826000f03c1e1e3cf7800,0x1a900788f00580c40994d003802801811c10c12c00e20cc92c0133b10a5a0c97a8e59ae0079a40815113cd641b5c27b241880640cc4e881ac90c9260a2e7866d000f06),
(0x2f024d81701fe30013039821800f03c1e1e3cf7800,0x21a01eb4e01481880b29e01c807005003023821825801c41b5d10498220e61111b21be600ba248ba4c7b462984640cc4d7b220918a879d4b9a6008166a33cf14c96388262930247b4437309104db2090437464c9b5e1001009),
(0xea0272813981ec0043801c00380711d0e70e073b80,0x4b24805a87806a02402c06201400c08e086096007006e6c0f30054248da7005d3430491bc304481120ca234173215ea8a6420cc037ba27920cb8324a2cc91498b20452f8126b000f07),
(0xe48265812f01e60040700392c07801cb0701c73b80,0x7b148a7906004206a01400c08e086096007006772a00999a54100e59506525ac39a0d7ba276166479e208289234ca43c41051a6f9146b802497c43310c4f985925c410000d07),
(0xe60265812f01e60043801c1238470e08e0ee073b80,0xd60e22900480580a56f002801811c10c12c00e00cc49bcab8224c88c478aa6f685d232e00925f3244a532e049bd114c87273cf154c5008c4f74a0a88667000e06),
(0xe30267012f01e60043801c1038470e08e0ee073b80,0xb7807a02507006a04201400c08e08609600700665c0914be72614623c8337b60e894d20458f82e642ae008a4d224d845c01263e66894679022e7cc50088700454191e6f000d07),
(0xe60267012f01e60047003810780f1c01e1e3cf7800,0x53c01602903500e00a00604704304b003803618eb2cc104c50f240115064298c9273c715405308c419bc9154810000c04),
(0x938231c1603fc380b0038000f81f07c3e3e7df0000,0x1c81ac9a2de009007005003023821825801c41a54879e003326b62d0f3c0134994574811688839846d880851483370ca19888f6c412000d05),
(0x180e2807f3c0f6701e0701c01c1f87e00e0e1c00000,0x2d9040354b091c01901201600d01e02202a03200a00604704304b00390301d05485cd3308d62c6a982418882b04d527b44c194c9221e78026e001404),
(0x970239814781b30103000799823003c1e1e3cf7800,0x7326097801c01400c08e08609600700638008192ca27b1070193352cae6a0137352c51ccb2aa00925b37c4d023d7160a4198c7014c2492dec8919158e0e98a41000b07),
(0xe60257014f01e60007033823800f03c1e1e3cf7800,0xe403802801811c10c12c00e00cab4bd12018f353d700454699e45236408b0501cc246bdc313221800838820f6cc52090720458f80a61000906),
(0x26603630080e0183ce70338007980e021e1e3cf7800,0xd02281aae03e2007005003017815825801a819cc05be714950c1854e58051814872a80b79a4c9c4835b95284c5108c9202e1150662000d05),
(0x23c031e00801ec3c0f00f804780f003c1e1e3cf7800,0x1d000580380280180ec0dc12c00da0ce8848b3325ca6c48e035e398a418c80e7b4452046533412845c79a062238319be4068c8d039e294661000a06)]

set_option maxRecDepth 9999 in
private def d19_4 : Ds := [
(0xa7024d813981b30103000791813003c1e1e3cf7800,0x840f403802801811c10c12c00e00caf9820d4c8d1519b00454f916692a640834d17cd441c4105be41988649022e7cc3010c900498f88a61000a06),
(0x178238c146c13d80c0718384c018260300e1c73b80,0x93803d8a893401292893001a01d00a00604704304b0038031883163e6b9020d431c429e06781ed8824824cb0715b1041c49a24f2b620921d024de47401243e259b46c8a64b14d5008d505c9229b221001008),
(0x26302f180c070101c307203983b383038170e073b80,0xc55000480580780840280180ac09c12c00d20ccf8b52e54c922c06140a6051d2b312717952c935462a58a73e64934434814b8cc3280c519861202969000d06),
(0x338216c14cc179818070cc00c1182600e0e1c73b80,0x3b40398b48ac93401201a01d00a00604704304b00380331c8b2a90904dcc6a46a588e13018a6a573008c33bdd004524922653b9853008b4a91094c317b483288629bda18322b915310490483e6e000f08),
(0x4b8216c14cc1798180708c04c1980600e0e1c73b80,0x1cf00f62d14124b22b24c00480a406807402801811c10c12c00e00ca99808f3c112715d0045249a24f7256f320aa21c035c01268a219b0a988248241f370d910416190a6d001206),
(0x581c1001e3f007e01f8003843847083c1e1e3cf7800,0x69f100f41040880980e80380280180bc0cc0dc00d60e27020b333d4e4a92804e27599a55b66864a2448d5210d040b20b036430cc4458190688819c86c02e0d000f06),
(0x231c318e0801ece00c70e385c038003c1e1e3cf7800,0x68045d01f100c40f40880980b80380280180dc0ec12c00da0db184dd2505024c0e0416665a58a6ba3094d2440d418b5ee048434108314c31701af9087198492035ee001106),
(0x7e023f00cce0660398083803800f03c1e1e3cf7800,0x880580680a81040380280180fc0ec12c00dc0e24701f00cc5218c8178a716b9928046820991049ab2cc07525c8798910cc4378250708919846f83812000d06),
(0xbc213614c615ec118c421b0604300c860630c61b0,0x41249249c01480700c80b003023821825801c0198ad3ad8a4a2607b22091dd31402c121c709a057800a6390b3a4a3330e67960e40a6113220838323cded5c11250e29990898aa481cd70689d0048e18b26f000d09),
(0x23c21c61706176c058c121801843630860630c61b0,0x18324922d24d24a24b00380640580c401811c10c12c00e00d4733cae14c2c030097214d5946623600920735c5296c191592639208b882486cd3018951048ee9860f001006),
(0x57021d817181733043c1018818030f07860c0319b0,0x486498018c5a20610e01680700b01080f003023821825801c0194d36424b792233a02c1354904dc83806d9b12b7118d418e51b880591853986b9b6407ba00924530c54d01cc82b1634908d045932a0c7189510492e9be01001109),
(0x100fe5c71238f3f011c771c00380701c7070e000000,0x7b883c03d01900d4a800600a01201601e02202a02e8c004704b00380352e66902077258e21945041ec12cc4805c09a9ec2a50089e6d6096310d133bd2d08225331eb8026e510624910f3c42d0280c32c2e490e5001308),
(0x19c260e1581fb1c03806079c018003c1e1e3cf7800,0x1248c2927002c03404476005a01c01400c08e08609600710672995304168624320105173c68622008b66a3bcc9524af3c0136990c1b8248826292c645b8520459308c445ca2e9b1e1001007),
(0xe1c254e14ce1e1c01803c02c000f03c1e1e3cf7800,0x2206a07202c03404506001c01400c08608e096007006a582469bce87246c7b84d5402401cc97218b995401c011149af0a0846bdc313221800640cc509322d790720458f80a61000f07),
(0x207c330e0cc0061c3870bc03c000f03c1e1e3cf7800,0x49a00b00d01502081126201900700500301d81f825801b81b00338a050b48652d124ce27719e11398f04a2450c64781cd8c8530c8819886e63db1001005),
(0x3003f181e660033c0c0fe07d803003c1e01e3cf7800,0x10808be2020c9600b00d00f01301700700500301b81d825801c81c04b7b004304a33a0d32c9cb6b2232260a63c41980a63a512731ab8a0ed0399199a45001205),
(0xe03c701f701fe03e7003803800f03c1e01e3cf7800,0xe40580680780980a80380280180c80d80fc10c11c00de0c2221460625cb6c6532be07521661101308d6d539324bcd104167514624b8816ad8a020e581a726bdd1001006)]

set_option maxRecDepth 9999 in
private def d19_5 : Ds := [
(0xbc0271815781af000383838038f80e0700e1c73b80,0x580e40480c402801811c10c12c00e20ca63bd1004c92699b10410f9924583e6d8c883288c56c4103be66910430c9737ba2a80d720412f88662000b06),
(0x30e031f0060e0303cf80fc043807003c1e1e3cf7800,0x39e00b01101300d020be200700500301d81b825801c81c4ad7c80e0984739a712be49729a290dc40cd915b483701ac8cc520906d0397198a41000f05),
(0x13e031f00e0e0003cf80fc043807003c1e1e3cf7800,0xa40c40580680880980b9f125000380280180dc0ec12c00da0c641466172dac92c025060c1a488736259c9e3310e1681d1910a230ce59c4cf925aa7106d03a1190662001106),
(0xfc007e017e01fc0200f0078078f03c1e01e3cf7800,0xb40e40580680780980a80c80d80380280180fc10c11c00de0ce82c0d29b620796503440f09c68638056a50a3acd08bcb39208619ce82c0d3939ed8903390c515bd50001106),
(0x23e031f0080e0c03cf80fc043807003c1e1e3cf7800,0x1101300b00d017018ba03e200700500301b81d825801b41c04440c2c72da0520137a4eb330a58b9ed0486609c830ce30909a07106e0363098a41001005),
(0xa1c22ce14ce199c1180007b079806001e1e3cf7800,0x2203405407204405b170d7801c01400c08e0860960072061112236481073ca74292e6cccc01cc97216c995a01064e8022f220641ca6f7403150864144337ba0a910619c85053d71001007),
(0x9f0237815781af01038203a038380e0700e1c73b80,0x348638a08821261170d7804205202402c03c04c01400c08608e096007006071c480a98922e1192df30984518c3378972541312926f3362782248031676b8ca224cd8820c7cc9228d72041cf98a21001407),
(0x24f0347808070701dc0701c1e07c08e0700e1c73b80,0x1060e00d5f119000a40480580780980280180bc0cc12c00d60d4d70e09120270045053467601693a1f3038892a8c31300b8c24d98422625601c5a4808719861202dac001106),
(0x3f027f80838e38e003f81fc0380701c7070e000000,0x20812b080ce00699400c80f01101501700b00900500301b81d825801c81c18b32a60715a4188c72bc920c409702686a8ec7ac62344af24c320212a9adec3b40e001405),
(0x1cc2161927810ff1f0301e0780cc00000060c319b0,0x2d50489c81480c89400600e01601e02602904704304b003803410ea1cc124b8c7414669026e890a3880c43c11370991041ab9864f001104),
(0xbc213612c611ef18730c630604300c860630001b0,0x960320924d001a2b24b24c0084c10c3003805806411c10c12c00e00d872bcd004c480981359543690e913220834337c8e34c66e449445c0279022c7c053691700494988e6e001306),
(0x13c20e61386135cd2bc0a194600c10d180630001b0,0x22c24c001a4924a0c10c300b403805806411c10c12c00e00c649c1a8915e68ac45399c00a66c1320091d310cdc24c57061e419b82792e2914193711510490f98e0d001006),
(0x27820ec138c1359d2f808390c09801c300e0003b80,0x20124d22100c4084a622c0e100b4660e4001802804806807411c10c12c00e00c416486b899c09bd12041a58aa640a4d03ba6c18041138c34ae009b062344ee9a42b615b00454f99248001506),
(0x18056c107c2611801800139ac607363086e030c41a0,0x40449238e3c800abda01c81e823821825801c0181225bc68734a403dcd0a5062146b1c811436049a4412a0ef5180c711300450d92e6368e408a0934c16a340122b22798883902096c57341c512c82a99a0c000d09),
(0x18116c0e1c3811801800169a960d34b0265820361a0,0x1231111240f61140f10f20f6803a07207a08e086096007006048d0621d6f6b84c53c33041113acd1041239924d116208203254d8a2c4f208a0c9a086882435c1b3488323c10c9aa25001007),
(0x18252c0e1c3811801800169a960d34b0265030341b0,0x29c4824543c200e89e00cb82012bd8006bda00301c81e823821825801c01a0227a98099627701ea2a4233990f73067418450802253cac740f3400ae3a18a784620142610ce87a9cb344121a664835a3902095cc9131130044cd92e63001409),
(0x94c249c145c195818001b6249a0c04d06184c361b0,0x18d00e6291c3203003801811c10c12c00e00da59022b7c033104ad709288820b08a20820b26cde41c4124be6c8288a81a271c933609b1041019166f000c06)]

set_option maxRecDepth 9999 in
private def d19_6 : Ds := [
(0x94624931453194618001bc243a6001d0ec01c73b80,0x22910f0068085c100e402801811c10c12c00e00d40915ee604e833150045e999e4668e20820527cc27540124be2c998525bc7144db00886f9b43144810000d06),
(0x9a224cc14b819b01800163a9c0074400e606073b80,0xe1105123807a07201400c08e08609600700654c17134ded911e98024434db12b530044c59924f60e00921f10cc453441223e099b4629022a7c03360870044ef9066c000c07),
(0x2431f3180c60023e140719c3838f830381000073b80,0x5148145041c401201602101e00a00602b02704b00348378d20536220cd667240a64664914235cde24b540894ca025919924e000f04),
(0x83c24c614b6198c1800139ac6043630860630c61b0,0xf64100e62924924a006403805801811c10c12c00e20e4d230737a62b83d32444031102d5a54d72086194020c41053e479b089802481cdb1788f20454f9b201000f06),
(0x18a22c4c1c381101d800163a9c2c04400e606073b80,0x3a370022e08f6105007a00c01407208e086096007006804c2f73127228229c86c59e0888c317494b64e021890a0b1d3044f05ccd1910451b407231cf0a546434d1048859a60b1298e08d133c00b2481049a259b44c980613c152414d10412b9924d000f0b),
(0x931249614cc197818000f1b0e00360c381060c19b0,0x4e00f5c92462091c42491c122722900b40e401811c10c12c00e00d6e6988728d5300deb80225534e4125e889a120cd857ae4082864435ea802432c5b3230537a432444d01066f4b24681e2d2c41053e4498c419bd2c89e08910b10486f8366a00120a),
(0x949249614cc197818000f1b0e00360c301870819b0,0x2bc01933091c8a870402d9208a403900604704304b0038036906b7cc102c5405bdcd311032a9e39020a6c4932b132340e19a2221222681d330c98d1c81053e6489483902256c1f3509323450199e0c001008),
(0x951249614cc197818000f1b0e00360c301860c19b0,0x1e94644e38845238248c49001681c803023821825801c01b625611f354870606068a27213d2f5401128e6d9108f5c8112a5436b1113264780a6168e40829f3244a42c4121aa0f9b449902076451308911040c99066c001009),
(0x18152c381c461100d800079b860f030c661820c41b0,0xf2005a00c07a07208e086096007006f495ae60cea4008b7c1cd3a9201bdcd390a9181483950c30c4f0b804540114ae4d98daa802295c893191310486d9aa0b5a6208287224da41c81052e2d9a44681e450c513609112c8e183266000a0b),
(0x18312c161c4c1100d8000f1b0e1e060c381060c19b0,0x1ec20922900658d0035c40055c900a5c100180f40e411c10c12c00e00e2b82a72189a121d01789266026e005e24192e39586105cc4a267900c01290f0a5cc3a0091998e09c4f20e40828b35c5a90cc0261a27921aa802251cc9259072044aa9b60b00130a),
(0x18492c161c4c1100d8000f1b0e1e060c301870819b0,0xf2005b241150e0803200c07a07208e0860960070067605e269a408a48588243541b3580a3428866b96f126408a1900cced2c41052e6490c839020a2c573688f00450993261000e07),
(0x18452c119c461100d80023e1c1b80130d0e00c319b0,0x44e0cc016c5241200ab823da00680301e81c823821825801c019cd07326492e233922e64cd22c1626cc124aa018a0e680e456457320932041488b66161a05244725cceb34012292678b0e48824334173609110492a9860d001109),
(0x18492c161c4c1100d80023e1c1b80070b0980c319b0,0x5b221149048e0803200c07a07208e086096007006950dae409e1300879b98b7c8d11ac72344ac8126712220925506cc2c1c810396648ac8781a255cd92189320414d98628000e07),
(0x18542c161c4c110318002399c638004c468630c61b0,0xc7845802a03ad60042e0805200c04af68032e1801c07a07208e086096007006b748f300881198924ada39aa08891500492d8a2631914e6ad11049220b0a65be47980c55bc4774c2c02dd12cc0221c610898f5cc103c8a44c81142a6d80da99020a24513191500450d9a64300150b),
(0x2498330c0c30019e180720c1cc18701cc1c11c73b80,0x25a488009020805003013811825801a01c5685480e11025145b2191e1481042a4085ba6a944434012c0c9f368c52025b19bd01000b05),
(0x945249194c619e0180023e1c1803130d0e00c319b0,0x37847807b139039131048e39240578e0805a01a07200c08e086096007007090e2469d0c9bd4d74811414490b51104142986491414f0b6688a64c244b219a0f99ce680e452459378932045019aa0d001407)]

set_option maxRecDepth 9999 in
private def d19_7 : Ds := [
(0x954249614cc19e018002399c600c04c468630c61b0,0x8e1c10ef00a64a2410096290af00b5c30086010cf00740e403801811c10c12c00e00d65031d33204909d736380149942330b25be67080528c14f9b44408c222c56f980e6625ae8022850ce413d70344a70cd8d4441050e64925f09163360c2411132041439b62800170a),
(0x260332c18c180243d630081b1810330de01932f7800,0x68901125808286045880902885802201c02c00c04603e0960067069708619822493041641d34a06722de70214d91a65794e0429b25c4c28866e64927020cb3810a2c9b37b8470212c90671001207),
(0x844e41874c07960d800139ac6070630c06030c61b0,0x7b159231250072e1912914801201c00c08e0860960070061139893aca09a1b24bd701a23323cf1540122186c2264082d136c466540113b26f91587882453415379111049239b60b001007),
(0x8856450746618e31800139ac627300086e030c41a0,0x44648e49048c44e29844c01481c823821825801c01bcb0308075b1a15b5d0045092186d444121ae64824e6806457c453630512c82f99e0658e408a1b04cc8c3401229e6f88888882091c97369cd028a219be4c000e09),
(0x891644e147818cb1800169a962d3000265820361a0,0x3bc8089200298a453090891401d03904704304b00380363d513c82544c42440112be619316d74410494861b4720412499a2b62200894527cc2b4c0121b66489886882436c173488b1048289b20f000f08),
(0x8a5244e147818cb1800169a962d3000265030341b0,0x93070490401900d72c02588451002903900604704304b0038036066013cb2444ed90de45ccd14c0072a44c73d01519ae802434ace40b0ea789122cc0d344121ae648244f549103cc256154f0a1cc01c62039892a0c23854753d057300130966882096cc7221072044cd9ae0900110c),
(0x103329419a81980c0d8c4d8021a436c08606c0319b0,0x24924c08522b24a24b00f405803804401811c10c12c00e00c8304d4b3b1a5794c92326890e0b6a96e79c4408c095c091616469a04a88247741b3099701c9099b225001006),
(0x112c294c1a8c18030de04c6009a0363026064c361b0,0x741158f4914116926807a01c03200c08e08609600700644ce48644f030d2441873045706188f49c6c5a1a0736009155114c29448f058e2c9904a8820d748b3091125b22782663000f07),
(0x133029701ab0180c0d8c41e001a030f08606f0319b0,0x19048620a014bc601a80701e80b010803023821825801c01b8f2041aa98a213148e1ce2c82e4530e0474d31049cd8022a148e50a464594c09226c1360091c3174d4c598e379528200865c112624b318951048ed9ba01001009),
(0x122c28f01a8c18030de04c61018131b026064c361b0,0x10722624722720900b40f403801811c10c12c00e00c698ad9234cf020d06802695b0e43988f1b5135c408611e929c66801c59020d0cc51508b20454e8066d3ae293498d1cc8c340e88a66428c898a0f03499318951041ae91661000e0a),
(0x18056c0e1c1191c01c0009e1618c30f1866030311a0,0x122123923124112103007207a08e086096007006f19d8e2150099820414471b5ea72e045312d2c4d2848b13353361d6019d6f2150c7196480cd12c9934b5100482a98a275064089d106cc4c240121ae668a5268824564093588f10410a9864d000d0b),
(0x180c6c059c1311c01c000bc1438871e10ec01c23180,0x770c78f3801b139241038e49128779238f6007207a08e08609600700705cd4c4b4d13c80e69468309ea080c53b1cb7a42492e6a625a7892007a50628ce46380f518451a02d745736a58a3c0b23b12f5cc102c4cd440111aa419894190223141b3408320410a98e2d00130b),
(0x18126c059c1311c01c000bc1438871e10ec01833900,0x2251ed24608b1ec24500440e40f411c10c12c00e00d696cd8581e408b62358a6a0c9105c0aa625a789a47200cc72de50a5a1902235411312cd1048ec8266550e20904536c10c344102ae4999d2581247644d3588320410a98e2d000e0a),
(0x19442c981c701200d00c2c1ac622003cc0603cf7800,0x2923401502570401d78c00e03903d00604704304b0038035a48e185e204d04189e16a229800640bc5304931434c460cf1049f06164089d5034db2888c16cc70232121988c989a18882470e609222b02de2404674b88800c497114b785aa8022734d92298b20414c9b62700100c),
(0xa492516154c1a7810032f0201a1c60c301870819b0,0x1189208a430403963491c89c03101900604704304b00380300d0a335c1624ae61880994e34a860524a43358f74602204729b52f5a64081c530c5042c4121be0d9a9a58820a24df218911340eb98649001008),
(0xa512516154c1a7810032f0201a1c60c301860c19b0,0x22722a24a24822900e401811c10c12c00e00d6889e060cd321096d33d28886008c0f24b5630cc51089ab1c9303be50110258a1b37bc720414d992255a64681c510cd0d2c4105126f90c83902257cdb0509113264782e61000c0a)]

set_option maxRecDepth 9999 in
private def d19_8 : Ds := [
(0x18942c381c861200d00c4783800cc2b078060c319b0,0x9247b40153987048288988a801d00e03903d00604704304b003803248ed645138186050c2f734e92ac4b624cd7483103111818f22926321a00915931c50d5c012506628a44a902296c033590d02a22790e6c001208),
(0x18982c2a1c861200d00c4783800cc27158060c319b0,0x21e31c3c6098016b90014bda01280c80701c81e803023821825801c01844b636009aa49231b31a20590228291c361e669022d62a5308e041106c6a2713c8b0300653b88a63d067b1671b905201a98820b0cd5210952041699862d001309),
(0x18a42c2a1c861200d00c4783800cc1b158060c319b0,0x32e09158f6905125802a01c07207a00c08e086096007006463663448113406463ccd2c911035310416a9066221e209219034c6c3c4b0312639204b8024a6cd31091122c0cc98e27001007),
(0x281e460f0a8f8c1dc0006389c2383010070e073b80,0xd3bc91c83803d01903592093802501201600a00604704304b00390308a6b1810a3a58899e0b6486f1446174c0b51c484ca2e6c1e69910510d6e3a80c4cc2624df02c951734a69022a7c093698ad991d154012001308),
(0xa98252a15861bc0100c4780018cc27158060c319b0,0x8d1c800562800f40960824800e403801811c10c12c00e00e0f1849369e488a9ae80229584c231d0a28dcf01188239e619e65600498824a0cdb05b570045219aa427a1a791a111cc841cda87c8f12c22f98e4d4048280952041699b62100100a),
(0xaa8252a15861bc0100c4780018cc17158060c319b0,0x87923905007a06b15807206325801c00c08e08609600700624c4125066d82e0f1849369e488b5520452282e6112e008a5b3548243c41028e6893c4a9020b4cdb1091122c0cf98e27001007),
(0x240cf40789e0040cd30366001e43cb319866cc001b0,0x1138082022032a28d88c70e2924801c02c03c04c00c05e066096006b0715bc529b10a3a52a1483359a2d6340118930899453ba6093c6c22d077b06b04a284ba487ccee88d845a54290671330ab001307),
(0x2c00f580681e04c0c3306061982f003198070ec61b0,0x8326086086801201c02c00c04603e0960067060635f05904e08c833810b64df27240d5a8b0888c12c509381436bcc6520074964d9c584400eb7c9d3198b19a9b24a007000d07),
(0x8a0e42875807ac0d03026187830c1c1601830c61b0,0x8a89248b093000900e01600604704304b003803015cf118e15a50b015c63b1027840c435c918542235f03c412214667a24082cf3344ad64012512638a4898820c549b3198f10490f8166b000d08),
(0x119828b81a581801cec060389c0184600e706073b80,0x6e00d5ec00940660c24c00740480f402801811c10c12c00e00c6c74c229220088163309e14298718671131cb92a021c4f25ce01731481b44f0b0eb039b004526912651866e60a0b89e5074cd28a465110629b9818aa08915b0048c49a62e00110a),
(0x123828ac1a4c1801ce6060388c0986600e0e6183b80,0x22c0660e122d24b24d00480680740f402801811c10c12c00e00cc704dab405ea4b52a73d05390c02b6008a4937490219a079314b984ad802487449348d92345628066a001106),
(0x129828b81a581801cec060388c0384600e706073b80,0xa40e64822d24b24d00480740f402801811c10c12c00e00d6882a471a43313dac4a0c5510e00196e7b4874a8a35c41040a419b0ad8024624d3170d714324a80a61001006),
(0x400ffc3800c0e181e607be3be38380e07070e000000,0x4c019c79c01901201601e02202a00d03200a00603b03f04b003703215a26422e03ccc8380f6966491861595478a00910c4889c2b9a9201ac330262811d5100d820956651023520405c4e4494cf03a306926c001208),
(0x18512c261c1c138018032b004e09c58d100660c19b0,0x20400d6091cb2461e11ed22700e40f401811c10c12c00e00d4d9822544092188336ad913413203d8e10cc13b5207ac664a02713921340ed5804f649935056d3405168e408209154caa2c4104124d98c419b56c81e2991072044a89aa0d00100a),
(0x18942c261161f300d80c18187830c281801e3cf7800,0x5b88a092462c23402578c03d70402903900e00604704304b0038838356f44cf22c4ce286007ad27519422386b4c42c0486b4c4826b2610886b24d8992a306a1eb9962691d7173672385028304d59033044726a26682df12c8f06ba2591ccb9a06264c2a9008988824045239aa4c00120c),
(0x18832c20717e130c18c0198007bc000c181e3cf7800,0x3903d32c43471479c90488c00e01601e00604704304b00388320c517366f5820a019057b1c919c4e6849004c6b7b0eb495068aa40620d2534a03a6264c412515079b203939a40c573140517ac2498e4d001108)]

set_option maxRecDepth 9999 in
private def d19_9 : Ds := [
(0x1403e51e18c79a30120c6180819c370c78183031800,0x24922b1c11aa16e18308c10d005803807801810c11c12c00e20ded589412446903c11505ab48c4401c891a02c115a0089cd2a5e71a0831282b6c4137acd1028a49be43748102b12b39906611c39014b99609735113cc520a60d70a419a22700110a),
(0x19502c941c70120610076c013021801c70b01c73b80,0x22c06f1e100a6290085ed00f40480e402801811c10c12c00e00c229c46c6a20b90c4c7ada8986000296d73c88324eb7b10048ce1708625802c7cd3041550048e68926d29e40899506cc820ce23635305c8629b5818222991550044c49b64700110a),
(0x14e0248e1c01f11c1380438207b8003c1e1e3cf7800,0x680f405a2c009a0d003802801811c10c12c00e20c647343104df2118e972a408166c830a8344f35492c828e8926668946b8808e6cc520889200dae9862b000e06),
(0x144e24c0fc781101d038403be00380e00e7efc00000,0x681ec163543d82da00f00b009005003021823825801c0194896345103d46024470b5c6595466242f802259906b64c4a8002e906408396c50ce23aa2042df26cd2c808a388664919859020614433194c278e208126c001009),
(0xfc01ce0021c0207c01f00f87001f87e3f3e7df0000,0x31c358022c4e2e045a42448c00300500700900d00f013815817801a41864c310402c6035a5a7728cc44de64280b3b92f9b48c9046504e301350b024ee53e66001305),
(0x608623b00e300298041f00f80fa6001c3f3f7df0000,0x22e20c12b12f226241206010404806802801809c08c12c00e40c411c573048af8212679e4a9b58e28c808ac530c1ed44949731e79986b24813095f011dc90218d91a6a2901308e307ac4313e0b09664900ca901276a193730e69b9a95201200110a),
(0x60f00f800f80000fc03f01fc1fc3f8fc7e7efc00000,0x7c800600a00e0120160458a001e02202603a04202f0330370035832146030a138c82204650095033994942cee7c1806a12d02d4f61e6e001204),
(0x2660330e0001e663f98fb0030018f63ce0e03cf7800,0x34a02080b00d01101a81501900700500301f81d825801c81a08c8a462985a059dc07a8b284cc410248985b148cc5701e75ca1351d6e03cca94265001005),
(0x1808ec119c03f1c01c0017008f81f07dc0267dc0000,0x3d83da38e48644a41248a4423ce01c81e807003023821825801c4195229864e69223139a54bc730900b81daa9b0d2445a4881230ccb2129703481149d0c52220830f234d6d28c44882419a4a193d221cdb121cd20450a82e6c001209),
(0x180b2c131c03f1c01c0017008f81f07dc00e7d30000,0x12b14e2482212092260065ec1ed24100840e40f401811c10c12c00e20ca4734131bc48084449952f039a36a663944b012c305cd2c534d144948882465ccf0605cd9804548c8f289ae484931c80b4441231e6c8292d996321c04b0a9110418791a6b68665125f21c485102439b5c1225869020a3c57341cd20450c82e6a00130e),
(0x700e5981199ff0c000f06618030033d9e60c0f7800,0x24724322100398500580780980c40b801811c10c12c00e20d0c79c4b20c130896f1a18139260190e14441214de41480f0a22399ccd902054c5d3528d0045c99964d001006),
(0x3e027301370f966020723c03c0071e0c0c01c73b80,0x18816a4800900d012811005003023821825801c41b42c925f3009433ae40818b374483089aa7a62c981a34a90f04c226197274410794e40890d4bc1350d837a64c8b6615088b90205344f371dd1040a692e64000e09),
(0x18116c047c1191c01c0017008f81f07dc02669c0000,0x4848c40a40e49044840448a44e3d801c81e823821825801c01952d7126088e424957369203902241c811735059a5a2884901c9332acd10410c99e4a61e40821515ccca3c8113220b9b124802436c4b3114511c82983664001109),
(0x1c3226074661fc0000f01e01f833301807efc00000,0x1119019228c48a6001c02c03c05204c00c08e086096007006f14423910b3340a1248137a8c910c897aa2259a6543620838f36496524806186628bd8e8024b6cd113bcd02924398a21001007),
(0x15c221e15861ccc00c360198620c30d061830c61b0,0x100876121104114916126001c03202c00c08e0860960070062641723c5e144c3364048899eb918a27052c980eb62e48899f30b84a4c81070e6d8908d88249541d3189905a22793e61001007),
(0x18126c059c1311c01c0017008f81f07dc00e5930000,0x78881c8a08088888189207b491803903d04704304b003803134af4cc120c4820c8b0246691b5408996e604e942d10044cc91e6a5220089973648ed1c4920a602995868824754d1058832040ad88e69001008)]

set_option maxRecDepth 9999 in
private def d19_10 : Ds := [
(0x18152c059c1311c01c0017008f81f07dc00e2d30000,0x2271af24612e1c12410064075ca2210085ec00e40f401811c10c12c00e00d47902265c113634417a483982452b5c400c2f11d257a50321c4e680254b9a224c7102cf2044ca9a20c03d22190266b8a07b9a5304e341146882085cd923b0f2044ca82e6800140a),
(0x23c21c61706196c02432c6086043630860630c61b0,0xc222224d22e24124a24b003806405801811c10c12c00e00cc51202b3cd8a001685392c19486136008a8333c9e974012412638ac889022b74073488f2045419be0d001006),
(0x4b821cc170c1978020728c0cc0074600e0e6183b80,0x70900857910893074920904127005a02403a03401400c08e086096007006d1898179a6a8802c6c95379847198e37090c9b540608201bcd26cd495c412412658386209df304990515d00490b99229001407),
(0x1900ec419c21f20c10c031836010c40de01e3cf7800,0x6b08a492400e71479c01603d03901e00604704304b00388320c4f0b9b34b0027b163735212010a8824b3ccb031972045479a20548e2e6919214c29149ec092239b50a882063cd7229910049659aa27001008),
(0x19302c701c387203103030631810310c7878f0319b0,0x83483002102902d70c79400e03d03901600604704304b00388330da42aa2082e476b90c786604884f605cd3a0134921258e2a616663422a2c96d1cc820cdec6a2478a48a882061cd72298900496598e2a001108),
(0x945249194c619e010035c023e003130d0e00c319b0,0x24820424a22600f60722722900e401811c10c12c00e00d8a802281483349cd01c8af8926d3922590db034ded340a488e6793c4c6cde990620809110414193269000f06),
(0x1a05249194c611e010035c0234003130f8e00c319b0,0x1a22040035c724620724422622700b40e401811c10c12c00e00c4998228641520b8067ad8748d456922b7c8a1340e94441260a019a8e6814911cdf268950045099066c001106),
(0xb0c23e011fe1f0003c007800780f03c1e1e3cf7800,0x4c07aa7801c01400c08e08609600710684c58f51a53395e75193104cb24422d7ba4120a6339640419537c530206621bdb2744649020e0cdb111070045a29ba41000b07),
(0x1158241b13831c060f001e001380709c0e4e1d83b80,0x41045201ea1e005003023821825801c018a2091a0d7852349d0c591e554c03834d27ba628850a2bc905c9333bd11024ea9ae0c531255c8f3245037441230662834628022d7cc32308669864f741b1000b09),
(0x1158259813831e0003181e001380709c0e4e1d83b80,0x45248a44845401ec10414009016805003023821825801c01882650e4f6c5d051600491117ccea2c08889e4f9a46e8824614c3068c50045af98646001005),
(0x1198258313b01e0001e003c1038076600e0e1c73b80,0x7b14005202404457897805a01400c08e086096007006940246990ec594e62a091041337a0b15a48699e4f1aa408b83014daf3208982e6589c7173db00c853508619aa4f741b1000f07),
(0x1158259813e01e00031806c01380709c0e4e1d83b80,0x1150a7802407a87805a01400c08e08609600700683c9ec82a65710438022e7c83330dd1048c29860d29269828f17c905541644a2678bc669022f6c05308c50045af98646000d07),
(0xb0c23e0187e1f0003c007800780f03c1e1e3cf7800,0x780e40f403802801811c10c12c00e20c720405169c2f2254b7b2406a26739640419537c52408c1273e028b4830cc507b64e89070045a29ba41000b06),
(0x9e023b019ce1c60087013800780f03c1e1e3cf7800,0x3407207a05a01c01400c08e08609600710662cc077a62c92d0b2b4ee64c0a498ef4166b8b24a245a183dd31c842748107b48188c6e902040cc5168c829860f6c5d2000c07),
(0x1050eb007c80700f08f027818630c3cd601830001b0,0x92092c83493093401600e00900604704304b0038032998144d70148e6434ec28a41800a6020f2091835a9d0045a39924931e4282d912cd08644505966691c8d8824954c7071991048e89ae05000e08),
(0x11542b061c861003c8cc266181a033f158060c31800,0x82493028c03d00e01500604704304b0038032206764c122c0cb23c051b1079990c898f25c073209b10492183a6a53620839330c8446441031e6890c499020e0c553690f22c1639b228000c08),
(0x12542a981c861003c8cc41e101b033f158060c31800,0x2d81c89891882092001503d00e00604704304b0038036148f1a4d33c40b311e371e65900a7325037ad84030b031e2848e6442e063c98d1cc8a6c412486029b8499020e0c553690d02a22798e4c000f08)]

set_option maxRecDepth 9999 in
private def d19_11 : Ds := [
(0x9152a3811d8130c18803060860030cc66668cc41b0,0x1a08908a891092873c81003901d00604704304b00380322a08748714cde97a1c7829a39908a8006b7c5d3488b2045a199a0c38d4523d68724062c81168a0c9848a82df14c87370990048a18b666000f08),
(0x15c241e19861430dc0318618620c30d061830f7800,0x8348b09349308208a402d01900e01600604704304b0038038c82a13e0c24c72891a3641e25054e8824924df01b5905a22798a418486d24c2a8b842445723860d9b0899020f545d3189903c9619a22d001008),
(0x45c23861e061130cb0c106061b0c30d061830f7800,0x92c6849308b893c03501900e01600604704304b00380384581509331c88322d328b0500a89104c72485e2542425059198d6441e408ac3014dca4c81163e039908f8022c1c953488f2041cb9a221000f08),
(0x180aac02bc0872e01e000478079701c01ee03055000,0x90c8180a891c7b40397ac04704304b003803014497b9a138cca1c4500a26b9114b4c5849020d4422c4349232e6a42d33612408aa0d3c0123262c99504902025cd511a5a89a8b16401251240808734456c3c012326259b56388201548934290d9ad3004592000c0c),
(0x400fe33800f8e1f1e7c7b03b038380e07070e000000,0x1088032d3915096001a02402c03c04401400c05406407607e096007206304cc189542590ad8ce0c790c072d270214298e41310ad8b1c1801ea08d0201c8b8a462491113ac2a039f08b26469646001307),
(0x9e0237011fe1ce0087023800780f03c1e1e3cf7800,0xd01a81cc5c31e007005003023821825801c419cc97a0a052e6c62d2f41cd32a8108b5ee90c82984648024e0cdb110c8198a1273db1000d05),
(0x1506284f11c3f061ce1f5038f01e060030301c70000,0x95ec068003646006804805408802801811c10c12c00e40ca450c1361c2611403309e15918a794eb331b32280c51165004c37885104c325a5881a4d1040ed9226e001006),
(0x1181e807f0f8f67007c7303b038380e07070e000000,0x2533091c0194b001201601e02202a00d03200a00604304704b0039035a9003a4510cc6d6162474cd2040856cd8f93a00301e270c25519641892443ceb0a80a08d0201deb224624a90f3cc2b014d2035ec83a64001308),
(0x24e03870040e071c0c0f0079c078083c1e1e3cf7800,0xb02280d3203a2007005003019817825801ac198ed496605a18a315b23c660639713b00b7164d998836017184c52090720321198961000d05),
(0x108e24b813381c70083821c103a077000e0e1c73b80,0x24c004805807808a0e00f40a40e58f002801811c10c12c00e00d28338b2031733aa009be25198241c5ca93db30c0435481068a219b8430cd527ba2d80870045cf9864a001106),
(0x9e02370198e1ce0087023800780f03c1e1e3cf7800,0x1300b00d01c81a81e807005003023821825801c419cc97a0a052e6c316603bd525c5841862d7c1c2048648024e0cdb110c8198a0f745b2000e05),
(0x2cc234671a792cc1c300c60402432308686f0001b0,0x49a004c9629c3862da48648201889c09e00700c80b003023821825801c818c0861029795c620d1372de092623244124be6872c418024a7b4f371132044ce58e68001405),
(0x19502c187479940f10306019e628c0cc6660c0001b0,0xc71250f5076802242920801201c03a07202c00c08e0860960072067401ae98c2a125003b5c5484821b0510402b99a45248131c506515a233cab902618306d99620928893214099c8f6b869130e57400f5cc246a8e398228924cc8024b0c453298310404c9ae4500120b),
(0x1840ec119a09f38014304c002784f6c09886c0f7800,0x1cc00d6432471e522700f403805801811c10c12c00e20de09b9a921845089ea0b5c021e63626408a0b35c0cb2b0106a226925a38bd4414c3239992041259ae2851c440c8116cc6769023882429a96680249444b3614d10410992e6c000f0a),
(0x184c2c1c1a0e7380140c4c0039873630862630c61b0,0x29835441441c490012c823c601e807003023821825801c41ad116c01248d8482e496450a1cc807b9a619522405b3049f139043099ea48905980ee0a9e7734b3308026a9e198225919420b9b3348f1291839ad11041320894e6cc12344b26351182d4498d6888204649331906c9ad324401100100d),
(0x18056a207a119380158041802784f6c09886c0f5000,0x8b880889c9086ac79891089091c03d04704304b003803010ad720261b1ec821469acb14c8e480c510cdd25383110e0429e6a5a200915914ccca24062886479b8c9882455c11361c906ba4198a2a000f08)]

set_option maxRecDepth 9999 in
private def d19_12 : Ds := [
(0x18152a219a107380158041802784f6c0869880f5800,0x2440ce22722124100f401811c10c12c00e00e2e9166a30981828916ba47809815102314013748e60452c7ac25720c59016e441914b131048ab81a685a620821932c8c71400e08e6a89041239b10495339931048ab8226c000c0a),
(0x143e051f8c1fa60060f738007880400e0e03cf7800,0x456016c9445a00300500700b00d021823825801c41812a6ad0408d826401274ca9320e112da07a54428d863c0a99022b718f20416e9b2252ca0a73d8d344e41b5624bd01980ac340e88824a71cd10414e9166c000e09),
(0x38624f010ff1f8000780fc0f000701c0e0e1c73b80,0x7b12123002403401400c08e08609600710708b9ec90da1989054bd673289300dd1049819b60231c892c8117cd10186626bdd1648438022e0c9b3608700498d8866e000c07),
(0x2f024d810f8fe300107383a038380e07070e073b80,0x52b7920807327116004202402c03c01400c08e0860960071066816646bdd1648858ba4083da132c62505e79a6401057348ce053d031050f9aa2992dae8820624cb2618b0049849ba2d001107),
(0x59821c314f01f8000780cc0f000701c0e0e1c73b80,0x1ec0c45044c49000d011015016805003023821825801c01a5e43962099a482ad2c3826622143740116066d908c9800e824cb178d91049a28066e001005),
(0x4b8213c14cc1e18019828c30c00701c0e0e1c73b80,0x93803d9108248348108b401a01d02900a00604704304b0038035aa4089df32b8844c5524166f82c8b82931448b378db2041c18b262001104),
(0x15092546125c12e0158040182625800cf8380c319b0,0x83891c6a489081089c02901900604704304b00380351d843480874ca2440125b2698840a6b8ec1a4c82bc6d71e069922539620229f26cc695c811606029a087835d12cdf2189100458192e69000e08),
(0x150c2546125c12e01580406021a43030e62630c61b0,0x30888829c6a490489c91c01900e00604704304b0038031c0125b92f61481129e781a4e9952b9022c44c7022510045839ae442322092d33440623c1ae8964f984888024b1c533608f053e459ba21000f08),
(0x18096546125c12e01580406021a73030e62630861a0,0xb79009029211011228a4803208e0860960070066734aa78901381697b2208346222640820a46ad4c4b220820732496d2c40753e61908457343234d503ac72041049a62c09e00135d17cca41c811622099ad23902085c493608b153e419b607000d0b),
(0x18192546125c12e01580406021a73030e62620861b0,0x609241208e21229109009028a4803200c08e086096007006e01d4f60865219639020824d316082e6962081e6f09e00135d17cca4440121ae299b1288022c5cc72208b153e478066d001007),
(0x570217814d81e300107103a038380e07070e073b80,0xf64c16f201241008404805807802801811c10c12c00e00ce800d534b84c0a0e90826b60da20ac6013cf3545221bd019820992a508b1f320ca2319b2041c58926c001006),
(0x152829701c4c1007c5981ac23c00701c0e0e1c70000,0x1582031482489889c4108ac03d01202900a00604704304b0038037998704d4e4b512232302852298ca6900eb54c9148dd00458198a4d001204),
(0x307036380100ec0e0807303b1c1c0f027070e073b80,0x22ac400900b01280f0112e0005003017815825801a818a2a22c127946110c327c660531662a80b6ba70910619c44f9254858c4b0298f98651000f05),
(0x24e20c716071b0e03c06039601c001c0e0e1c73b80,0x3d8b482089c92c8b893801e01201601900a00604704304b0038033a64083553445e62a187726646810a882493cdf068dd00456190a6c001204),
(0x1f026381278fb70020761c1038070e07070e073b80,0x5ac4006327110804a02402c03c04401400c08e08609600710611a1e7136604a8c58024b64dd1214915c810099ec4246b1394d04cec7441259a6581142045b37a428199d1040ab9924c001107),
(0x4071e1c707c0ff81e1f80fc0e01c070000000073b80,0x21101140c58400340180280480580780880a80b80d80fc10c12c00e40d6c911409b8cd2a4f01bc13320b108d60645426cdc53264824c103bce8304b12412f00c4c3ae2a705a0001306),
(0x1047281998c19a00c58c53e2c007060cc0600c319b0,0x22a00e60608c22b24624a225229004403801811c10c12c00e00db24c50e5cc500c1ac4b911904e26ae009243114d063c4105166c939859022734dd0509320450d8066b001106)]

set_option maxRecDepth 9999 in
private def d19_13 : Ds := [
(0x61f00007e300e781de0701c01c0380e07f7ffe00000,0x1a9a049c364016c1400900b01500500301901d00f8118138019c190a6982501bc2e635485ce2238d3210660199a56116a6cd904c5003ad4d4321109c0949d6e54e2c8350091586205c278e40138612b08d32daa4b27119c48001209),
(0x40c1fe180007e0c1c03f81fde3bc70e07070e000000,0x4533c00d8ac91c01201601e02602e00a00603703b04b003903525113cc0e1b4402192588963605ae3b113825ea92d928be64719a5521233cc0e1342100cc27c504395f25a193815a6720e992a701386d001108),
(0x1044e81878c0760015831382c6070630c06030c61b0,0x9189287b88ac8a478c00600e00903d04704304b003803235d31a648882032ae09735f10110b3b5e91102303511041639266422e00925131c5ac3c4122aa6e818ca802272c9d3611110492b9b603000f08),
(0x244e11871c07360d583538006070630c06030c61b0,0x123114924007b03115826915125001201c00c08e0860960070069582686b08118a5054df13b4c3735110492498e0b71640829f3344e63c41053a4f99488882495c1b3191ae9bd701c811001107),
(0x10a3282999819400db0c260061b3010d0660c0f7800,0x8b002102579423400e01601103d00604704304b0038036c60c92a61308a0791c329d8b4a0a9728cd7c990001ed5a8ec28d2471e20920305cc420cdcd448901c4ca9020c2cd3168970044e89864e000f08),
(0x1ce0058e0381e303c00f0381c038003e1f1f3cf7800,0x42239a00eb56018c8a46430a1d600300500700b00d017011813815801a018c4b9b2240064d280e133a4f6416102e2c90ca4308c74814584dc879cc8029cf49670001405),
(0x41982730028f0299c267103a0c007660cfcf0003b80,0x120896002a08b12076805a72002403a03401400c04e046096007206f720092924b9b4415481364607195a90496443e6e19e06644530a8045c8092b50f9b843049530998783489020af92e6e001207),
(0x100f28319813f380056c14f84f89358026c04c30000,0xa19070d7924910913924003245920804a45043807a02201c00c08e08609600710647aa6830403495898820d5ccf23290118a60915c40a0b204d4473c422a9e170e68881ac5c8ce3a6008b84a786609222559e008a4d36c982239e8196615016d8024664cf149d31048cb9b60c00160b),
(0x1011e80678307380056314f84f89c58038c060c0000,0x113924102112114123124825807a01200c08e086096007006113d609a4a619c060b04d3952f58d472ac828860069a2091d7064d2e2c412192089a966882093cdb2610720410e8966a001007),
(0x4131f660011f0531c4c741c183b3830381000073b80,0x24d14100654400c50400480580840780280180ac09c12c00d20da1980625a4ea419c553c936480971920530927cca62a8096124f9b8436c43302970410ce9bca902992001106),
(0x40cc36180147854cc5335060e1acc00c1861c2001b0,0x24c0116210c30851010cd103003806405801808c07c12c00ce0da911433021673404801d699066d0c0536a64042ce16ce024c8a732064400ec549f3709a801d699c241001106),
(0x587002c705c0e381d0380e38fc1c070001010273b80,0x73c9405907b81c848401201602d02a00a00602301f02700338308c478ba6c40123139310cc0861d8e945401b44b0b8624067159d89189d20cc115a5467952484da7020c5226137c90d3b8624063301d89001108),
(0x1005e81878607b0002b32a78a7ab01316018c0c4000,0x24922624820420622a24624a002401811c10c12c00e00c4f5a8e941023009eb511263846032a008a1b22cd843c4121ba6b824c59020a64db142d30048679922e000f06),
(0x3f801c3e1c3e387ee1ff0fc000000003e3e7df0000,0x8c802500600a00e01203161c01a01e02202a02e04203703b03f0036832888c185735480c0acaa010e330a063b9287aa206a12e034f07c666001304),
(0x30e0307e0001ef1c038f9c7dc7b8f00000003cf7800,0x4151401601a02902202602e00e00a00603b03704b0039034a09018262505e41024f98523544c55cd87741a0930ce034e592e70001004),
(0x30e26071287fa3e04075e0003bc00fc7e0e1c00000,0x1081cc9c44e48e49a00f00900b00c813005003023821825801c4198a03926e130686acaf20c53098083c0117326a9244379833049b15a910049899ba27001205)]

set_option maxRecDepth 9999 in
private def d19_14 : Ds := [
(0x10e3f07e0601ef1c03809c05c7b8f00000003cf7800,0x7c401d01601a0413a002902202602e00e00a00603b03704b003683399a0741925cca4101af98523544ec5ccc5682507106150a6f6a1c9001204),
(0x61e180f600fac1c4985b004c36026030c07df0000,0x1949148288949289388b493093401201a00d00a00604704304b003803526408b0f3341ca6441071e66924ec88249740d3515b0049049ae2f001304),
(0xc0e341f0380ebf000071e001c4388fc7e0e1c00000,0x2098418e48400900b01300c805003019817825801ac1bda589062984c0521805c133748ea3a26974a0b030436c8338998558c4b031e19466d000f05),
(0x40fc0381ef8e00e3c38f1c05c078080000003cf7800,0xb28200d1d001101301481d34200700500301981781b801ac1a8132a50621e111c84c20670581a77ba662b22d02c6412c33929a860462612530360b001105),
(0x10f0288879261c000373646121b30030186630c61b0,0xe520720a24120124500180380580f411c10c12c00e00ca66bc4c0cd3203912041849ae234a987320b104de111caa9026d818c512831049b349112041838ae6e000f06),
(0x102b28c319b01c0005f850383c0077800e061c33980,0x1662051e122620722720622900b40180f411c10c12c00e00dc39020c14d51098912a20919e6d6a6082c4933c8c7349058ae0d9a4e6911305cdb1289900454198e4e001006),
(0x103c286619861c0005735460a1a8c10d180630c61b0,0x8ac92c00678c92492878400e01901603d04704304b003803798480a8f32a40e544106224498ca099ccf6b04a0844589a0b4b6676ae068a4530c8e23c8d05a6618b427902295cdb0111120454e98e0c001008),
(0x105c287819981c0005d3516089a2c04c185830361b0,0x78800601d00e03d04704304b0038030b5f23c50512e61996425c0ed7c5cc802461c493510d20454c83a63232008a8d21cdc22c8114b66182c4b802282c9b309190048c39aa2e000a08),
(0x114c28c199981c0004fc58181e0033c198060c319b0,0x82873402580c00e81489413c78400602d01601e03d04704304b003803590ca2bda819c0628ce48ae0d9a04a8820c74c324b4d22a20788e64001304),
(0x1158287819981c0005c751c083a1801c30706073b80,0x1109009209241260e6803205a062378f08f2005200c01403a02407a08e086096007006b7b589418470810b4b04d78ce103990045469166468c4b0a1333c80d189614a267800225c0136bd2819590048ca9922e001707),
(0xa7024d812d81ab01038083a0383841c700e1c73b80,0x22c004805808402801811c10c12c00e00cc56c09379e48899b03c5459326431620931f36c0846c01153e669146992e2e7cc3010870045619266f000b06),
(0xa1c248e128e1a1c1380007a07b8003c1e1e3cf7800,0x2602203d02d8386bc00e00a00604704304b0038035250664db12c0e96c0117b24a9a0647ba505c45308e4e7922b98602000e04),
(0x1031e4671287fc0e04075e021fbc001c0e70e000000,0x3d635c45a014bd229e00f01300b009005003021823825801c41bc0859c83509213154d4add32480f44c1138e02604d204c854adcd51412710cc6a56a7a1414c4133c1800a869120cf21d898820a3cdf240c46796209ada1001109),
(0xd30267015b01d60000f418007a3003ce0603cf7800,0x14f18f00e64922b005808403802801811c10c12c00e00cac8022a7ccd2398f20418f9aa257aa20830d33c8a63c8115160c9bc640c0537b629908700496f98624000f06),
(0x20fc38700601ef1c03809c05c7b8f00000003cf7800,0x1a04502202602e0410293c471c00e00a00603b03704b00368381caa04ccb4312c5cc0d89a4571c819c8628a9c96906e035f198a41001104),
(0x24e20c715871c0e03c06039601c001c0e0e1c73b80,0xc5ae18f10f007804805806402801811c10c12c00e20d07519b3049302b4f34a90581a441c9915c1d313c28544107b64999d079bda991a258086f985d004991000f06),
(0xc7020f815b81c70020761c1038070e07070e073b80,0x5a4222d22124c18f002801811c10c12c00e20ce912c3300d0d51971049cf990ac22e20939e664caf6401159a459906a8820f6cc520886f985b254410000d06)]

set_option maxRecDepth 9999 in
private def d19_15 : Ds := [
(0x901e6071447ff0001c010391fa387007e7efc00000,0x92803583c73001e02200a00604704304b0038832144d0cc0a70cc27156a980c120d2d8824b3c113631b1049699a20750a4e78cb334483115647b9413012c8024b3c5b3422125a62d79e6c000d08),
(0x9862670147f1f00000703c1fc1e001c0e0e1c73b80,0x83c02201a73003553c00a00604704304b0038835026f720c93b4aa2a50e79887982125bdb10cc6c110c7425409bdc53bd254455224cc30c0116bd8b909838024b0c45368e025ca2d985ec000d08),
(0x97026581478ff0000380839e3a070e07070e073b80,0x8ac79c03590402101201601e00a00604704304b00388343dcb525a13880692e2d7b2648158d8824b34cb0214d1041ac9126b188f24454f0a6703166463d726c4430b9f33c911494d0049649b62c000f08),
(0x1101ea071447f8701c0010391fa387007e7efc00000,0x245004805a0f1ec22a221007808802801811c10c12c00e20ca62046f72853008612aa6071226185cf54c022c4c96401259e2d9a14293dc32ccd122511041ac92e67001006),
(0x11862a70147f1801dc0003c1fc1e001c0e0e1c73b80,0x89892001a02200a00604704304b0038833bdc8324b3228020c9b1040cc70ca43bccb4cd5101cc97222a9166462e408b47014c2e3a48888265918620cd8d8824b80c4c985726c011000b08),
(0x11702a581478f80e1c000839e3a070e07070e073b80,0x3d849a41e016c4201080900b00f005003023821825801c41a81373ce3405a23806d12d4973d02722478a83348c629bdc13c931420433a9219b9e07092a185133c4065c810616648b5031382754d2f014d1041ac9126b001009),
(0xae02493162c1f00000714c03c36001c0e0e1c73b80,0x83007b14915122113123002403404207201400c08e08609600700663a4aa902648bcc48a0e5549f348d71049819b602001203),
(0x10f0248876119f000130121967a8c0c01e60c0f7800,0x40248244648600700b003023821825801c01bc6920227328a8702480b44c1ac8c4c8106962b99864128313c9f3419710492c9960d000c05),
(0xa2a24c316701f00000703c1a81e001c0e0e1c73b80,0x92403d81c91481881491c02103900a00604704304b003803312254412c7cce74c105892469bce6920b1541f348d92041a29ae21001004),
(0x1021e4ac164c1f0000980839b3a0726130c06183b80,0x24a1e424e20b1c12490ef22d201221007404806802801811c10c12c00e00dc968a4052ccc3a9c611e69686433286d0bdc9008ec6c01242e64895e24a8613ccd001571041ac99248001406),
(0x102b24c316701f00000703c1fc1e001c0e061c33980,0x114922903923902924804200c08e08609600700620ad0c8824d80d2853dd1234f3318912a2099bc67702444acec534ac1c8115866d808e9820b1248d378872041ac9ae21000d07),
(0x10ac24cc16419f0000130f01f618c00c26064c361b0,0x81803991c82481c8a400e02900604704304b00380341920394907cd4419dee8aa69920ee50cd242c934b8ed4824a5918343ce4345501cd2c6c0122862b9884b8820d648b30a49019e269be48000e08),
(0x10cc24c196581f00010301e17e0f000d98060c319b0,0x19c38a01ec0a44a40644e00700b00f014803023821825801c01a0f37ba24919a520cca2ad13041c8394066926e8a86780088348b3789b00456c92661001105),
(0x10ac24cc16701f0000130361f618c00c26064c361b0,0xa1807a27901911903914801c05200c08e0860960070068214ef1aa66881c72286b44cd20106e7a60899a4721a481bdd04ccec2c8115866d8084b8820d648b30913041e269be43000f07),
(0x7fe03ff03ff07fc1ff0ff8ff9ff7fc00000000000,0x5405c06406c07500604403c03402c02401c01400c00608608e0963200a11194861dee8820d64d72520a71988298520001203),
(0x4f002003e783ff07e3e01f01f03e007c3e3e7df0000,0x4403403c04c05c06406c08a02401c01400c08607e096007206851a674bc108c948782074c8d38b48c59462985c0001103),
(0x803e9e013e1f403df000780780f03c1e01e3cf7800,0x7b26802d24803403c04c05405c01c01400c08e086096007106d5306b48a61900e88024e344b37ac836894998580001103),
(0xc1c2c7015fe131c000f7c000780f03c1e1e3cf7800,0x44a49600b01701c807005003023821825801c41a9077192b99580236408bc3014c6b6150691e698a86414c2f8824d81061989b2045f0000d05)]

set_option maxRecDepth 9999 in
private def d19_16 : Ds := [
(0x9e02bc013fe107c187000780780f03c1e1e3cf7800,0x580c80680880a80b403802801811c10c12c00e20d69430ea34cad019659a1a70258a31d886c5724cca74c945432269b46f882047483310c81989d27c410000e06),
(0x7c02ce015e1f203d0f00078780f03c1e01e3cf7800,0x93c88403502d01601a01e02602a00e00a00604704304b00388310c8b0cd3154982091c362a608ac6412433049515a0e5999f16c012001104),
(0x301e440f9381481d9c021c01c3c00e07070e073b80,0x4840398288348ac93403180400d01201601e02200a00604704304b0038034a1ac53c333c80d5459219e089a4cb9020f24dd12a1b3624e388642001404),
(0x61c248e1801f51c100f1c0207b801fcfefe0000000,0x442018c9c40a41a00e80b00d011013007005003023821825801c01b2008b9aa320a968887184d32c40e8024c9a0ea3254e8820f64d3241cc470e006ae65001205),
(0x9e26831d0c116602074f0103a076000e0e1c73b80,0xec9a45841041645000900d01101c805003023821825801c019487719a89ad405a5a8740122cc89640c83966b891282b17124cf030df0045aa90a61001105),
(0x1a626231c4c1346008773004380701d0ec01c73b80,0x22a20c20922c20422600480680e402801811c10c12c00e00ccc244b25ba693ad443162e41e6c71daa498b3248075480c7a62e9998929c925ccd070db1041e298648001006),
(0x30e27181b60103e0338203803bc001c0e0e1c73b80,0x1c81ec0e48e45249200f013018805003023821825801c01988089e69429856a9c943cf3648035c81078a219b92a39111048d328dd10496180a6f001005),
(0x2a627c01b0c11c6017804380388701d0ec01c73b80,0x51862489091c8989248a492c01a03100a00604704304b00380329269545a83c0c9219478326b895278197154cb220d12045c183e62001104),
(0x266243c18f0141e1618403b3000701c0e0e1c73b80,0x93c4b48180318348b401201a02202500a00604704304b00380352d054c4d323da364810786628b9a5910f134d7050df0045c198a4c001104),
(0x3e026831d0c116602074f00038071e00e0e1c73b80,0x5987209188988208a001201a02203900a00604704304b0038034a26b640f1228a3548116860f98909314f004d7120df0045aa90a61001104),
(0x2b824f01bc01076185801380382701c4e0e1d83b80,0x48a49a018ace40e44a45a44e010814805003023821825801c01a98e6a1e99acc01be008b83214cc53c90d82e2999087931315c0b368dd1048c180a6f001105),
(0x2f024d81b18118e183808380390701c700e1c73b80,0x20a49a40848841649649e00900f010805003023821825801c019d535a004715262360c5c5522ccc56c1126122b998ab8a24a6ccd020d32041e29ba21001105),
(0xc1c257014fe1e00000f3c023800f03c1e1e3cf7800,0x78c3bc89400600a00e01601a02202604304704b03d003883424f23316e502653adcf9a0c98a86414c308b24d78c91041829864d001004),
(0x730247819e0103e0c3819c00380701c0e0e1c73b80,0x3981492491081c01201601e02602e03100a00604704304b0038033a1245400e34caa4996579e409b0a6424f264d5020db2041e28866e001204),
(0x1f023381c381281d438103a1c0070e07070e073b80,0x4805809407808802801811c10c12c00e00cc49824b6c1f129893045ab8164f189c90cd91449466c4125be658106c8820e54c5208c413b26a82648000c06),
(0xae023b01cb01203d07000783827003ce0e03cf7800,0x117090925910920807a04a02c03404401c01400c08e086096007006110c0e22e2c9a48b1302344dd201db10494f99606001203),
(0x11e02623154c1e00008733028c00701c0ef01c73b80,0x1e200f62a22b226006802801811c10c12c00e00ca499932535d038d12045a29860c32e403a8b174c86391ee8964a9ac6c8024814db108871041af9a241000d06),
(0xc1c257018fe1e00000f3c023800f03c1e1e3cf7800,0x24b22500580f40e403802801811c10c12c00e20d2853cc75ccae0124d7b222806632992d43dcb028eb7992591e688a86d9020414d9108c91041829864d000d06)]

set_option maxRecDepth 9999 in
private def d19_17 : Ds := [
(0xd0c25e018fe1e00000f1e007800f03c1e1e3cf7800,0x24700780f40b403802801811c10c12c00e20c239345161c8f81d315a1469964f3a0cf2c9714cd4418a6183db16488d902031443360c91041829864d000c06),
(0xce025b018fe1e00000f23813800f03c1e1e3cf7800,0x7a04404a01c01400c08e0860960071067482664156e7a8c57b8f3549315924d7b22280663398a97cc1254569019a7629e85b8838022c1483368c8198a0f6c991000b07),
(0x7e0000f0000fe01fc07f83fc3fc7f1fcfefe0000000,0x45e3a249000300500700900b00d01101301501f01b81981d801b01848230e514012552dc06a50c7ce0c83d4e6a2698acb190cc414c270414c0356973e68001205),
(0x501c378008700003c07f83fc3f87f1fcfefe0000000,0xd3a0022c5001e81101301700700500301d81b825801c818e0130a602164711c9180c062cc2339424102668450964d6a73e406a54e0358b9be48001005),
(0x1201ea071887f8c018c0203a1c3c00fc7e7efc00000,0x1158f39259070e4922002402c03c07a04c01400c08e0860960071063115847b9613004e7ac612cc86029b1041279a24c3a1335324d8022e5984588243984c45bdd3014521a1500498989e6d001207),
(0x1300ea861887f8c018c000781e3c00fc7e7efc00000,0x2d21910911801c03c07a04c00c08e08609600710662cdcb00de46890d8824c4ccf0510d15b8a290e61532408b4f044d23208a192e6e898ec902084c5536a9b10410c9a647000e07),
(0x12862a8318c3f8601860103a039e07803e3e7df0000,0x79872083803590401201a03d02200a00604704304b0038834c5b3648e8838c2196449ade1538ae7914314c2b004627ba608964b4c10d8c9933b8c66c4103b268924619ac4e7c8b121d2899992041b1001008),
(0x117029087a11980c1b00221a4623033c1e60c0f7800,0x1218f5120905900911801c07a02c00c08e08609600700685b4e448e209bc8891c730c5cd111cf8816d08c4853600924d3644ae5c9028860498c8312c310491371991041a99166a000f07),
(0x103329419a81980c1980121a219b06c09e06c0f7800,0x24a22208e20c24b24c00380440f405801811c10c12c00e00dc792a2482c4198553389cf80e4472a2382c33148e96c01162245998cc882482c133689701c8e19ba2a001006),
(0x10ac294c1a8c18031980109a0998c430e68630c61b0,0x9088a092c8088148b401903d00e00604704304b003803104d251e655bdc604d6f5050261dcb81cb25443312512041a49b2234b22083473249046c01240e2c9a44591e2a0cd7070970044ee99641000f08),
(0x11a8294c1a8c18061980103a03918460ce8e6183b80,0xf49268379260f0806267006b00910804203207a02401400c08e08609600700696441069668911c312c2a3ccd0001cf12cc33a9a170c4a0acf3344067b9075b04a081289022c241b329591041a99a244001507),
(0x105529819a981800db0001e0783033f150060c319b0,0x3907a88988a081091001d03d00604704304b0038037220b34c921c4a26c0116064a9a5419820d4c592129b0049229b22122e081c8b3331ce2c8e48ae68818c488d103cdd228932041a19b22a000e08),
(0x114329807a8618301b0000781e2c00fc667efc00000,0x20124124516e00580b40f407801811c10c12c00e00c83138315ccd02906b73e054866253220925133c1a6284628ae6e911099020d544f36385109a0591263000e06),
(0x1005e81878607300054f5598a62b01316018c0c4000,0x24420624722924904b04c00180240f411c10c12c00e00d6451d231442d038c3915117c00c61640829d33450b1c81049e648b487882096cc72598b20450e9aa0c000f06),
(0xe302718031f0931c338203983b3830381000073b80,0x1cae220200920829a00b00f010805003015813825801a4190c902a2d93e65799209362a24ca1846631496a024869014d8a5f328c4a025619c251001005),
(0xc98270c030ce99e018720c1cc18701cc1c10003b80,0x1c82141c400d00900eaa2005003013811825801a0185a460867499008a16a924a120a05224085aa70944624810c7c83368c486264d8866f000e05),
(0x1047281998c19200c58f53e2c007060cc0600c31800,0xc62624622922a24a08608100180f403804411c10c12c00e00dc592a0089ccd6100a7b1260944331640828f164dc25c0124b628984ca80227649d3289320450b83661001106)]

set_option maxRecDepth 9999 in
private def d19_18 : Ds := [
(0x61e0c0f300f2a7d56714c2b009858030c06180000,0x93491489c8108189288248b401201a00600a00d04704304b0038036284e0a0b320c045441243a65830ac8022a74c9241db00492b8be66001204),
(0x18702538ea3f0201d038303b1c1c0f0200000073b80,0xd26864122001492002402c03c04404a05e056096006a07018a617498b028857c8d38a548594ca02daf9c644001003),
(0x11c3d0fe0701ee3c0700b80780400000001e3cf7800,0x58400622459401601a01e02602a02d03703303b00360320e33089cf68191112630b9ed030e8334b3925cb614f29a0cd8300e000f04),
(0x8cc26c602c78a4cc0cc0e1b6610300c1861c2001b0,0x2411cb0850c324d24c0451010038c1006405801808c07c12c00ce0c833b51254df15c02f7444c424e0449505c663391e5309a1531209b9e43810d1c9535844801d899c650001206),
(0x247211991c19363058f53e00187060cc0600c31800,0x31c49601ec5240c48c494456008807003023821825801c01b8b20414f99e266a220924530c1663c4122be6e828ca802272cdf270932041619b628001005),
(0xc662633023f0a61c660303b3c180e0200001c73b80,0xe810600856100680e40280180bc0ac12c00d40e019c4625b14e91cd3015e95116d31c922cded521638a80b60662940418ce035b14090e119845262c0a000d06),
(0x1c02ae00be06103003006000a9aac14d5826b0360a0,0x1cb1cc1eb00e40d40f411c10c12c00e00c497156d04de7091e81194e1b58003566090a2725e17244079dab19561882053cd3212452040a19ae2750e208189264d083401220e6c8a98388244540d342c520442999e05000b0a),
(0xc22a610b6047c2303006000b62931b126c04d060a0,0x19e016b4a35444834e38a008806c8638e05e39809e00c81a81c823821825801c01a4f30446b91a040a1ed2b94c14c127cd6a624312c04a7450f984a0626069acf11c88f58e20910d33c1278189288deb9a523882063c97321c710488b81a69001609),
(0xc22a610b6161c24c3006000a9aac14d5880b0360a0,0x23c03d89071c89491489890c73091803503904704304b0038030110f6b0c21b94c1c41221a0f9a961882054ccf213c710488a8326660e20819f3249490c412116079ad44902061c5f361cb0048498866b001108),
(0x14846a419a4c132012d86000ac2274004e4e1d83180,0xf49239011231138a6121112806a05207a08e0860960070067010c54a96f434438820674c32601e809c654b48a61a0088c3274c482441229e099ad25902075cd1120871048269ba0c001007),
(0x4a2a250b25614a4d2536000a9aac4015880b0360a0,0xf62422524322614c10e245246011c10c12c00e00d0d64c6230141225677484f0c4b048620909703cca7148110ae69815c68022364c927b092040cf8ba6358a40814313cd2f3401223a638b1cc4cd638820f924ee9bc315c810000e0a),
(0xaf003b80e38020e04071038038380e00f0f1e73b80,0x920b80c50c58978f88f9008a09203302112122002402c01400c03e04604e0067069431d37996d51d0c7996e4ccea68971985f002a431c570548530bc042a4073350c9b9cd2cd8649100394c801d849b92d001607),
(0x703022a601c60e0c048c1218a18432311806f039db0,0x4bc53032833882490401188c78c03d80c04102100e00601b01704b0039033158d5c913228677ba2a80a614808c900a8599b31c1f1482672086112a0f8a4f30b804448061acad9b083300ac5c9b342da60148c90e68001408),
(0x1c016e061e027150038070009609314c2658b0361a0,0x868f21229120968770879040c5074921111001a032e58d38f6006a07207a08e08609600710613bc45439ac9800e40ca1309e76a0ec68925906202b5883bc530b804540121a6668ac47781c82b43362a113264342e64826265c86754c8c44c023be21915668820a4cc9219072044c982a6b00190b),
(0x1c02ae00be061150038070009609314c2658b0360a0,0x1229231129121130f50f6006a07207a08e08609600700723a831815285b1311cc92520d05b0f3048418a20573583284c77880861de550a41881649022334133528d00488998e2b40a40814f164c270c4102a26c90923882065cd52230310484582267000f0b),
(0x4ce03870e0702b00507003883ac001d800e1c7bfc0,0x1170c8008ac58f6917898103926098913864896809323803c01400c02602e03600640624c8107ae2198c419240f83971195c4519a879e6c081f012e2d1a64313e4980271584e8300ac711536b9a4019079a8ac001707)]

set_option maxRecDepth 9999 in
private def d19_19 : Ds := [
(0x700c213181c18e03056014980989358026c04c361f8,0x14c10c0cc14f14b15120920e1e808a2412072081e720d22e22700641040f411401804c03c12c00e40c644a9ac99d66911323306d42e67191935350672e4c348043a46b9b44a801110bdd32b950902618a0a249a4022ce364dae0aa0244645981a71808b4c993324ed9b0d259003001b0a),
(0x1c046e019e00f09803807000ac0a701c4eb01d83180,0x2252062220cd2421ec1c61a80045c71eb00540d40e40f411c10c12c00e20c0d58ca40a5c778403289e64358e03ce32902b725a06ac2428d2f3ba4641d9350e028b2265a26a148304198d14c121c4272c8105a66a891275cd448820592c91048a999e0a00140a),
(0x1c02ae00be06115004c058021601334d2658b0360a0,0x1ec24300e5c92251ea24500d40f411c10c12c00e00d303316a39243895ac71de29850061600909110cce99118b51c713414660ca97c811724d0044649aa4b5124088d33341670c4102b2429a164902061c5534a052040ac88667000e0a),
(0x109c2836141e7a031300079879b3c20c861830001b0,0x73003972c83c9247b402988430c00e01901600604704304b003883232008a47254dab93dd38a202685835aa448452e684ab408c7981ee70487188d22c4023b9e1596688808d9020a64533190700452c9b64a001208),
(0x1482aa40ba461930122c4c0216213600a626b0360a0,0x2103969c8909187b09147a490c89404704304b0038030b0af38c4e0494e3a6482c01162d82902050ccf171cb00442e90a6c5924088d3044cce2c0121326189d26802235c913220e99ad90045d2000f08),
(0x100ae802f8187f00014c0279580b313d6618c044000,0x22722624504c228248002401811c10c12c00e00c0f61483324470b8cc410a2805a05a5c768e2a901891c4103ae4c9900f614e3424440b510044ae92a665924081d3164c6a440123362e995c880225549b3330920446982e67000d0a),
(0xa1e300fc00f26616600cc330198460c0c01c73b80,0x20922b24c24f22e22f003404806802801811c10c12c00e00ccd8aa40591e5395d034811491874b220920932c1cb7c01251a279b4ed8820f3495359591041c991268001006),
(0xaa022a8107e10fc007305989e23c00c061830001b0,0xf401803805810c11c12fe0c00e20cc51242a44cf10464f340a31103311985448130c4e25c4103be619308d882097cdd2191d20414f88e6d000a06),
(0x9702518717e1930c03c5f820623003c1e183031800,0x7201204320801c02c03c00c08e086096007206e04da8389414ac642c0cd9be2090c8c882451182f3a0490a973031c93bdc5430ca98001338ab610e343431040449ae431be408914d340a6902658b06f2286488640815e6690310404d92e63000d0b),
(0x503e141fc01f19c19801382381806001e1e3cf7800,0x9308b801d0258b48bc00600a00e01601a02204304704b0038032354f1840b14d8d7808c9850248ce5325518390b918a93a1726c0111844d53e6e2018944cb1049e669c015bd4e2144619cc99a151040b2001108),
(0x1801e33810f811f019c0103a1c0070e07070e073b80,0xf40e40b60d221004805807808802801811c10c12c00e00df104dd0308a12258168e40522672c410749eb228c682df2736648950913472028f3618b1041ae9924f001006),
(0x1801e2b81178f1f019c0103a1c0070e07070e073b80,0xe40b54b24a004805807808802801811c10c12c00e20d0960cf303432119f2041cd9962429a2082df3249c66c4105be459910913472028f3618b0049eb8b664000f06),
(0x143e23070c070201d7c0003be003f0fe7f0e1c00000,0x1171178c81039139009f06d60f7038038803200c01402402c03c04e05609600720683a8096c66b83de769113024aa304433398099644180d02c5840b8483ae707c5aa0240111467740d122d092280d81e2f001607),
(0x18e229f1147f18e1838103ae00077007e0e1c00000,0xa70d7806ae0807b26923920804203202402c03c01400c08e0860960072070736289bce95c86233c8e628250002228cec799c47ba699020238d031314199246895077cd2b901ae80c330098691624001407),
(0x1811e2a71147f18e1838103ae00077000e7ee000000,0x16e14e1c91ac00b52e1cb167005804802801810c11c12c00e20c622b88a3b02601893694121ac492994c234520ac049014d5b125418011186951c8e2a131041ae99e4f0822a7b9871a0411bcc250224731079020f5cdb14886571a2062a6100110a),
(0x1f022bf1178f1f019c0103a1c0070e000000073b80,0x35e35838848838200680c80300549a29c00900b00f011012823821825801c8184628b1d30494f4242d14c033a9830c55204d8e788627cc2a9018e898937357241530001505)]

set_option maxRecDepth 9999 in
private def d19_20 : Ds := [
(0x33e36780007e33e003f81fd83b070e0700e1c00000,0x25114710900480580780280180980b80dc0ec12c00da0d2a9026f1b82d120eb2b260719a4898930146c12c20228c928d02385cd448f09b14b4802228cf149944000f06),
(0x1181e843f18cf878021f6339cc1981800e0e6180000,0x940d64c1480e8244004806808802801810c11c12c00e40c430b1609a8cf384645958a1026f424f03366e8824021d4628d224042243c03518872a505891b304152001006),
(0x187022c71438f381d6380e38fc1c070000000073b80,0x41e48824800c8168128068d400900b00f011015005003023821825801c81846a72e2090a6c4a06413c313b8042ae6a7c9b0019281b84f0ccf1014ca7ae009b644001405),
(0x1842224c1e0872a104340ca0b83c004c065030341b0,0x881c80c81a80a810816804803021823825fc1801c41c22642d329948311e600adc56c9f19086182d0c996124b0aa8cc664096e93d9368411144ec2ba5343c2261d0d8826193a2562d1318a01949859ad1110c30000f09),
(0x182223181022750c12050853051054c18026b0360a0,0x20320c0036431ec18f22600f40640a40b40540440240d40740e408410c11c12fe0c00e00d035be608194d23e209a54e190226353009a65182488026e19ccf2321144c9270d6a342489b6273286b001806),
(0x1a30252612d8150c12050853051054c18026b0360a0,0x40640811c00680280880481081880e81c81e823821825801c01944c938303a413208d14ae0e98243828d14cc247c95104cf27b44b0a4105308130dcf484c219480832438a5b054df2205e33a5440c44801d6f2a9a288500115eb0b9503a4076bcaa58622400cc9382080d2d2aa209be47208614c013649c128cca882679204b0b5f004d31610620be009a62e19022001111),
(0x2b200a7d18150c12050853051054c18026b0360a0,0x8a803593492c00901502d00500d8ac02502101d03103903d04304704bf83003883648112bda149dd11ba084cd8479a26532089ada41964099e0e6ac227c8133a54e13031822446ccca1ae503c4aa985a25bdc189d330484c001608),
(0x44ed1812d8150c12050853051054c18026b0360a0,0x126001b27127803201202a02204a04203a06207207a08608e097f0600720680488733d6e6b213195f1649240b20079663724c10098b0b9a92bced9026889cca1ac0638ca80adae6488d82c73419514481362de63b5cf80269909841b9f004d320906e61a009a6451b08e00140b),
(0x2446d1812d8150c12050853051054c18026b0360a0,0x6802c8648c49a00480881481681281080e81881c81e821823825fc1801c81c90298d6f3a8c42222f982461ad479026b7b44a7200262c2e6a4af3a2409a9cd7ac877c81321c6e5090d9026889cca1ae0994c8130a2f192009a64f188ce001509),
(0x1132a186902e10a182b20a26030013d6618c044003,0x94493892402503500d04104501501902103103d02900700b04b083f83003903931132b4460a9ec33e6d289520064864c4a099a5788332b572218e8548136b9904a1ea902702a4ce4450f34da512820935889bcc104942001508),
(0x1a402d1812d8150c12050853051054c18026b0360a0,0x90872c63490c91091c00500900d01101501902502902d03502101d03103903d04304704bf830039034c0137c5c32044410c105262193c612315004931788a44ae0089a4e1c5842c92d804d1926705184408e513c1619a84d2a6009be2c20c41001b08)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g19_0 : ∀ p ∈ mp d19_0 ++ (mp d19_1 ++ (mp d19_2 ++ (mp d19_3 ++ (mp d19_4 ++ (mp d19_5 ++ (mp d19_6 ++ (mp d19_7))))))), StV 5 [(11, 17635291972269)] 19 ([] : List ℕ) p :=
  stV_append (batP (w := 134) (by decide) d19_0 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_1 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_2 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_3 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_4 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_5 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_6 (by decide +kernel))
    (batP (w := 134) (by decide) d19_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g19_1 : ∀ p ∈ mp d19_8 ++ (mp d19_9 ++ (mp d19_10 ++ (mp d19_11 ++ (mp d19_12 ++ (mp d19_13 ++ (mp d19_14 ++ (mp d19_15))))))), StV 5 [(11, 17635291972269)] 19 ([] : List ℕ) p :=
  stV_append (batP (w := 134) (by decide) d19_8 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_9 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_10 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_11 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_12 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_13 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_14 (by decide +kernel))
    (batP (w := 134) (by decide) d19_15 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g19_2 : ∀ p ∈ mp d19_16 ++ (mp d19_17 ++ (mp d19_18 ++ (mp d19_19 ++ (mp d19_20)))), StV 5 [(11, 17635291972269)] 19 ([] : List ℕ) p :=
  stV_append (batP (w := 134) (by decide) d19_16 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_17 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_18 (by decide +kernel))
    (stV_append (batP (w := 134) (by decide) d19_19 (by decide +kernel))
    (batP (w := 134) (by decide) d19_20 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e19 : (mp d19_0 ++ (mp d19_1 ++ (mp d19_2 ++ (mp d19_3 ++ (mp d19_4 ++ (mp d19_5 ++ (mp d19_6 ++ (mp d19_7)))))))) ++ ((mp d19_8 ++ (mp d19_9 ++ (mp d19_10 ++ (mp d19_11 ++ (mp d19_12 ++ (mp d19_13 ++ (mp d19_14 ++ (mp d19_15)))))))) ++ ((mp d19_16 ++ (mp d19_17 ++ (mp d19_18 ++ (mp d19_19 ++ (mp d19_20))))))) = T19 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f19 : ∀ p ∈ T19, StQ 19 17635291972269 ([] : List ℕ) p := fun p hp => (stQ (by decide)).mpr ((e19 ▸ (stV_append g19_0 (stV_append g19_1 g19_2))) p hp)

set_option maxRecDepth 100000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f18
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f19
  exact absurd ht List.not_mem_nil

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1.H4 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1_H4.leaf
