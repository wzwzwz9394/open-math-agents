import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H4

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
private def T18 : List ℕ := [0x5f81207fc00003f7e001f83f0fc7e7efc00000, 0x1ff01ff03fc0ff07f87f8ff3fdfe000000000, 0xf0017f811f0003f01f81f83f0fc7e7efc00000, 0x87817f81f00003f01f81f83f0fc7e7efc00000, 0x8f817f81e00003f01f81f83f0fc7e7efc00000, 0x807f607fc000fc07e001f83f0fc7e7efc00000, 0x80ff40ff8001f8003f83f87f1fcfefe0000000, 0xf001307f00fc03f3e03e003f0fc7e7efc00000, 0xf801383f007c01f1f01f03e007c3e3e7df0000, 0xf00180ff1e0007f03f83f87f1fcfefe0000000, 0xf801c07f0f003c001f81f83f0fc7e7efc00000, 0xfc011c3f007c01f00f8f01e07803e3e7df0000, 0x9f81207fc00003f7e001f83f0fc7e7efc00000, 0x8f0180ffe00007f03f83f87f1fcfefe0000000, 0x9f0180ffc00007f03f83f87f1fcfefe0000000, 0x7f0140ff81fc00003f83f87f1fcfefe0000000, 0xfe0101ff03fc0ff07f87f8ff3fdfe000000000, 0xff0180ff000007f03f83f87f1fcfefe0000000, 0x41c18e016381f0000f80f81f07c3e3e7df0000, 0x66019e01838001f67000f81f07c3e3e7df0000, 0x9f81807fc00003f7e001f83f0fc7e7efc00000, 0x3e01a1c19c0081f00f87001f07c3e3e7df0000, 0x1f80007810f0203f01f81f83f0fc7e7efc00000, 0x1e000007f00fefc07e001f83f0fc7e7efc00000, 0x1f0000f811f0203f01f81f83f0fc7e7efc00000, 0x1c0003f0001fe07f83f83f87f1fcfefe0000000, 0x407f3f81e0007c001f81f83f0fc7e7efc00000, 0x807f3f81e0007c001f81f83f0fc7e7efc00000, 0x8f81407fe0007c001f81f83f0fc7e7efc00000, 0x8f81807fe0007c001f81f83f0fc7e7efc00000, 0x6073181d80080f0078981f03c0181e3cf7800, 0x67c1183ff00001f00f9f03e007c3e3e7df0000, 0x87c1183ff00001f00f9f03e007c3e3e7df0000, 0x407f3f81f0003c001f81f83f0fc7e7efc00000, 0x807f3f81f0003c001f81f83f0fc7e7efc00000, 0x8781407ff0003c001f81f83f0fc7e7efc00000, 0x87c1803ff00001f00f9f03e007c3e3e7df0000, 0xe007e0613c003c06060780f003c1e1e3cf7800, 0x30c1903fd8001e000fbc001f07c3e3e7df0000, 0x801f81e13c0133366601983333198060cc6000, 0xa819e0610f00b0c580261b3000c0678f0319b0, 0xae01f80103c01330199660cc0cd98060cc61b0, 0x4e01780183c00030e191e03c30c781830319b0, 0x603f1fc1f8001e00f000f81f07c3e3e7df0000, 0x83c1603ff8001e00f000f81f07c3e3e7df0000, 0x4f013b01b60107000793807003c1e1e3cf7800, 0x1c314cc159e11984038f01806000e0e1c73b80, 0x1f01730176604781038038071e0c0c01c73b80, 0x17814d817b0183808380390701c7070e073b80, 0x3e0159813f0033807c01c03801c0e0e1c73b80, 0x2e17801cf00013016069b2c04c065830361b0, 0x71e10e1ffc0000f0078078f03c1e01e3cf7800, 0x701e701fe03e7003803800f03c1e01e3cf7800, 0x5f013f01be0107000783807003c1e1e3cf7800, 0x1e01861f33c153356600180c0c180060cc6000, 0x7e007e01fc0200f0078078f03c1e01e3cf7800, 0x121c0d800407c3e078000fc1f87c3e3e7df0000, 0x13000007e60ff83fbe03e003f0fc7e7efc00000, 0x807f307fe00003f3e03e003f0fc7e7efc00000, 0x1f000007e00fe03fbe03e003f0fc7e7efc00000, 0x59815701b6010302c601e2030f08606f0319b0, 0x516154c1a78100c2f020621363026064c361b0, 0x52615419a0f10c021e2603033c198060c319b0, 0x4a815181803d030261a19a0c3cd661830c6000, 0x140e0bc00803d980007c07df07c01e1e3cf7800, 0x51314c31b0610601cc1b01e001c0e0e1c73b80, 0x13800003e707fc1f9f01f03e007c3e3e7df0000, 0x803f383ff00001f1f01f03e007c3e3e7df0000, 0x42875807ac0d03026187830c3c1601830c61b0, 0x1f800003e007e01f9f01f03e007c3e3e7df0000, 0x20590f01946126048824386001c0ef01c33980, 0x55814b818f01038660083a070e0700e1c73b80, 0x3e00e600238041f00f80f8e007e3f3e7df0000, 0x70c0bc00078078000fc0fc1f07c3e3e7df0000, 0x121c09e00838101f78000fc1f87c3e3e7df0000, 0x61e0f8000f0000f807c1f83f0fc7e1e3c00000, 0x7800607fc0fe3c01e001f83f0fc7e7efc00000, 0x807f607ff0003c01e001f83f0fc7e7efc00000, 0x1f800007f00fe3c01e001f83f0fc7e7efc00000, 0x28b02e13301b00069809b130b0105820361a0, 0x30b02e13301b00069809b130b0105030361a0, 0x50b02e13301b00069809b130a0185030361a0, 0x7c00cf00203c00f0c783800f83ee0e03cf7800, 0x861f0e1f30c1b002078078c03c1e01e3cf7800, 0xc01f0e1f30c1b002078078c03c1e01e3cf7800, 0x2e1c0273301b00069809b130b0185830361b0, 0x7980de00031c007183803c078e07070e073b80, 0xc01f481f30c1b002078078c03c1e01e3cf7800, 0x58079861430d0f01861e03c00cc661830c61b0, 0x3e01e60110cc8cc0660198cc3c1e0060cc61b0, 0x5f00f300083c00f23803800f1c01f1f3cf7800, 0x6a015601803c0f0119a198cc33198060cc6000, 0xaa015601803c0f0119a198cc33198060cc6000, 0x1581c08706318303062061c340c6060f0319b0, 0x140e03f00863de00007c07c0f03ce0e03cf7800, 0xc0f0fc00001e00780f80f9e07803e3e1c70000, 0x7c001c3f387e01f00f8f01e07803e3e7df0000, 0x803f1c3ff80001f00f8f01e07803e3e7df0000, 0x1fc00003f007e01f00f8f01e07803e3e7df0000, 0x50b02e1604d3c001626032c048065030361a0, 0xb900c72f01cc0089809a2c04c585801001b0, 0x2f01872c0dc030a60262b01316018c0f4000, 0xf00ec3c00062018bc03c00781e00e0e1c73b80, 0x82b0781c10c73049834604200c186630c41a0, 0x28290781c13073049034184803006780c319b0, 0x1c3800c70601f807be03e000701c7070e073b80, 0x443f243f38014604c000f81f7803e3e7df0000, 0xc03f243f38014604c000f81f7803e3e7df0000, 0x7c00a0c09e0001f00f8f001f87e3e3e7df0000, 0xc03fa03f38014604c000f81f7803e3e7df0000, 0x50c0a0c09e0001f40fbc001f87e3e3e7df0000, 0x443f243f29814604c000fa1f6003e3e7df0000, 0xc03f243f29814604c000fa1f6003e3e7df0000, 0x50c0acc0860001f40fbc001f87e3e3e7df0000, 0xa03f443f29814604c000fa1f6003e3e7df0000, 0x7c00607fc0fe1c00e001f83f0fc7e7efc00000, 0xa06046600c3d00f660187f0fb01801e3cf7800, 0x861f0e1f50c0b30187a078c0301801e3cf7800, 0xb86046600c3d00f060187f0fb01801e3cf7800, 0x233183c13860e787300039806000e0e1c73b80, 0x2cc198c10e60f984cc00380701cc0c01c73b80, 0x173000ce0983c070307f07d806001e1e3cf7800, 0x7e100ff0fc03f003f83f87f03c1e1e0000000, 0x180fc00f1f018383e01e003801c0e70e073b80, 0xf00ecf8000e2038b1c31c00701c7e7efc00000, 0x1300ec38018e2638b1c31c00701c7e7efc00000, 0xc01f07e10fc03f003f83f87f03c1e1e0000000, 0xc3c0fc0000620188c38c39f87e000001c73b80, 0x71c0703fe07e70038038001f07c3e3e7df0000, 0x31312c3170613980039b01e001c0e0e7df0000, 0x32612c6170c0c3c0661019033319866cc001b0, 0x11991c19363158c5218180436c08606c0f7800, 0x1800000fefe0007f83fc3f87f1fcfefe0000000, 0x80ff20ffc00007f7c003f87f1fcfefe0000000, 0x1e00000fe3e0007f83fc3f87f1fcfefe0000000, 0x13000cf0001fe07f83f83f87f1fcfefe0000000, 0x80ff40ffe00078003f83f87f1fcfefe0000000, 0x1f0000f0001fe07f83f83f87f1fcfefe0000000, 0x10700f80001fe07f83f83f87f1fcfefe0000000, 0x80ff40ff8e01c0003f83f87f1fcfefe0000000, 0x3ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0x103c03c007f83fe080f80f81f07c3e3e7df0000, 0x19c116c139806674fc0039182600e0e0003b80, 0x11e11c6136c05bc539806043630860630001b0, 0x214320a944312036000e1a3c7006038a0219b0, 0x814320a944312036000e1a3c7006038a0219b0, 0x814340a944312036000e1a3c7006038a0219b0, 0x274126a14cc13c06000e623303006268cc61b0, 0x258925614b812636000b1a9c401380660c19b0, 0x250b25614a4d2536000a9aac4015880b0361a0, 0x200f0cc145c13c060006990c04c06583036180, 0x200f0cc145c13c060006e10307018460cc1980, 0x208b0cc145c13c060006990c04c065820361a0, 0x82e19861c0004c3586061b0c30d061830f7800, 0x2215208b45c13c0600069b2c04c025820360a0, 0x19e0020668331c30186061cc3b0d8660c0c61b0, 0x2b801d80e3004381038838070e0700f1e73b80, 0x1f01cc0e1805181438438874610e001e7bb80, 0xd141d0a1440d40c4603019304f18038b0319b0, 0x4b30a430b6010070f013c26001c0f0f1c73b80, 0xaa21a98128317804062380031c0d8780c319b0, 0x4bc0a130b1810071b01cc21801c0e0e1e7bb80, 0x405304a958315044603018304818678a021930, 0xac021b0b0603c078001380709c0e4e1d83fc0, 0xe00f601f05604305800783c003c0e1e1cf3800, 0x4063405915814c058006c21809c0e4e1c03180, 0x1cc02c309e000780f00cc00781e0e0e1c73b80, 0xa221a181280d6034062c00701c0c66630c61b0, 0x10780c060403dc0c078181f038f0781e3c31800, 0x2b81178183c180c101a0183c0f0781e3c31800, 0x280701a94ac11e04063c007010c260620c41b0, 0x290301a94ac11e04063c007210c260420c41b0, 0xa40f244f02e12584c022c2276004e0e9c03b80, 0x4f8098608f010304079e000f03e1f1e3cf7800, 0x1278090709b01038403b6010701c700f1e73b80, 0x13c038c0a061360043803b1821c0e301e7bb80, 0xe00fd00f098070050c26002701db04e1d83b80, 0x13c038c0a1e1300043803b1821c0e301e7bb80, 0xd007e0070ac06605062c001300ce68630c61b0, 0x601f121f016053051826000f43d801e1cf3800, 0xe00f121f016053051826000f43d801e1cf3800, 0x224f124f01e051850c26002749d804e1c03b80, 0x604f124f01e051850c26002749d804e1c03b80, 0xe00f124f01e051850c26002749d804e1c03b80, 0x501f221f016053051826000f43d801e1cf3800, 0xd00f221f016053051826000f43d801e1cf3800, 0x504f224f01e051850c26002749d804e1c03b80, 0x604f224f01e051850c26002749d804e1c03b80, 0xd00f224f01e051850c26002749d804e1c03b80, 0xe00f224f01e051850c26002749d804e1c03b80, 0x33028f0a1e1300043a43b0021c0ec01e7bb80, 0xa20f604f01e051850c26002749d804e1c03b80, 0xe00f604f01e051850c26002749d804e1c03b80, 0x2f02980a301318013a13b1809c0e4e1c03fc0, 0xa20f920f016053051826000f43d801e1cf3800, 0x2f02980a361300013a13b1809c0e4e1c03fc0, 0xe00f920f016053051826000f43d801e1cf3800, 0xd00fa20f016053051826000f43d801e1cf3800, 0x3f028f0a1e1300043a43b0021c0e001e7bb80, 0x221f121f096053051826000f41d801e1cf3800, 0x501f121f096053051826000f41d801e1cf3800, 0x601f121f096053051826000f41d801e1cf3800, 0x37002830a0611e0003a039e01e00f0f1c73b80, 0xa20f920f1a0051850c23000741cc0f01c73b80, 0xe00f920f1a0051850c23000741cc0f01c73b80, 0xd00f121f096053051826000f41d801e1cf3800, 0xe00f121f096053051826000f41d801e1cf3800, 0x37002830a661060003a039e01e00f0f1c73b80, 0xd00fa20f1a0051850c23000741cc0f01c73b80, 0x12c02980a361300013a03b1809c0e4e1d83fc0, 0xd00f221f096053051826000f41d801e1cf3800, 0xae002e60a0c13c0007a078c003e1f1e3cf7800, 0x802f8187f00014c0279580b313d6618c0c4000, 0x1e1800a0604cca0c11e099a3c30d9861c2001b0, 0xe015e00b12c06606c003600c63026064c360a0, 0x80b986197000acc1660982c30c1866080319b0, 0x29862e06f00c14c0061580301316018c0c5833, 0xe015e00b14c05c07800298032b01826b0360a0, 0xfe10e1f1c3c70f3f83f8000000001e3cf7800, 0x300fc00f26616600cc33001f07ccece6180000, 0xcc0ef07007021c08e38e39f87e000000073b80, 0x606606670ccef0078000780f301801e3cc6000, 0x186619e0f300033819d8030003c1e1e3cc6000, 0x2a1926190f300fc0781e1ac30c0600000319b0, 0x60670667c0ccf0078000780f301801e3cc6000, 0x2f2a810f0c0cf047999a330301860c0c4000, 0x1e6006660bccc3c47e0018c3031980102001b0, 0x34812a810fc00f305989e23c00c061830001b0, 0x55012a810fc007305989e23c00c061830001b0, 0x802b2a810f800f305999e23c00c061830001a0, 0x1986019e0f30cf05f800630c00e070000f7800, 0x34072a070f0c0cf0660f82f0030180000f7800, 0x66728670ccc30f1861f83c0000001e3cc6000, 0x666061e3c303f07e0019c33800001e3cc6000, 0x798019862f0c03318180630c0c26160c0c61b0, 0x1e0729873c0c30f18606600c3018060c0f7800, 0x4c612a613f001c31618198030301860c0c61b0, 0x6606061e3c300cc606061cc3b018060c0f7800, 0x380729873c0c30f18606600c3018060c0f7800, 0xe023e01919805c0780023807260700e6073180, 0x839e03919805c0780029803230582631301b0, 0x1e6000066300c0cc6060784f0bc1e0060cc61b0, 0x7e0129e1fc0003300186600c3c1e0060cc61b0, 0x2067186730cccf066018030003c1e1e3cc6000, 0x2a8107e10fc00f305999e23c00c061830001b0, 0x2a0707870f0c0cf0661f82f0030180000f7800, 0x2a611f813f003c31618198030301860c0c61b0, 0x61e6066b0cc0cc666180700bc1e0060cc6000, 0x56012e010c3c4334198660cc3c1e0060cc6000, 0xaa012e01083cc334198660cc3c1e0060cc6000, 0xd2012e01083c4334198660cc3c1e0060cc6000, 0x60666067c0cef0078000780f3c1e01e3cc6000, 0x2e01061f0c3cc334198660cc3c1e0060cc6000, 0x1866019ec30cc0ce065e03c003c1e60c0c6000, 0x3819186730cc0cf0619e03c003c1e60c0c6000, 0x61996067c0ccf0078000780f3c1e0060cc6000, 0x6e013e010c3c8330198660cc3c1e0060cc6000, 0xa819381920cc0cf0619e03c003c1e60c0c6000, 0xaa01601f803c0f0078199a3333198060cc6000, 0xa819606780cc3c01e00678c303c1e60c0c6000, 0x60666199c332f0078000780f3c1e0060cc6000, 0xae01061f003cc334198660cc3c1e0060cc6000, 0xb819186700cc0cf0619e03c003c1e60c0c6000, 0x1061e01e00fc0c335998663cc00201060cc6000, 0xb401aa01803c0f0078099a3333198060cc6000, 0xfc0c43037811e060390c01801c0f0f1c73b80, 0x1186607803f000cf66180640c83c1e60c0c6000, 0x6066019ec30cc0ce065e03c003c1e60c0c6000, 0x181e6066b0cc0cc666180700bc1e0060cc6000, 0xd601ae01003c4334198660cc3c1e0060cc6000, 0x15500ab64319030782182cc4cd800208440a0, 0x35100ab64319030782182cc4cc800608441a0, 0x134100ab64319030782082cc4cc800608c41a0, 0x114302a964319030782082cc4cd00040cc41b0, 0x485100ab64319030782182c44cd800608441a0, 0x485102a964319030782182c44cd00060c441b0, 0x1180e67803ce0c38e1c4600c001c0e70e073b80, 0xd190a9913310cc78001e03010d0660c0319b0, 0x1b810b991c3130c66001e0303c060060c319b0, 0x5e010a9913310cc78001e03030d0660c0319b0, 0x59810b991c3130c66001e0303c060060c319b0, 0x38189818c30033c19807833030381060c319b0, 0x840b48a164c190306626022c708186080319a0, 0x38069806c300b3019800630c303811e3cf7800, 0x59811b811c3130c66001e0303c060060c319b0, 0x59811b811c0d303660118030030181e3cf7800, 0x20669866cc00cf066018070083c1e1e3cc6000, 0x895088b15410c36061e02800cc466080c60a0, 0x2067de01433103378000780f3c1e0060cc6000, 0x6199de01433003378000780f3c1e0060cc6000, 0xe198e0663c00f00f8040780f3c1e0060cc6000, 0x987088f0550c0c2618198300fc5678a000000, 0x4187088f0550c0c2618198300fc5678a000000, 0xaa060604c0c0c30660798a33f1580000001f8, 0x418709870550c0c2618198300fc5678a000000, 0x890741870550c0c2618198300fc5678a000000, 0x319e10115403300078798a330c060030c6000, 0x2ae019e000fc1f3141981a030f018183008400, 0x86601e183030f30f98401803301801e3cf7800, 0x2a6119e170c00f3061981a03331980000c61b0, 0x29871f8173003cc18600780c00c0660c0f7800, 0x26611e614cc0f0c606001803301801e3cf7800, 0x8b8101f940f03f01e0199a3303018060c001b0, 0x8e6107994330fc078001e00c00c0660c0319b0, 0x86601e18f030330998401803301801e3cf7800, 0x83300f0e801c6603c3fc3c18060c0c01c73b80, 0x1815500b24c078068612006004c06d84c360a0, 0x1815180b24c078068612006004c06d84c360a0, 0x5015500b24c078068612006004c06d84c360a0, 0x8815500b24c078068612006004c06d84c360a0, 0x18231819268078068c12006001c0eb01c73180, 0x50231819268078068c12006001c0eb01c73180, 0xc0231819268078068c12006001c0eb01c73180, 0x2a183860b0c11031600818c34cd801932c61b0, 0x50235019268078068c12006001c0eb01c73180, 0x88235019268078068c12006001c0eb01c73180, 0x4309005717806605b020381826030061c43a00, 0x51210247163070c58620186038080064d061b0, 0x57420f17806605b0203818260300e1c43a00, 0x79422717806605b020980c23018264c301b0, 0x58210b818c3106064198620c20c06603cf7800, 0x52214381163060c58623000320c06603cf7800, 0x133c0800ef80018700c40c5e078030301c73b80, 0xa81826608cc1403460219ac000d861932c61b0, 0x2f811f813f017c040381c0380e00e0e1c73b80, 0x91e189e1cc004f0478281a0c30c781830319b0, 0x88998619e0001cc0f83019b03c006060cc61b0, 0x180066618f030003801d98330301801e3cf7800, 0x4a0707878c0c0cc6079e02c00301860c0f7800, 0x5807066780cc30c607998330301801e3cc6000, 0x100666618303c033819d98330301801e3cc6000, 0x4a0746078c0c0cc6079e02c00301860c0f7800, 0x5807406780cc30c607998330301801e3cc6000, 0x4067181f80cc30c607998330301801e3cc6000, 0x8619406780cc30c607998330301801e3cc6000, 0x118060798c03ccc05e000630c00e0760c0f7800, 0x54074a078c0c0cc6078e02c00301860c0f7800, 0x58074a078c0c0cc6079e02c00301860c0f7800, 0x100666618303cc03e01d98330301801e3cc6000, 0x865012b0bc09b03d830604100c860430c41a0, 0x2119082b0bc09b039830604200c860630c41a0, 0x118908270b0c9833c1b040600c0e06020c61b0, 0x210708390b3098c3863018600c0e0600c319b0, 0x218908270b0c983381b060600c0e06020c61b0, 0x118909270b0c9833c1b040600c0e04020c61b0, 0x212909270b0c983381b060600c0e04030c41b0, 0x55902b91c308cc1e61818c3040402080319b0, 0x16184c1878318b00818019030cd601efc08400, 0x480b11a10b309883c631004200c860680f7800, 0x314121a10b3098c38630804300c860680f7800, 0x80f31a10b0c983381b10048030981880f7800, 0x216131a10b3098c38631004300c860680f7800, 0x16184c1870f18b00818019030cd601efc08400, 0xab140718f18cc0998981c3700186080001a0, 0x2a9140718f18cc0998981c3700106080001b0, 0x82b15811e31e3002780784200ce66600c4000, 0x67819e0c33033099858630c30180060c319b0, 0x386126610cf0cf006618630c30180060c319b0, 0x67819e003f0333999d8630c30180060c001b0, 0x186706670cf0cf007e18630c30180060c001b0, 0x1f81007f071c1c70e381f83f0fc7070e000000, 0xb801f00100f04331e01818cc0f07866cc001b0, 0x30f030ce7e01e070004004781e0cece0003b80, 0x162115811e0d98c301a0180c030c0603cf7800, 0x2a2115811e0d98c101a0180c030c0603cf7800, 0x402b15811e319a03062060300c08606f0311a0, 0x40a915811e319a03062060300c08606a0319b0, 0x3078879810cc3332619e1b0c0020160c0001b0, 0x1866181e3c30cf07e00004008cc661e3cc6000, 0x2cf08f30019c6670c3bc3800802c0c00003b80, 0x1681d60113310f00878079330cd00060cc6000, 0x2678879810cc3332619e1b0c0020160c0001b0, 0xdc01d60100f10cc0998199c330c1860c0001b0, 0x33c0bcc0061d98700c40c59866000001c73b80, 0x50b02e16300fc038000982c048065030361a0, 0xd601fc0100f00cc0998199c330c1860c0001b0, 0xccc0f0c00662198b0c30c1806000e0e1c73b80, 0x1e000181e3c30cf07e00004008cc661e3cc6000, 0xf800286600cc00f1860783c00ce671e3cc6000, 0x78018067f00000f1860783c00cc661e3cc6000, 0x1f800001e0c300f01e0019c338cc661e3cc6000, 0x3e010a677c0053301980780c3c1801e3cc6000, 0xff00ff01fc07f1f81f83f003c1e1e0000000, 0x381f00ff01fc07f1f81f83f003c1e1e0000000, 0xf80028660ccc30f1861f83c0002011e3cc6000, 0x80673e017c0053301980780c3c1801e3cc6000, 0x1f800018e0ce003f81fc1f83f31d8e70e000000, 0xa066061e0c303f01e0199f33800001e3cc6000, 0x2867066750cc30f1861f83c0000001e3cc6000, 0x57002f070c7031a7a5984c2c06018c044000, 0xa066061e3c303f07e0019c33800001e3cc6000, 0x57022f070c7031a7a5984c2c04018c044000, 0x1229022f070c7031a7a5184c2c04018c0c4000, 0xe01305a722508704e03000d34b026503034130, 0x30070a91255098c0a63000076c0068680f5800, 0x1047240f255098c4a430004f6c0068680c5800, 0x4c0304d1215494c4a1b0007261060e600441a0, 0x412510d1215494c4a1b0007363060c200441a0, 0x4c0310d1215494c4a1b0007263060e600441a0, 0x106302a9460d4434181a133023010e020c41b0, 0x1065042b460d4434181a0b3022018e030c41a0, 0x2449102746c14704019b0303220188630861b0, 0x409304c925408b043630007362046860006130, 0x4095408b25408b0436300073630468600060a0, 0x4491408b25408b0436300073610468600061a0, 0x8055408b25408b0436300073630468600060a0, 0x8451408b25408b0436300073610468600061a0, 0x7019868fe0602600e0380047260700e6073980, 0x8047022b60718230e03800532b05026b1001a0, 0x8047422960718230e03800532b05026b1001b0, 0xb08343f102b180710c2c00787800e061833980, 0x9818a418810ca0c4218982434c09e7ec008400, 0x97104f4d814e04039602070610e304183a00, 0x519104f4d814e04039602070410e206183980, 0x2059104f4d814e04019602070610e306103980, 0x2099104f4d814e04019602070610e304183980, 0x418338091541c020781842083c1401830319b0, 0x2a61c60750c10f01018798c3331980000c61b0, 0x2987c01f53013c00061e630c00c0660c0f7800, 0xa7809780003cccc606001b030321960c0f7800, 0xb9809f80003c3cc186007c0f80c0660c0f7800, 0xc219c01f53012c00079e630c00c0660c0f7800, 0xa86081e02c0c0f31e18663cc0c2610000c61b0, 0xc4072a6154c10f01018798c3331980000c61b0, 0x1e1906674cc1f00007819833301801e3cc6000, 0x68703875701cc0007981a032301860c0f7800, 0xe660fe00003c00f807c19833301801e3cc6000, 0xae00e600003cc034019660cc0c1e0070ef7800, 0xa980e180003cc0340198630c30f8760c0f7800, 0x100668780003c0cf1e1999f338301860c0c6000, 0x667a78180cd3c0007867bc30301860c0c6000, 0x118668780303c0cf1e19e07c08301860c0c6000, 0x286907e10298055181a982c003018122895000, 0x7011060705a0055181a982c0030081e0875000, 0xa1706a305a0055181a982c0030081e0875000, 0x460506a305a0055181a982c0030081e0875000, 0x464506a305a0055181a982c0030081e0855000, 0x4a1506a305a0055181a982c0030081e0875000, 0x4a5106a305a0055181a982c0030081e0875000, 0x501506a305a0055181a982c0030081e0875000, 0x685106a305a0055181a982c0030081e0875000, 0x701106a305a0055181a982c0030081e0875000, 0x15810a610298055181a982c003018122895000, 0x47050a1705a0055181a982c0030081a0875000, 0x94070a1705a0055181a982c0030081e0875000, 0xd4050a1705a0055181a982c0030081e0875000, 0xd5010a1705a0055181a982c0030081e0875000, 0x474521e90298055181a982c003018122895000, 0x4a4521e90298055181a982c003018122895000, 0x158128690298055181a982c003018122895000, 0x4a4528690298055181a982c003018122895000, 0xd4054a1505a0055181a982c0030081e0875000, 0xd5014a1505a0055181a982c0030081e0875000, 0xd5014a5105a0055181a982c0030081e0875000, 0xf1014a5105a0055181a982c0030081e0875000, 0x6a34a5505a0055181a982c0030081e0855000, 0x94074a5505a0055181a982c0030081e0855000, 0x607685105a0055181a982c0030081e0875000, 0xd4054a5505a0055181a982c0030081e0855000, 0xf101685105a0055181a982c0030081e0875000, 0xc41920b915414c058001e02c0cc46668c001b0, 0xa119423915414c058001e02c0cc46668c001b0, 0xa19943e114c140c4181e02c00f018060c319b0, 0xa58143e114c140c4181e02c00f018060c319b0, 0x28232819e1004a01c030c1401800eb01c73180, 0x44232819e1004a01c030c1401800eb01c73180, 0x28238c19e1004a01c030c1401800eb01c73180, 0x3061007f0a6025418630183c080664eac00000, 0x8c238c19e1004a01c030c1401800eb01c73180, 0xe047007f0a6025418630183c080664eac00000, 0xe807007f0a6025418630183c080664eac00000, 0xf041007f0a6025418630183c080664eac00000, 0x3061043f0a6025418630183c080664eac00000, 0x3061047f0a6025418630183c000664eac00000, 0xe807043f0a6025418630183c080664eac00000, 0xf041043f0a6025418630183c080664eac00000, 0x181e1e180f303cc9e64600c000c0660c0f7800, 0xe047047f0a6025418630183c000664eac00000, 0xe807047f0a6025418630183c000664eac00000, 0xf041047f0a6025418630183c000664eac00000, 0x181f0799303cf0c1e60600c000c0660c0f7800, 0x1e190799303cf0c1e60600c000c0660c0f7800, 0x30610c070a6025418630183c080664eac00000, 0xc4710790a6025418630181c000664eac00000, 0x181e1e180f30f0cf864600c000c0660c0f7800, 0xf04110790a6025418630183c080664eac00000, 0xe0320670a6025418630183c080644eac00000, 0x421320670a6025418630183c080644eac00000, 0x505120670a6025418630183c080664eac00000, 0x2381061f01980553018e190c3c060182095000, 0x3079061f01980553018e190c3c060182011000, 0x4885042b08a82151e032188c0001e60c055000, 0x5111042b08a82151e032188c0001e60c055000, 0x115010a83c0190c11800183c30d8628a0319b3, 0xe301061f01980553018e190c3c060182095000, 0x2807059f08a82151e032188c0001e60c055000, 0x3019059f08a82151e032188c0001e60c055000, 0x11190c8708a82151e032188c0001e60c055000, 0x15190c8708a82151e022188c0001e60c055000, 0x30190c8708a82151e032188c0001e60c055000, 0x1c81228901980553018c190c2c060182095000, 0x4c05228901980553018e190c3c060182095000, 0x1c81238101980553018c190c2c060182095000, 0x4c05238101980553018e190c3c060182095000, 0x781201f08a82151e032188c0001e60c055000, 0x2807111908a82151e032188c0001e60c055000, 0x4885280708a82151e032188c0001e60c055000, 0x5111280708a82151e032188c0001e60c055000, 0x181e19e03cc0c0fe07c0000030d861830f7800, 0x1987181f303ccf079800000030d861830f7800, 0x2289e30101980553018e190c3c060182095000, 0x2381e30101980553018e190c3c060182095000, 0x181e19e03cc0cc3e61c0000030d861830f7800, 0x1e191987303ccf079800000030d861830f7800, 0xc10322291541830260181a0c3c140040cc41b0, 0x419807980c3c3301f8187f0f80000060cf7800, 0x1199061f23303cc1879983f000000060cf7800, 0x3b8079802c3030c00781823000c061f3ef7800, 0x8607061f23303cc1879983f000000060cf7800, 0x82e101e7203c03f07999833c30d06183000000, 0x8387019f20f00fc0679e03f003c18000031800, 0x419807980c3cf301f80664cc80000060cf7800, 0x8607119923303cc1879983f000000060cf7800, 0x41fc01f2940f0010780783320198668cc6000, 0xb500ab014ce0311e01e130301986680000a0, 0xc1500ab014ce0311e01e130301986680000a0, 0x599807980c3c3301f8181f0380000060cf7800, 0x82e181e1203c03f07999833c30d06183000000, 0x467801f8033ccc0678007b0c30f87000031800, 0x419e007e0cccc3061e181ac30319861c200000, 0x856182e1203c03f07999833c10d06183000000, 0x1a1858182cc03307818600f033180070e319b0, 0x181980866900d0f02078678c03cfe70000c6000, 0x15600a198840c4f009987990f33d800102c6000, 0x15302a98f0103c0e1b661330cc10208000130, 0x15500ab8f0103c0e1b661330cc182080000a0, 0x65100ab8f0103c0e1b6613304c086080001a0, 0x811302a98d0103c0e1b661330cc10608000130, 0xab0c0788f01c367818790c30060182031000, 0x2a90c0788f01c367818790c30040182031800, 0x42b0b818e3007379806780f108066000c4000, 0x14290b818ec0c4c78185003012018060c319b0, 0x202b0b818e30c4379004600c10c0660c0f5000, 0x20a90b818e30c4379004600c10c066080f5800, 0x1107809868fc0c0f1879e033000201183031800, 0x4c188c18840d03008781f9030cc607ffe00000, 0x2f8057c0500c31818a7ab31316018c044000, 0xc0e300e299d5871302c0060600c0b00183fc0, 0xaf005f061c60714fab389858030c02100000, 0x180b80606300c5335618982c00c1803880c01f8, 0x14f0c0f29e1598133ac3860600c0800003b80, 0x1590c0f2e615e010fa338181800e066100000, 0x5330a3c0207d06730c33000781e0e0e6180000, 0xc00f0c0f2e615e010fa338181800e0e6180000, 0x82b0781390d68c0b98de1200c0000630001a0, 0x781c261390d68c0b98de1300c0000630001b0, 0x7c0ebc70071c1f80e04e05c070000000073b80, 0x55902a7e02840521826030014d5826b0360a0, 0x55902a7302980521806030014d5826b0360a0, 0x145902a7e02840521826030014d5826b0360a0, 0x95902a7302980521806030014d5826b0360a0, 0x145908a7302980521806030014d5826b0360a0, 0x251908a7302980521806030014d5826b0360a0, 0xa50908a7302980521806030014d5826b0360a0, 0x14591227e02840521826030014d5826b0360a0, 0x25191227e02840521826030014d5826b0360a0, 0xa5091827302980521806030014d5826b0360a0, 0x65111227e02840521826030014d5826b0360a0, 0x54513207e02840521826030014d5826b0360a0, 0x1c050202e430d3036000a62b01316018c074183, 0x76017015e02840521826030014d5826b0360a0, 0x74117205e02840521826030014d5826b0360a0, 0x923084b610423121624c3001210ec01823180, 0x8521084b610423121624c3001210ec01823180, 0x84bc90d610423121624c3001210ec01823180, 0x84bc91d610423121624c3001210ec01823080, 0x6015600bb8001507800198cc3c140060cc60a0, 0x8215600bb8001507800198cc3c140060cc60a0, 0xa015600bb8001507800198cc3c140060cc60a0, 0xa015a00bb8001507800198cc3c140060cc60a0, 0x186601186833003307999e0fc30f870000001b0, 0x91998587c0c02c34660198f30f1f80000001b0, 0x95818587c0c02c34660198f30f1f80000001b0, 0x186601186833033307999e0fc303810000001b0, 0x194800b60c2c0303606099a030f0181efc08400, 0x801f6521ca40160610061b0c10d061830f7800, 0x6521601fca40160610061b0c10d061830f7800, 0x4075406b8a40d40618041a0c08c6658f0000a0, 0xae1007f15c00f319e01f80f30d06183000000, 0x6015406b8a40d40618041a0c08c6658f0000a0, 0xd61007f15c00f319e01f80f10d06183000000, 0xa00b406b8a40d40618041a0c08c6658f0001a0, 0xa015406b8a40d40618041a0c08c6658f0000a0, 0x6015600b8a40d40618041a0c08c6658f0000a0, 0x804b600b8a40d40618041a0c08c6658f0001a0, 0x8055600b8a40d40618041a0c08c6658f0000a0, 0xa015600b8a40d40618041a0c08c6658f0000a0, 0x2a60066630f003f067981ac30319861c200000, 0xd610ae115c00f319e01f80f10d06183000000, 0xa015a00b8a40d40618041a0c08c6658f0000a0, 0x2a60066630f003f0678e1a033301861c200000, 0x11460801ec0c0303606081a33030787ffe00000, 0x14600a6000fc33361e081a03030187ffe00000, 0x7fc01f0ac017001f879b3c10d06183000000, 0x40a9005f015c02b0c3b0389858030c02100000, 0x15e00be000fc33361e081a03030181f3e00000, 0x28e014e181d8071302cc06066040806183fc0, 0xacf053f015c02f0c3b0389858030c02100000, 0x4c210683128414522a2079000b10438a021800, 0x801d0683128414522a207b000f10438a021800, 0x22530987128414522a207b000f10438a021800, 0x141902e149044150ca0b83c0048065030341a0, 0x381102e149044150ca0b83c0048065030341a0, 0x51610987128414522a207b000f10418a021800, 0x92a10987128414522a207b000f10438a021800, 0x141903a149044150ca0b83c0048065030341a0, 0x286103a149044150c20b83c0048065030341a0, 0x381103a149044150ca0b83c0048065030341a0, 0xe5065949044150ca0b83c0048065030141a0, 0x8e1070949044150ca0b8380048065030341a0, 0x1419070949044150ca0b83c0048065030341a0, 0x2861070949044150c20b83c0048065030341a0, 0x150b065949044150ca0b83c0048065030341a0, 0xc301070949044150ca0b83c0048065030341a0, 0xd011070949044150ca0b83c0048065030341a0, 0x60c5065949044150ca0b83c0048065030141a0, 0x6832253128414522a207b000f10438a021800, 0x26032253128414522a207b000f10438a021800, 0xc045065949044150ca0b83c0048065030141a0, 0xc301065949044150ca0b83c0048065030341a0, 0x48712253128414522a207b000f10438a021800, 0x49612253128414522a207b000f10418a021800, 0xd105065949044150ca0b83c0048065030341a0, 0x51612253128414522a207b000f10418a021800, 0x71412253128414522a207b000f10438a021800, 0x801d2253128414522a207b000f10438a021800, 0x808d2253128414522a207b000f10438a021800, 0x2e1150b49044150ca0b83c0048065030341a0, 0xe0152253128414522a207b000f10438a021800, 0x8e1150b49044150ca0b8380048065030341a0, 0x4c212603128414522a2079000b10438a021800, 0x801d2603128414522a207b000f10438a021800, 0x4651150b49044150ca0b83c0048065030341a0, 0x46c1150b49044150ca0b83c0048065030341a0, 0x64c1150b49044150ca0b83c0048065030341a0, 0x6834871128414522a207b000f10438a021800, 0xc301150b49044150ca0b83c0048065030341a0, 0x26034871128414522a207b000f10438a021800, 0xd105150b49044150ca0b83c0048065030341a0, 0x9875961128414522a007b000f10418a021800, 0x3a128e149044150c20b8380048065030341a0, 0x3a1465149044150ca0b83c0048065030341a0, 0x46c128e149044150c20b8380048065030341a0, 0x8259465149044150ca0b83c0048065030341a0, 0x8269465149044150ca0b83c0048065030341a0, 0x8e146c149044150ca0b8380048065030341a0, 0x8869465149044150ca0b83c0048065030341a0, 0x141946c149044150ca0b83c0048065030341a0, 0x286146c149044150c20b83c0048065030341a0, 0x381146c149044150ca0b83c0048065030341a0, 0x826946c149044150ca0b83c0048065030341a0, 0x885946c149044150ca0b83c0048065030341a0, 0x886946c149044150ca0b83c0048065030341a0, 0x3a146d149044150ca0b83c0048065010341a0, 0x70946d149044150ca0b83c0048065010341a0, 0x141946d149044150ca0b83c0048065010341a0, 0x3a164c149044150ca0b83c0048065030341a0, 0x70964c149044150ca0b83c0048065030341a0, 0x286146d149044150c20b83c0048065010341a0, 0x381146d149044150ca0b83c0048065010341a0, 0x825946d149044150ca0b83c0048065010341a0, 0x826946d149044150ca0b83c0048065010341a0, 0x885946d149044150ca0b83c0048065010341a0, 0x8a5946d149044150ca0b82c0048065010341a0, 0x8a6946d149044150ca0b82c0048065010341a0, 0x886964c149044150ca0b83c0048065030341a0, 0x3a164d149044150ca0b83c0048065010341a0, 0x70964d149044150ca0b83c0048065010341a0, 0x141964d149044150ca0b83c0048065010341a0, 0x3a166d1490441504a0b83c0048065010341a0, 0x286164d149044150c20b83c0048065010341a0, 0x381164d149044150ca0b83c0048065010341a0, 0x70966d1490441504a0b83c0048065010341a0, 0x825964d149044150ca0b83c0048065010341a0, 0x826964d149044150ca0b83c0048065010341a0, 0x885964d149044150ca0b83c0048065010341a0, 0x8a6964d149044150ca0b82c0048065010341a0, 0x825966d1490441504a0b83c0048065010341a0, 0x826966d1490441504a0b83c0048065010341a0, 0x15900a750c12050853051054c18026b0360a0, 0x25900a750c12050853051054c18026b0360a0, 0xd1100a750c12050853051054c18026b0360a0, 0x318100a750c12050853051054c18026b0360a0, 0x514100a750c12050853051054c18026b0360a0, 0x3181022750c12050853051054c18026b0360a0, 0xd1104a750c12050853051054818026b0360a0, 0x126304a750c12050853051054818026b0260a0, 0xd110ca750c12050853051044818026b0360a0, 0x294104a750c12050853051054818026b0360a0, 0x25090ca750c12050853051044818026b0360a0, 0x25190ca750c12050813051044818026b0360a0, 0x300b04a750c12050853051054818026b0360a0, 0x304b04a750c12050853051054818026b0260a0, 0x306104a750c12050853051054818026b0360a0, 0x306304a750c12050853051054818026b0260a0, 0x2ca30ca750c12050853051044818026b0360a0, 0x318104a750c12050853051054818026b0360a0, 0x2d110ca750c12050813051044818026b0360a0, 0x320b04a750c12050053051054818026b0360a0, 0x31810ca750c12050853051044818026b0360a0, 0x50a104a750c12050853051054818026b0360a0, 0x42250ca750c12050853051044818026b0360a0, 0x42650ca750c12050853051044818026b0160a0, 0x526104a750c12050853051054818026b0360a0, 0x48610ca750c12050853051044818026b0360a0, 0x48650ca750c12050853051044818026b0160a0, 0x49810ca750c12050853051044818026b0360a0, 0x851904a750c12050853051054818026b0360a0, 0x858104a750c12050853051054818026b0360a0, 0xc0850ca750c12050853051044818026b0360a0, 0xd1810ca750c12050853051044818026b0360a0, 0xd18104a750c12050853051054818026b0360a0, 0x2272d8150c12050853051054c18026b0360a0, 0xd112ca750c12050843051044818026b0360a0, 0x12232d8150c12050853051054c18026b0360a0, 0xa1809028108d828209a41b001316618cc441b3, 0x31812ca750c12050843051044818026b0360a0, 0xd1812ca750c12050843051044818026b0360a0, 0x2215318150c12050003051054c18026b0360a0, 0x50a12d8150c12050853051054c18026b0360a0, 0x52612d8150c12050853051054c18026b0360a0, 0xc085318150c12050853051054c18026b0360a0, 0xa7d18150c12050853051054c18026b0360a0, 0x227d18150c12050853051054c18026b0360a0, 0xd1812d8150c12050853051054c18026b0360a0, 0xd2012d8150c12050853051054c18026b0360a0, 0x3181d18150c12050853051054c18026b0360a0, 0xa186902e10a182b20a26030013d6618c044003]

set_option maxRecDepth 9999 in
private def T19 : List ℕ := [0x1fc0201ff01ff03fc0ff07f87f8ff3fdfe000000000, 0xa1602e17801cf00013016069b2c048065030361a0, 0xe03c701f701fe03e7003803800f03c1e01e3cf7800, 0x13e031f00e0e0003cf80fc043807003c1e1e3cf7800, 0x1561e01861f33c153356600180c0c1800608c4000, 0xfc007e017e01fc0200f0078078f03c1e01e3cf7800, 0x7fe03ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0x412a208b0cc145c13c060006990c04c065800360a0, 0xf81d9c70038e071c1f80fc0e05c0f0200000073b80, 0x68322a1926190f300fc0780e1ac30c0600000319b0, 0x6902002f2a810f0c0cf047899a330301860c0c4000, 0xaa02002f2a810f0c04f047899a330301860c0c4000, 0xcce0666061e3c303f07e0019c33800001e3cc6000, 0x666030f030ce7e01e070000000781e0cece0003b8b, 0xcc0e6606061e3c300cc606061cc3b018060c0f7800, 0x700e1e0729873c0c30f18606600c3018060c0f7800, 0x1430e6606061e3c30ccc606001c03b018060c0f7800, 0x3cc03e6000066300c0cc6060784f0bc1e0060cc61b0, 0x143c3e6001866300cccc606180700bc1e0060cc61b0, 0x3cc21e6006660bccc3c47e0018c3031980102001b0, 0x69022a8107e10fc00f305989e23c00c061830001b0, 0xaa022a8107e10fc007305989e23c00c061830001b0, 0x330e1986019e0f30cf05f800630c00e070000f7800, 0x100562a8107e10f800f305999e23c00c061830001a0, 0x680e2a0707870f0c0cf0660f82f0030180000f7800, 0xf302798019862f0c03318180630c0c26160c0c61b0, 0x98c22a611f813f001c31618198030301860c0c61b0, 0x3003f061e01e00fc0c335998663cc00201060cc6000, 0x16802aa01601f803c0f0078099a3333198060cc6000, 0x300cf186607803f000cf66180640c83c1e60c0c6000, 0xc3e181e6066b0cc0cc666180700bc1e0060cc6000, 0x1ac02ae01061f003c4334198660cc3c1e0060cc6000, 0x30ce6066019ec30cc0ce065e03c003c1e60c0c6000, 0xbc020d190a9913310cc78001e03010d0660c0319b0, 0x1430ee18007980c30c0f6061e07c080c0660c0f7800, 0xa80e4a0707878c0c0cc6078e02c00301860c0f7800, 0xb00e4a0707878c0c0cc6079e02c00301860c0f7800, 0xccf00666618303cc03e01d98330301801e3cc6000, 0x303f00666618303c033819d98330301801e3cc6000, 0x6222218908270b0c983381b020600c0e06020c61b0, 0x42c2080f31a10b0c983381b10048030981880f7800, 0x2aa00ab140718f18cc0998981c3700182080000a0, 0x6a200ab140718f18cc0998981c3700082080001a0, 0x130c2067819e0c33033099858630c30180060c319b0, 0x30ce067819e003f0333999d8630c30180060c001b0, 0x80962a2115811e0d988101a0180c030c0603ca7800, 0x67c00fe30ce1e1de070cc0cc0781e0c0c0000000b, 0x1f002f800286600cc00f1860783c00ce671e3cc6000, 0x50cef80028660ccc30f1861f83c0002011e3cc6000, 0x1fc00fe00ff01fe07f9f81f83f003c1e1e0000000, 0x400cef80028660ccc30f1861f83c0002011e3cc6000, 0x140cea066061e0c303f01e0199f33800001e3cc6000, 0xccea066061e3c303f07e0019c33800001e3cc6000, 0x50f0300668780003c0cf1e1999f338301860c0c6000, 0xccf18668780303c0cf1e19e07c08301860c0c6000, 0x1280e0a1706a305a0055181a982c0030081e0875000, 0x1a80a0a1706a305a0055181a982c0030081e0875000, 0x1aa020a1706a305a0055181a982c0030081e0875000, 0x1a80a4a1506a305a0055181a982c0030081e0875000, 0x1aa024a1506a305a0055181a982c0030081e0875000, 0x1aa024a5106a305a0055181a982c0030081e0875000, 0x1e2024a5106a305a0055181a982c0030081e0875000, 0x1e202685106a305a0055181a982c0030081e0875000, 0x10d46474521e90298055181a982c003018122895000, 0x11446474521e90298055181a982c003018122895000, 0x114464a4521e90298055181a982c003018122895000, 0x2b024a4528690298055181a982c003018122895000, 0x114464a4528690298055181a982c003018122895000, 0x1280e06a34a5505a0055181a982c0030081e0855000, 0x1a80a06a34a5505a0055181a982c0030081e0855000, 0xc0ef101685105a0055181a982c0030081e0875000, 0x1906e047007f0a6025418630183c080664ea800000, 0x60c2e047007f0a6025418630183c080664eac00000, 0x1906e807007f0a6025418630183c080664ea800000, 0x60c2e807007f0a6025418630183c080664eac00000, 0x1906e807043f0a6025418630183c080664ea800000, 0x4146e807043f0a6025418630183c080664ea800000, 0x60c2e807043f0a6025418630183c080664eac00000, 0x1906e807047f0a6025418630183c000664ea800000, 0x1906e047047f0a6025418630183c000664ea800000, 0x60c2e047047f0a6025418630183c000664eac00000, 0xa0a20e0320670a6025418630183c080644eac00000, 0x12092421320670a6025418630183c080644eac00000, 0x47023079061f01980553018e190c3c060182011000, 0x1c6023079061f01980553018e190c3c060182011000, 0x4702e301061f01980553018e190c3c060182095000, 0x122124885280708a82151e032188c0001e60c055000, 0x3c321987181f303ccf079800000030d861830f7800, 0x3c32181e19e03cc0cc3e61c0000030d861830f7800, 0x10ac282e101e7203c03f07999833c10d06183000000, 0x8332599807980c3c3301f8181f0380000060cf7800, 0x2aa00ab0c0788f01c367818790c30060082011000, 0x6a200ab0c0788f01c367818790c30020082031000, 0x40a614290b818ec0c4c78105003012018060c21930, 0x532014f0c0f29e1598133ac386060040800003980, 0x54601590c0f2e615e010fa338181800c062100000, 0x10560781c261390d68c0b98de1200c0000630001a0, 0x10a42084bc91d610423121624c3001210ec01823080, 0x4833386601186833003307999e0fc30f870000001b0, 0x12b0291998587c0c02c34660198f30f1f80000001b0, 0x20b20acf053f015c02f0c3b0189858030c02100000, 0x2292801d0683128414522a205b000f10430a021800, 0x1003a4c210683128414522a2079000b10438a021800, 0xa2c222530987128414522a207b000f10418a021800, 0xb0c222530987128414522a007b000f10438a021800, 0x1254222530987128414522a207b000f10438a021800, 0x1c02a22530987128414522a207b000f10438a021800, 0x1a022141903a149044150ca0b83c0048065030341a0, 0x1a02200e5065949044150ca0b83c0048065030141a0, 0x1ca150b065949044150ca0b83c0048065030141a0, 0xc18a150b065949044150ca0b83c0048065030141a0, 0x1808a150b065949044150ca0b83c0048065030141a0, 0x1a20a150b065949044150ca0b83c0048065030341a0, 0x1a20a60c5065949044150ca0b83c0048065030141a0, 0xd0648712253128414522a207b000f10438a021800, 0x1c02a49612253128414522a207b000f10418a021800, 0x1cad105065949044150ca0b83c0048065030141a0, 0x1808ad105065949044150ca0b83c0048065030141a0, 0x1003a71412253128414522a207b000f10438a021800, 0x1011a71412253128414522a207b000f10438a021800, 0x2292801d2253128414522a205b000f10430a021800, 0x2312801d2253128414522a205b000f10430a021800, 0xd06e0152253128414522a207b000f10438a021800, 0x1a02202e1150b49044150ca0b83c0048065030341a0, 0x1003a4c212603128414522a2079000b10438a021800, 0x11c246c1150b49044150ca0b8380048065030341a0, 0x110d24651150b49044150ca0b83c0048065030341a0, 0x50c246c1150b49044150c20b83c0048065030341a0, 0x1a20a4651150b49044150ca0b83c0048065030341a0, 0x110b246c1150b49044150ca0b83c0048065030341a0, 0x110d246c1150b49044150ca0b83c0048065030341a0, 0x1a02246c1150b49044150ca0b83c0048065030341a0, 0x1a20a46c1150b49044150ca0b83c0048065030341a0, 0x110d264c1150b49044150ca0b83c0048065030341a0, 0x1860264c1150b49044150ca0b83c0048065030341a0, 0x1a20a64c1150b49044150ca0b83c0048065030341a0, 0x5c2d105150b49044150ca0b83c0048065030341a0, 0x11c2d105150b49044150ca0b8380048065030341a0, 0x1254209875961128414522a007b000f10418a021800, 0x702203a128e149044150c20b8380048065030341a0, 0x702203a1465149044150ca0b83c0048065030341a0, 0x7428259465149044150ca0b83c0048065030341a0, 0x70228269465149044150ca0b83c0048065030341a0, 0x7428869465149044150ca0b83c0048065030341a0, 0x1ce826946c149044150ca0b83c0048065030041a0, 0x5086826946c149044150ca0b83c0048065030241a0, 0x508e826946c149044150ca0b83c0048065030041a0, 0x50c6826946c149044150c20b83c0048065030241a0, 0x7022826946c149044150ca0b83c0048065030341a0, 0x702203a146d149044150ca0b83c0048065010341a0, 0x7022886946c149044150ca0b83c0048065030341a0, 0x702203a164c149044150ca0b83c0048065030341a0, 0x742825946d149044150ca0b83c0048065010341a0, 0x1ce826946d149044150ca0b83c0048065010041a0, 0x7022825946d149044150ca0b83c0048065010341a0, 0x1ce885946d149044150ca0b83c0048065010041a0, 0x742885946d149044150ca0b83c0048065010341a0, 0x508e885946d149044150ca0b83c0048065010041a0, 0x1ce8a5946d149044150ca0b82c0048065010041a0, 0x7428a5946d149044150ca0b82c0048065010341a0, 0x1ce8a6946d149044150ca0b82c0048065010041a0, 0x7428a6946d149044150ca0b82c0048065010341a0, 0x41ce8a6946d149044150c20b82c0048065010041a0, 0x742886964c149044150ca0b83c0048065030341a0, 0x896886964c149044150ca0b83c0048065030241a0, 0xe12886964c149044150ca0b83c0048065030341a0, 0x702203a164d149044150ca0b83c0048065010341a0, 0x702203a166d1490441504a0b83c0048065010341a0, 0x742825964d149044150ca0b83c0048065010341a0, 0x1c6885964d149044150ca0b83c0048065010241a0, 0x7022825964d149044150ca0b83c0048065010341a0, 0x742885964d149044150ca0b83c0048065010341a0, 0x41c6885964d149044150c20b83c0048065010241a0, 0x742825966d1490441504a0b83c0048065010341a0, 0x1ce826966d1490441504a0b83c0048065010041a0, 0x6302015900a750c12050853051054c18026b0360a0, 0x6302025900a750c12050853051054c18026b0360a0, 0x24920d1100a750c12050853051054c18026b0360a0, 0xa2820d1100a750c12050853051054c18026b0360a0, 0x18222318100a750c12050853051054c18026b0360a0, 0x182223181022750c12050853051054c18026b0360a0, 0x24460d110ca750c12050853051044818026b0360a0, 0x1a302126304a750c12050853051054818026b0260a0, 0x844a25090ca750c12050853051044818026b0360a0, 0x902a300b04a750c12050853051054818026b0360a0, 0x1a302304b04a750c12050853051054818026b0260a0, 0x1a302306304a750c12050853051054818026b0260a0, 0x1810a31810ca750c12050853051044818026b0360a0, 0x1a302320b04a750c12050053051054818026b0360a0, 0x872526104a750c12050853051054818026b0300a0, 0x1041e42650ca750c12050853051044818026b016080, 0x1a22526104a750c12050853051054818026b0360a0, 0x1081648610ca750c12050853051044818026b0360a0, 0x10a32526104a750c12050853051054818026b0360a0, 0x10b02526104a750c12050853051054818026b0360a0, 0x1a302526104a750c12050853051054818026b0360a0, 0x141649810ca750c12050853050004818026b0360a0, 0xcc2851904a750c12050853051050018026b0360a0, 0xcc2858104a750c12050853051050018026b0360a0, 0x60c2851904a750c12050853051054818026b0360a0, 0xa142851904a750c12050853051054818026b0360a0, 0x1a302851904a750c12050853051054818026b0360a0, 0x1a22d18104a750c12050853051054818026b0360a0, 0x5282d18104a750c12050853051054818026b0360a0, 0xa28202272d8150c12050853051054c18026b0360a0, 0x60c2d18104a750c12050853051054818026b0360a0, 0x24460d112ca750c12050843051044818026b0360a0, 0x1822212232d8150c12050853051054c18026b0360a0, 0x442a31812ca750c12050003051044818026b0360a0, 0x1810a31812ca750c12050843051044818026b0360a0, 0x2b200a7d18150c12050853051054c18026b0360a0, 0x4b200a7d18150c12050853051054c18026b0360a0, 0x1a2200a7d18150c12050853051054c18026b0360a0, 0x1210652612d8150c12050853051054c18026b0360a0, 0xa28200a7d18150c12050853051054c18026b0360a0, 0x63020227d18150c12050853051054c18026b0360a0, 0x1a30252612d8150c12050853051054c18026b0360a0, 0x44ed1812d8150c12050853051054c18026b0360a0, 0x2446d1812d8150c12050853051054c18026b0360a0, 0x5c02d2012d8150c12050053050050c18026b0360a0, 0x1a402d1812d8150c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def T20 : List ℕ := [0xaa801561e01861f33c153356600180c0c180020844000, 0x3c3000c0cc78066198f0303009804784f0bc1e0060cc61b0, 0xac0914464a4528690298055181a982c003018122895000, 0x282881906e047007f0a6025418630183c080664ea800000, 0x282881906e807007f0a6025418630183c080664ea800000, 0x282881906e807043f0a6025418630183c080664ea800000, 0x282881906e047047f0a6025418630183c000664ea800000, 0xc0f033c01e601e193c32cc3e61c0000030d861830f7800, 0x2601820b20acf053f015c02e0c3b0189858030c02100000, 0x261082292801d0683128414522a2059000b10430a021800, 0x700a8a2c222530987128414522a207b000f10418a021800, 0x700a9254222530987128414522a207b000f10438a021800, 0x68828c18a150b065949044150ca0b83c0048065030141a0, 0x729a20a150b065949044150ca0b83c0048065030141a0, 0x8a49003a4c212603128414522a2059000b10430a021800, 0x6882910d24651150b49044150ca0b83c0048065030341a0, 0x6882910b246c1150b49044150ca0b83c0048065030341a0, 0x6882910d246c1150b49044150ca0b83c0048065030341a0, 0x4709a20a46c1150b49044150ca0b8380048065030341a0, 0x14309a20a46c1150b49044150c20b83c0048065030341a0, 0x44349a20a64c1150b49044150ca0b83c0048065030341a0, 0x6022910d264c1150b49044150ca0b83c0048065030141a0, 0x6180910d264c1150b49044150ca0b83c0048065030341a0, 0x1c08807428259465149044150ca0b83c0048065030341a0, 0x1c08807428869465149044150ca0b83c0048065030341a0, 0x1c08801ce826946c149044150ca0b83c0048065030041a0, 0x1c0880742825946d149044150ca0b83c0048065010341a0, 0x1c08807428a5946d149044150ca0b82c0048065010341a0, 0x1d0841ce8a6946d149044150c20b82c0048065010041a0, 0x1c0880742886964c149044150ca0b83c0048065030341a0, 0x1c0880742825964d149044150ca0b83c0048065010341a0, 0x1c0880742825966d1490441504a0b83c0048065010341a0, 0x68c090a32526104a750c12050853051054818026b0360a0, 0x21c9a302526104a750c12050853051054818026b0300a0, 0x6889a302526104a750c12050853051054818026b0360a0, 0x3309a302851904a750c12050853051050018026b0360a0, 0x18309a302851904a750c12050853051054818026b0360a0, 0x92481a2200a7d18150c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def d18_0 : Ds := [
(0xa066061e0c303f01e0199f33800001e3cc6000,0x128c1ee6b16a4a0e6290620800660a06763c74484403501103d69433402978413c00901900e00601601e02602f03300358320c01525d26c445301504064279c0d08a0f1948e3316e8be03411b22804673d30505a6281e209e505358b845ae3910f900c5435ea3a430024aa81c5109901009e4199a54b98b745f02206d3ad908b5c821de301160c),
(0x2867066750cc30f1861f83c0000001e3cc6000,0x18b9460f7354941cc520c41000d0050cec92e307b9aa4a0e6290620800660066781c33801102902d03103500901901600e00601e026043047003803314ed485027280a4bc12390c38a0cd2824e11c2b4044b04985199a43140a71c524b502095691988d500414ac83330aa0292f04887122233152d1050b3a8011008652e4c2a4e84b8a07b62a3106f624311414020d2c1062b7a800695c20a18732ca0324e813c2d529201a0e2884af021210),
(0x57002f070c7031a7a5984c2c06018c044000,0x10945ee5b10a494c20906d38000e0248343801d23823c71c7a802903103901103d00d009006043047f8300380373d900122690daa20c2c0492279ce41804172592525446047204047230ee50e0f9240a19d220c48c900224806459d12510036092f0b947510e9106036480a60e243be120246c3b9408be492248a380701498101130c),
(0xa066061e3c303f07e0019c33800001e3cc6000,0x128c1ee6b16a4a0e629062080068006678c08b801123413834000901902912432400e00601601e02602f033003583104ad48cc47a80f314128090169c414b483338aa01d0a945668152c300e18152d521e1101a32164f53a2a4b0e81c880588016a4a37b94620e2e485825a8083aa262ae0c4806a490f10ac40625514118091c6b01140c),
(0x57022f070c7031a7a5984c2c04018c044000,0x40e2122d241401891c2de01280e81491200881c81e80a806804803021823fc1801c41a441010eb522436bdc68c00b2b24720c020b92c928ab301027a5b209187728127c1232314f3824e8246a38d220c48c900414956019a4a428e91809114981001709),
(0x1229022f070c7031a7a5184c2c04018c0c4000,0x89c8a86341184385bc01d02902102d025009006015043047f830038838c1c69208b79da4629e7049d048c8c3b94093e091a8e222471606401054b18225911220a0e54c472580224950019a475ad06114114c9a1001308),
(0xe01305a722508704e03000d34b026503034130,0x6948306080b01b402170868878813c79c2b41387207a403513003903d04304700388348d912190b902093418b2481178c22515006b24e381ea0ada7208ce192096b980349672b221119520210251c209322e28d704b491048ce5c0667122f925a919a00245d262c8b6c006726437ae09338916c86f00170c),
(0x30070a91255098c0a63000076c0068680f5800,0xee20a22e00348f22314322a18600940e40f40540240840d40c40440740b401810c11fe0c00e00dcd7c00a3064b115095b0126c466419ac5820993ca20a81070da793c871a98088a49098ad62c104c9c8001a06),
(0x1047240f255098c4a430004f6c0068680c5800,0x4083d001499234a2d401681c81e80a81080681a80c804803021823fc1801c41882e69d461be401918011d0a4c8292a070880ec5c9286400522e4332cc5720107c92d6bd4b0ba46888082ae00345926a5ee6a8c2885720044a6b803348ef001509),
(0x4c0304d1215494c4a1b0007261060e600441a0,0x34645a0da010b4a25e05200481c91801281a80680c802808814821823fc1801c0188270194973245104ae39a0a9300f6adc4540c89018989d039005020c888812d3c96c2882c51a079380b43d2d04072711af5b88081a48514ec3041154862001609),
(0x412510d1215494c4a1b0007363060c200441a0,0x24245a0128c245400681aa9640221801480e89209e01c80880480a80c821823fc1801c019422530ee1c0c01a621232005c8e20954c3b9303006961d048ac320216f4b4101c9c40944e3824a830c553826040f2689870c409312421b5ea801d1448cb001809),
(0x4c0310d1215494c4a1b0007263060e600441a0,0x18812f1e200e4cf0ea0024cd00554700a5c8006410c11fe0c00e00d8728c4092626088a6628120c5c7081877192a188ae509e5041b2099ae5020b320b278d870448141649114e60822e9314c389250c472300aa7040681e4d13da8801715488e00120a),
(0x106302a9460d4434181a133023010e020c41b0,0x8888b88bc7281b40290090190a00ac02102d03528800501501d00d025043047f83003803104e0299696c9453292703832788835bd008ba4d62d0d800916086142c8080861645aa134293c8b0881686c4221c880808ed484113496a001808),
(0x1065042b460d4434181a0b3022018e030c41a0,0x41e3940902ce09409621201681081c81a802806821823fc1801c019068881727b98d49c256aa40344441ade8045d26b0ea484028964d305a75a41144942124ed286009194e78d4c044d2215216a80289a483ad04880700c98d001209),
(0x2449102746c14704019b0303220188630861b0,0x69082411801d32c8385bc015035021304019006043047f830038030a840299c97c8ea498e51402d901ab30203290f24082e4bc113c98a3882502a2993cc93a9a1048d0114414940a89e4e32d04800713498d001208),
(0x409304c925408b043630007362046860006130,0x8148a88bc3208386080b00b40bc02d03102101503502500d02901901d03901100503d043047f830038038c1a8915ec5892a119e5049b13846449d0071a4b610683240f3c96c001c04),
(0x4095408b25408b0436300073630468600060a0,0x113116027804a05206226001202a04202203203a07201a00a07a08608ff06007006b03dc81a92d3104a33ca0936070c6082ae4c5192d505e668a458b8041a4e8038d25b1861102780e4501981188f1248a0001607),
(0x4491408b25408b0436300073610468600061a0,0x1c920c02d12e1e802c14502f00b40c40840d40540940440a40640740e40340140f410c11fe0c00e00e502b52812d4c888a1628113c9a6114ca60607944020bccd548b17006449d0071a4b610683240f3c96c001b06),
(0x8055408b25408b0436300073630468600060a0,0x5a802503102913001101500901901d03900d00503d043047f83003803425838480b216241a12f5b1d23004a33ca0936070a84d2b8303c9e020d06481e792d8c3846234492281861102780e4500547718117c8a2001308)]

set_option maxRecDepth 9999 in
private def d18_1 : Ds := [
(0x8451408b25408b0436300073610468600061a0,0x14502d14e1e822e02f1e200c42c00440540d40a40640740e40340140f410c11fe0c00e00c834192079e4b646496b20b1390520d2e400ef93165130c13c95088142799c181e4d00447714116c98a001806),
(0x7019868fe0602600e0380047260700e6073980,0x760a30940679108638e4887806ab78072838268270032d08042e0912805a06200c08608e0071062181a753a4c485477c409908c30a0a68019172ce41052700e4a8b9e559a006c5c851184035061c1c72b80c6a082584656918e3406b048a20a4713824e53ca4838c86824c594d0434910496c001a0b),
(0x8047022b60718230e03800532b05026b1001a0,0x14841a00eb8a014a4425001081a81680a81c812806821823fc1801c01ac64045cd49a484392088de43c962080af3b64c525ac30860816440a5c83ac125446f51dcf2a6418440d190a6044325b12a715e088a4b3a164880704c8ce001309),
(0x8047422960718230e03800532b05026b1001b0,0xd50c4002a76005a03aa6805302007a90807204a00c08608ff06007006a3bc404c8b07052e41d6092a237a1c90446f21e4b105aa60207918a9538af0443259ce20bca082a4c4a164880704c8ce001307),
(0xb08343f102b180710c2c00787800e061833980,0x12d10b1841861e91e51a60c30aa1a81ee00d40f40c410c11c00e20d09744e459a402880d5b06953cc11297003e2c1b82252e000c5921bc4b80de18824a6b8a9300f2445e45886d5410f044262222770cb2024435020b235910a8501bc310496c00120a),
(0x9818a418810ca0c4218982434c09e7ec008400,0x878d88a68c5808208a71803a06205204200c01c02e037f0600650653057171123141a62c9eb88dc9245d0118a091d2111061530a73480e3422b289a19248110d8a31cb20460e488a092026001207),
(0x97104f4d814e04039602070610e304183a00,0x41029221641c11a44601e8149c600c81281681880e808804803021823fc1801c41900c72ca1689e9105cc50de62480d5a4d091d002454638043485b243dcc190510964073d83202229142b6c0e54c808890a44b96083e4d60443601e62490e001609),
(0x519104f4d814e04039602070410e206183980,0x42c43c81c03903501902502d03100d021029011006043047f8300388331d4010da84c82b4b4c42c5878004173143899f202d2d39600918912156f4820e9358f600a20922b1b8ed4a966822510082662811748e3001308),
(0x2059104f4d814e04019602070610e306103980,0x16c10f00440d40a40854e18b12e16f00180c403406410c11fe0c00e20c854b96083e4d6082c7987143a4022cad6020693d2f600a20922b1b8417a18389a4e0082e53071349e0001306),
(0x2099104f4d814e04019602070610e304183980,0x1a500944716f00840240660e0e120a00c40d407401803410c11fe0c00e20c073344a58d21410ab7a410749ac31d4010da84c821130ce0455278c417298389a4f0194241c716c820001406),
(0x418338091541c020781842083c1401830319b0,0x30244a05e44c31e00880eacc00c81480a81681a81280281e80681c821823fc1801c01bc416c2408b10a941e8218450c5c41a926744ad780c500cec7488859003499cd3a9e5104e962e0d9200453c1113923834647c40a3264e69149880707c9cd001709),
(0x2a61c60750c10f01018798c3331980000c61b0,0x81462472c03102943c0118a803900902d79c03d02500600e01601e0430470038835818d52466238a4181c83ae2c6bc417c52a3c900720ed80c858981260c8b7ba0a6c403241888b5eb3c90700c416c48578820428cf91d2520e307310b3be441b1ed3c50e800c50b54942ce2020e5041a2204c300160c),
(0x2987c01f53013c00061e630c00c0660c0f7800,0xe58b7006203205205aa68a7806ad48f4801201c00c02c03c04c08608e00700620b50f1ac876006440242539270a92d918a889c1029a115b14e4b6432010a4864279d493820d19888298ac7b53153a00525f1314901824419de20a9c9401074b46150a04025402906d898ef00150b),
(0xa7809780003cccc606001b030321960c0f7800,0x3443308b80198948b014401142c88459c02d00600e01601e02702b00348320c111057261e08385841a969100830216c148313c6007106611561280d16b96163e01135c8482503a8a67b1ca0496d4a54d788ee91828001408),
(0xb9809f80003c3cc186007c0f80c0660c0f7800,0x34a09a45c09c2a234e45200700300b00f013017819801ac1ad8f534a9921c662dea719123b4a2081a44424e19d8b7a8e82c8cd4ad8f694c79212e62ded520b2724ef2acc74b80d62883009278a20a0b16f3212d914ea001009),
(0xc219c01f53012c00079e630c00c0660c0f7800,0x678f60072022848f5007a85893804b109f0600c01c02c03c08608e007106a91d31810a34360d8aa482a4cb380a67292c1adaf299b05b1524822742a401c051490201118e40ceb7a0ed0456a126012b6063a9805c521101643ba4c1a00e794414acc36422d530a891d6600140b),
(0xa86081e02c0c0f31e18663cc0c2610000c61b0,0x1a804b1c01681899802280c80300700b00f013815801a41a5512320891c4e525119104e09c620c5883c0aa4812a8c022249c861e2982082005434a8236410e38a23246085024e3a4418b10904a07520f12092090c2a001009),
(0xc4072a6154c10f01018798c3331980000c61b0,0x2dc31201681881481e80c80881280481cc524147c180300700b00f021823801c0184407a547920ae41df01903110246281aa49e480ac413a8c5825e8020ed90c85818111922c441af59e453010a0b647488417a8e5819c8020e01882d810af298085b431124e62b5270c44b4008363da7821d1020e5045a2204c300160d),
(0x1e1906674cc1f00007819833301801e3cc6000,0xf58f08e19168023068e2867004247027805201c02c00c03c04c05c08608e00700620b8127948688ca6702271343240c800a92f939825b00f69c702250c580683a6046bce883dac881d2598a1045c942847001607),
(0x68703875701cc0007981a032301860c0f7800,0x16400854d08b1c90ec18f00d5c308e00452b002407409401803805810c11c00e00c01125ee414e450820239e7921433156e6440f4b60532db1825e09320f8c8a62286c7422c598a490ded6422f698921acab430e56912388191594836bcc880c8c4422091deb00160a)]

set_option maxRecDepth 9999 in
private def d18_2 : Ds := [
(0xe660fe00003c00f807c19833301801e3cc6000,0x1a0182306222014b1228a00700b00300f01301701b81d801b41b9af398ac92d285b1ee41d52481a11241230e045158b4c8046c5ca1b9af33109929675bdcc2a120534ef6a4ec59506539cd79989448ab535cf520cc92ce5001109),
(0xae00e600003cc034019660cc0c1e0070ef7800,0x34825c41631e3a22d42964060049202da01281680300700b00f8118019c1a0f26c4867160308810191925a62d41dd2790c3514e88b8c51b4907b8ed198aa891e83a1d150cb2334883ba2f29243699ae500e5219287b54e790e092468001409),
(0xa980e180003cc0340198630c30f8760c0f7800,0xd18e88670082660c78d2802301805b058012870c8846806248004200c01c02c03c04e056006906838c12685e2238e8102445b981198a0635f1941cb581ec41cc22b421102032324b3c480189a78a20e0906e8a0ea0a5a04a9d1794921b4c32004d3c641721e5698e05312e5a5456c46623e0e001a0b),
(0x100668780003c0cf1e1999f338301860c0c6000,0x128c1ee6b16a4a0e62906208006a2878164080468c74043c0215380090197948a454402900e00601601e02602f03300358320d120099059c2c5923069dc81c8c5041ee148296ad916c86f839044a80f298f2889c90154d78622338a049a2e0b44a7a40a720e68942f3a22f22c1248d913a1e4601aa1ad07011f10b04a1a227791609286c01160c),
(0x667a78180cd3c0007867bc30301860c0c6000,0x324b8c1ee6a928398a41882001b029e058b9460f7354941cc520c41000d400cce65801207a04206206a03205202c01c00c03c04c08608e0070066281cd60a414ac09129c5430e13254069d059304f105c090cc82c0862a41268961531a90058a3990f2a92d398af0a1803140c105b05a5c83802322a49788083bc4150da9229202882d931062980c0b95048961114107248a30ce0408835392f0a0ef4906d0aa2002110f),
(0x118668780303c0cf1e19e07c08301860c0c6000,0x25183dcd62d4941cc520c41000d800ccee50e88468042032052608012228a0801c00c02c03c04c05e066006b06b83245311a31392a4024f13827898ae8292d0ade05242f3150e388062c18e68a4102cce005a55312f80830590669140c3810220d504c423088858218702ca682c226c9c060a01311809146b01130b),
(0x286907e10298055181a982c003018122895000,0x3023ca3d220635e44e21a19c25635839000a81081280280480680e80c81481681881a81c81e821823801c41918e6890f1c220810227c46e5c98e128124a16c89a04105d11bd72614c06a90b90d273a8090bd12330ac239e25402d8808e8316d880527b08f684f01ba202060c58e207c84c8b84f8202a911910bc503b952228e9881e8648a1001d0d),
(0x7011060705a0055181a982c0030081e0875000,0x880681880280c81081680a81e81c81281480e81a821823fc1801c0194e854a26082097b002438720b54b2004670e416a545884c97824839905880f0549a9001305),
(0xa1706a305a0055181a982c0030081e0875000,0x9460f7358b5250731483104003906a80ca307b9ac5a928398a41882001c0350165183dcd62d4941cc520c41000dc1280ea30c38f68a78e50970f59170d78f40328c40d60d20d28d38c50f70a10940160b6817904103111801203204203a02206204a00a05202a05a06a07207a08608e007006d1bd6c814808c86102d842c9e712c80119c3905a97b1408a04d0c9c53a811305a99220d719915c88f421d1535f201a0c032c07),
(0x460506a305a0055181a982c0030081e0875000,0x1c645000680480c81080e80881881a81c81481280a81680281e821823fc1801c41b60f5b25120d0e29e4142a201992c1c5a13c00f911ec4480e88a0d52c80119c3905a9001605),
(0x464506a305a0055181a982c0030081e0855000,0xac8207b47b87888908ac21c5b44a059853053c73400d02501d01103100900502901901502d03503903d04304700380388d847c0eb0c9ad1918b81de0944a74480a686264a4c01214b910ae5920d13a201c8cb1c5a17c004915838b427801f22292031ca2938287b110539a28824d82c8f8998e90db1611f03ae4818e2462e0179e4d00200c),
(0x4a1506a305a0055181a982c0030081e0875000,0x4a307b9ac5a928398a41882001d8354065183dcd62d4941cc520c41000e81a80b19416e691e9518e82b0620800700940761c7285085b46340900ac1947b40b01280bc7b838c69469c6b06bc8846906ac32881882089802100d00901d01103102500502901502d03503903d043047003803711626c92c01a08328113b9a99160d645d2199e44190a044ae6a64759002338720b52c7b950402226c8e5544080b64930c2c790115c8e2032b08),
(0x4a5106a305a0055181a982c0030081e0875000,0x4a307b9ac5a928398a41882001e83c4065183dcd62d4941cc520c41000f01aa0319416e691e9518e82b0620800760d4058ca0b7348f4a8c741583104003904a03c4a41039435c35631035e40c15e0583dc34a2443d415635845a34e3d01c601080480680a81681c81480880e81881ac4400281e821823801c01a9059013173ce6005eb608a41a9cc6a1f28806e3c00363c816ad0710c2f5b04524a203240e3a9722150c7aa201207270564008ce1c82d4b043880305488f042609),
(0x501506a305a0055181a982c0030081e0875000,0xd00901902101d01103103503902902501502d00503d043047f8300388329a2d52160924ef6081270d01829641024e1983049ca9881016c946001404),
(0x685106a305a0055181a982c0030081e0875000,0x25183dcd62d4941cc520c41000f81e20319416e691e9518e82b06208007a0d5018086280ac19c7a84301283b42246386b073c8205087286948185944a072428c0b000900d01502502d03503902901d03101100503d043047003803105cc591437a40a4a0113982e9160d73c8b40d8691ca80452d09a4a63d510090393829520112982e91de11c4022aa4b63043880305488f022708),
(0x701106a305a0055181a982c0030081e0875000,0x970e5005201201a04a02a05a06a07206202200a07a08608ff06007106d9306e81d6443ce58850a900664b1d2121e4041aa51621325e0920ea498112a02e91de1144035164c5ac62880302c88f001307),
(0x15810a610298055181a982c003018122895000,0x54055002201a03203a00a01204a04202a05205a06206a07207a08608ff06007006f3c98953410286435b4442c0c18c1881a84d09dd26402379c4d22a417c8a75440b825260204e2c8eb514c03b46992968001607)]

set_option maxRecDepth 9999 in
private def d18_3 : Ds := [
(0x47050a1705a0055181a982c0030081a0875000,0x1a70ca1661e80ab1ea22c22f0431410e412512716d1ee00a40740c40440240140940840540b40d40e40f410c11c00e00c6d7959159c1283467616047825138e2d0b2002c88f6206a1402d700640c40c5b64239cb06a91100e46835ec2c5c74486d89d85811f230d83885a7901f02190a800ae6c92700200a),
(0x94070a1705a0055181a982c0030081e0875000,0x10945ee6b16a4a0e62906208006e006a32b472432c63469c3b47a06bc5182a421823462009c4302a80948b85986ac88c01902101d01103102500502901502d03503903d0430470038033960d520608c8c103d8b1a8882882203164549e91b4e364600410b28b4c75910383a4e345a95c0089110e8354c880d279ca8544c0925b0012608),
(0xd4050a1705a0055181a982c0030081e0875000,0x10945ee6b16a4a0e629062080070006a36b083c3b469c7ac6046207a03b039059809c0bc0942342a86ac83880c8a001900901d01103102500502901502d03503903d0430470038037b1408202d149d1398b26a46824003590ad11c2f32c80119c3905a963d408384d0c9072c1aa44403918c882a257264d384645b0117c8e2012508),
(0xd5010a1705a0055181a982c0030081e0875000,0x42517b9ac5a928398a41882001c801a8e2d16f0650ec1ed1471841810aa2221662031ab00340640840740440c40940140a40540b40d40e40f410c11c00e00c4122d838bd3203d8a0410168a4e32150015cd924ed398b288068240615bc822b2510006b215a2385e62b46b8440679e411918b11df2881644c40230e4e094f06a8d100e48011f0a),
(0x474521e90298055181a982c003018122895000,0x128c1ee6ad89518a839062080080094839460f7358b5250731483104004004511ca307b9ac5a928398a41882001f821a8c0240856618812700640e54f1e518d0095cd16f16300a4054aa1450ec16916e1831cc18f0e104b00c5ab0250075e70e902a00d5610015811eb1ec1ed0621ee1cf00f410c11c00e00d92785b180d443ac241be4228211591ee0c1a20464c3802d1aa2f411260204e2c8eb518a04346992967611e1702228354f0b20751131048e5019491c9a1405ea0492c59e0503300a),
(0x4a4521e90298055181a982c003018122895000,0x9460f7358b5250731483104004104511b023ca0583d83ce31e35805220404a21c2c239804e2c62da2124542de45024e28a19400a81081280280480680e80c81481681881a81c81e821823801c41c96f491c5105b00bd5149d92800a02082e4b1e342c6d28228331723b80452ccf4b1a249808138b23ad41795315020b3c98f23a30029a1928e5881e864921012909),
(0x158128690298055181a982c003018122895000,0x2a051451801901102500901d03103900503d02901502d043047f8300388390a0c891434382a4241011985938e8019a35492c285e980151648a7001404),
(0x4a4528690298055181a982c003018122895000,0x25183dcd62d4941cc520c410010c1144728c1ee6b16a4a0e629062080084015816040b06b07304082a87947b009409c7a47a869c0a44345845bc4145188a081c1283a431c4a001502102500500900d01d01902902d03103503903d0430470038031b4a08a0cc5c8ee128124a16c818e18958f900705499180c87121a1784e98a8102b2485418914407939078b0ad801521a8f04b1f202221022b08),
(0xd4054a1505a0055181a982c0030081e0875000,0x42517b9ac5a928398a41882001d001a8ca910c1ae1a51e80860ca0e902b08116616f0e408c02722806516d0ea1282060e300340740440c40940140a40540b40d40e40f410c11c00e00da33b0a823c11808232140c49deb181642b42713cc54414d3c80f898c78a60522a4d43d80121c3905aa3960d522201c8c30b1e4041723882322d808be47140a730e2a9202d01260a),
(0xd5014a1505a0055181a982c0030081e0875000,0x42517b9ac5a928398a41882001d801a8cca02c1a502422d0ec0c402b1810271ed0e906516602f0ea2222060034e300840740440c40940140a40540b40d40e40f410c11c00e00c60590ad09c4f318e99154484408395035260169806428102b9a991c082bccd0b9475bd80121c3905aa3960d522201c8cb22620118727046163c8082e47140a730e2a9202d01240a),
(0xd5014a5105a0055181a982c0030081e0875000,0x84a2f7358b5250731483104003c00351ac23023c234e1941022de34a45a28204e1521540128149c81d81da35635e1c600681ab5c40400a80ec4400280881881681e821823801c0199259011172cea1b4e42c58b0424649e40545c42a0a7482460b55142c890444e19a417b140809c34482c7aa00120727048b4c40230e4e08443880904c98b012509),
(0xf1014a5105a0055181a982c0030081e0875000,0x84a2f7358b5250731483104003d00351b482c23023c20ce44c04e15a15239429829e1d234a34e1543561c21c61da00480681281a81480a80ec0400280881881681e821823801c01b64f2b10b38dd0524c0895c1448ea498113b828914235bc82930b103d8a0404e1a24163d50009039382729811534289248b4c40230e4e08443880904c98b012509),
(0x6a34a5505a0055181a982c0030081e0855000,0x9460f7358b5250731483104004506a02ca307b9ac5a928398a41882002202501c4f1a704a1ac18d2261ed1ca1e818a02f0650ad02c1af1820e31ee02b14622800340840940740440c40240140a40640540b40d40e40f410c11c00e20d6410cd10342e9006c7902d5a0e208d8f2020b91c464b81252ce4120ce1022b535322088048c2e9198b52406394527050f68cb18010b6498f4454e68a00919c2045696aa4402280a),
(0x94074a5505a0055181a982c0030081e0855000,0x11941ee6b16a4a0e629062080088006a32346b05b429873039049c7341943980a40ac5386bc2047a051888c02102501d01103100900502901901502d03503903d0430470038837b002438720b54768d91801042c860231623bda90a0a78a8cd9400922d208982d149cd28df18010b3c82363c8082e4711909880ae6c947012408),
(0x607685105a0055181a982c0030081e0875000,0x3941c600680480c81080e80881881a81c81481280a81680281e821823fc1801c41882c7906a5c24063d40805c34484b2004670e416a4e54400a906264bd8a0404e1a241001605)]

set_option maxRecDepth 9999 in
private def d18_4 : Ds := [
(0xd4054a5505a0055181a982c0030081e0855000,0x8ca0f7358b52507314831040045003518583da04e1184423d61d21942de34a1d41d81cc0483102c204a2da08645000681280e80881880480281480c80a81681a81c81e821823801c418c0d6144409d6f41ca96c552040c542a474be300182363c8082e4712c861a44d0c5c03a0b1519b28012f6004870e416a8b13a0704c8c1684645b0117c8e2012609),
(0xf101685105a0055181a982c0030081e0875000,0x2128bdcd62d4941cc520c41000f800d4728c1ee6b16a4a0e62906208008c006076046107ac5305bc20419c0355843a45a469c38409c2a882462869472400978472838c51451c03951801502502901d00501103102d03d04304700380363d4080903748253c22848cc1928ea2a230048c14a9300a0b100a471858f2020b91c445a62011872704a749a0a0490188443880904c98b022808),
(0xc41920b915414c058001e02c0cc46668c001b0,0x34231c1d840c410018c1244c29601c81a81e808803007021823801c01bc0672081509a35b2303a04a0c923200ee4a24d5148303548348af38c872a92d749003044e696037c4041a50e01df22a9a501c412446658446881b05c9e5001309),
(0xa119423915414c058001e02c0cc46668c001b0,0x82089801d89c82853853c8a80152ac03973003503d01100600e043047003803089ee699859400a4a18479dcb181674c50a2c2406106d4140f4c8c720d4e3a5e592006089ae2c06f88083695003264f3882f6b8102c986001508),
(0xa19943e114c140c4181e02c00f018060c319b0,0x1831c100240b40d5ab00f58e00c56912d1ec1ee1cf008401803805807810c11c00e00c2263d727341181060430cd91d65105316add0502441810b2be4d61907034644c9457883152e0e6a59241c0d28d24519e83bdae51123900e8038a67c9434844e7a5526b22000c87315ee6b10041d462bdcd224224b9a08be4b528226b9303be2000170e),
(0xa58143e114c140c4181e02c00f018060c319b0,0x41631e3c635245c016b4639844600880c81281a80481c81e81080300700b00f021823801c41a0ed7a54470e400899073d6a8824b8c984188a181807414837312f320e069469228cf41c0d19132515ed01de951043404e8019491c88d710660458829e4b001909),
(0x28232819e1004a01c030c1401800eb01c73180,0x1ca04f06f22f1c506e0af22a00342f00840b40940c40440a40d40e40540140f410c11fe0c00e00c85499c07b64a388615a00d7c98a8452c7a1d23a8c5201af5ba47519ea09460812425a8438850e8480f001a06),
(0x44232819e1004a01c030c1401800eb01c73180,0xd10350278379078d2837001a03204217857805202205a06a07202a00a07a08608ff06007006813c6154971802488184f62d2189489049cf699475886f0822a935042a4ce03db251dea094608124258c4d5b81154981001907),
(0x28238c19e1004a01c030c1401800eb01c73180,0x40a4103940da0dc15e05e00681080881281480c81681a81c80a80281e821823fc1801c41a062780325c58a2140b3b5527b8d14c9c6628e444022431609360f18c4e53032445a021526701ed928ef5846550888900a4035eb748ea329e3205712c840001809),
(0x3061007f0a6025418630183c080664eac00000,0x13413872068470478401902902d01503501d03901102500d03d009031006043047f830038834c4ef4406e9296208cca23ca08c84172cc08be446844f1b4d12c9c0001904),
(0x8c238c19e1004a01c030c1401800eb01c73180,0x3348886888147281b089078832c33080833c41842468c02d0b023423801182003503900501503d0430470038031050c50e4e82c07239a928cd1501ea5810228492194893380f6c947189887062a9340c8b9a9808c391c854a8c072e477b5c3884448480c001e08),
(0xe047007f0a6025418630183c080664eac00000,0x9460d73d8b5212730c85104004804824ca30735ec5a90749865208200240141465183dcd62d4941cc520c4100120060c328c1af7316a3a50620ca208008e00e039460e7b58b524e831464104004700681ca307b9ac5a928398a41882002380320d8718818918d0ef22c1830ed10d18e04a1841051c412e0024035c806f1e90e30a70054ad18520a04b18f16100c62b001810c11c00e00d8938d1179010900c56904c720610940a309033b4800bd6611da91b8e88c0b25b52a6002e22d06509a900cc5104ea63c820948d30dca901278299258d0f8806620829531e54a24c5c48772a02098801b952795ee6acc080a4c09483518111498106240e),
(0xe807007f0a6025418630183c080664eac00000,0x251835ee62d474a0c419441001281209328c1ed7316a3a12621462080094050519460f7358b5250731483104004a01830ca307b5cc5a8e8498851882002480380e51839ed62d493a0c5190410012401a0728c1ee6b16a4a0e62906208009200c8361c01962062483060c6383b44bc4382b061063403503d0091bc3944107246a003948c23801179c2b463c8981286145040318280060430470038030808b3094d28dcc49c688bc80848062b48263903084a05184819da4005eb308ed48dc84b0908814e3c801711683284d48ca40494c11a2141e0a649654b6220986403d52715278299258d0f8806620829531e500cc5104ea63c82098801b952794a41a8c090a2c0bdcd5981014981062710),
(0xf041007f0a6025418630183c080664eac00000,0x7207a460c12c61069402d01929c13c1344b849061468470403503902182801d78400d02503d8840090310060430470038832906650a41644093ca1153d6c1a22a920e92c0835a2478454c4b4ab10460895ea34882099a32b94f20041338646a9e5008267906d538a0104808a9c53486f7356604052604412a8c09122d18445044861b64a00210c),
(0x3061043f0a6025418630183c080664eac00000,0x7b013413872068470478401902902d01503501d03901102500d03d009031006043047f830038834a0eb9400e5322208cca23ca08c84172cc08be446844f1b4d12c9c0001a04),
(0x3061047f0a6025418630183c000664eac00000,0x7b013433833c68470478401902d02901503501d03901102500d03d009031006043047f830038834a0eb9400e53222218321822e2a84172cc08be446844f1b4d12c9c0001a04)]

set_option maxRecDepth 9999 in
private def d18_5 : Ds := [
(0xe807043f0a6025418630183c080664eac00000,0x128c1ae7b16a424e6190a208009a090499460d7b98b51d2831065104004c04105ca306b9ec5a909398642882002602022e51839af62d483a4c329041001340a0a328c1ed7316a3a12621462080098042139460e6bd8b520e930ca4104004c02089ca307b9ac5a928398a41882002680c18651839ed62d493a0c519041001300424728c1ee6b16a4a0e629062080098020a39460d7b98b51d2831065104004b00701ca3073dac5a927418a32082002580340e5183dcd62d4941cc520c410012c01907151058d60c38c48032e60c20c68970c18c70768c28560c40c7801a87002a052022820918470828f38d40568f4837801303006313000c08608e00700684b1c7811608ca47424b180d6c504a05184819da4081e35a44a338ec49c688bc8084801711683284d4806620829531e5104857194d1c800315a4131c8184652024a608d10806628827531e47b5cb302019304520d46048516044130c807aa4e28406208ac539a30c280f),
(0xf041043f0a6025418630183c080664eac00000,0x89481c82460c61002d0112a00191381344bc61448c68470403503902181801d78400d02503d8840090310060430470038835c9cf44027135328a50352cb0390a419942905910251282a2e5b0871048a302458b8723a1a9815ec8ac4133465729e4008267906d538a0104608a9e534882095460489168c2218225329f223da6708305b24000210c),
(0x181e1e180f303cc9e64600c000c0660c0f7800,0x880a88032012258c48052062c08a5801c02c00c03c04c05c06e076006d063201020a64a61c0b1b149118242b5cf644a192e0620d67105484b0015b04578da4039cd7c0c51482b8b16f708269140d001407),
(0xe047047f0a6025418630183c000664eac00000,0x9460d7b98b51d2831065104005004824ca307b5cc5a8e849885188200280141465183dcd62d4941cc520c4100140060c328c1ed7316a3a1262146208009e00e039460e7b58b524e831464104004f00681ca307b9ac5a928398a41882002780320d8718818918312e18418d10e0ed18510d18e10400a4045050054ad08e16a1481e31e71e900258f0cc16100c62b001810c11c00e20d8938d1179010900c568d817888749e2b6494f40e010154612067690017acc23b5237002e22d06509a93a2302c96d4a9823148d08dca900c02b46243d840bc06704495b06d4a24c5c48772a0130885038726a9ee6acc080a4c09483518111498106230e),
(0xe807047f0a6025418630183c000664eac00000,0x25183dae62d47424c428c410013801c0728c1cf6b16a49d0628c8208009c00d039460f7358b5250731483104004e00641b4c3103ce31221a30821c30e20830625c31a3d220a1da01ebcc31c3883c630a00c806814a9000499a00899c00ab1e2d4198018c4c003021823801c4184055184819da4005eb308ed48dc32aa203498711109638f022c11948e8496301ad8a005c45a0ca1352c49c688bc808486454405931223082620072539e52180c515d10886f7356604052604662a8048864c110aa880726204603280d),
(0xf041047f0a6025418630183c000664eac00000,0x79c7207a442860c03503d3a86104a861468412c13413c01978400d13801d704039011021025029884009031006043047003883930ed4bcae40e0991e0a8b16f1a112625a722dc5828a38988714801194c4505919004e6bc125b0468042a144c35964020444298121c5ca002208),
(0x181f0799303cf0c1e60600c000c0660c0f7800,0x43853c01900902162402903152c00e01600601e02602e043047003803798b26b95048223201020a64a61c0b1b149118242a92c900a37916600c880892e530ea481ec5a0a72194901507644c4798ad881305398f1900a12cf24858c581a419845484a67c5ae5492083160288298186d00130c),
(0x1e190799303cf0c1e60600c000c0660c0f7800,0x11c53c02101902900960403112c00e01600601e02602e04304700380362d520186d224a3201020a64a61c64021490c84b38c0449d0b7b04a180815244b41d8c581a419845485ae82de61003129060608299290b62c051053030dad3160e7ae4c04422035075c58470064404497298700130c),
(0x30610c070a6025418630183c080664eac00000,0x6847847b013413813c70401902902d01503502103901102500d03d009031006043047f83003803088a36994f2480c818af690e37482278da68964e00444714d16c860001a04),
(0xc4710790a6025418630181c000664eac00000,0x1ec0cf1a622d1e62011c622e00d56716904e00e6230024810a122f22422504f0035e100f40c406401810c11c00e00d323c1915b94f4222c4b4e4838b230820915e468d4112d4e04092798261100372a4f2ac22780d06c94e001f06),
(0x181e1e180f30f0cf864600c000c0660c0f7800,0x11c01161451442402102960451c03112c00e01600601e02602e03703b0036836c1d193d06388ac581e419845485cd7c43091cc2298b1941ea6a40e1808a3a17160524180e9506426206402c415492860c040a9225a0ec00c8141d706284d741e8146463848359c415212c035d08890f9142700150c),
(0xf04110790a6025418630183c080664eac00000,0x79c00d0116a003d7a402d0394100150191382b439441413c438035684704784884009031006043047003803105703354f881c20a9a32c0cb88170545091482e3aa2b81d22904684c8e3445e464147924688bcac829124b8eb2359181483328520b2207b9a658a41640020c5442c00b90c228a8a380172208305b9f102a4d001d0c),
(0xe0320670a6025418630183c080644eac00000,0x128c1cf6b16a49d0628c820800a2090499460f7358b5250731483104005102828bce39030c3d805c05e3843c400481481680c80881c81880681e81280a81a802821823fc1801c41c1277a163731529310e2b60621e26134af0c4727004e305ed92c9100cc28808f64825021a05),
(0x421320670a6025418630183c080644eac00000,0x9460f7358b5250731483104005204824b9031c30c3ce3d805e3843c400481481680c80881c81880681e81280a81a802821823fc1801c41b24323e0571a293c1235a9917a246115a40c5d2180223380f22e436984f1b831249a0011a05),
(0x505120670a6025418630183c080664eac00000,0x11941cf6b16a49d0628c820800a40820b8ca0f7358b5250731483104005100701bd809c09e3823c200c81481680a81a80e80881c81280681e804818803021823fc1801c41c1278b24a7ad033c123429f262e21119c0791721b441695c68924f0044f1b4112c966021805),
(0x2381061f01980553018e190c3c060182095000,0x36897097806205203201a01207206a04a04205a00a07a08608ff0600710690808713e4a40ce60310b1c1a22990b040e26ba457b22b23a002c9462c16d3c40c92170299f13b91261142705317c860001407)]

set_option maxRecDepth 9999 in
private def d18_6 : Ds := [
(0x3079061f01980553018e190c3c060182011000,0x128c1ee6b16a4a0e6290620800a80e3019460f7358b52507314831040053011c09962dc2d820439a20a3d22022ca0902c419c3c82d421208c34e1d601281ab5e006a5035031625a21e11c3903c23ca01c81eace3d611e008821823801c01a0053056d111e75a0222822693cee7a54d0459241022482281ac923b586714927c0606b0af3124e80c062b6003b1721a0224c40752e4341d0b880504c8c1022909),
(0x4885042b08a82151e032188c0001e60c055000,0x11a08c00a80c81281480681881080480880e81c81681a80281e821823fc1801c018da1044a26124f4bd1003a4b8b0e66920074971608823a14180dd201dd042de201249001605),
(0x5111042b08a82151e032188c0001e60c055000,0x11a08c00a80c81281480681881080480880e81c81681a80281e821823fc1801c01ad277464033d504be0859e40645c811c835402e901a6811629019174561788e583552001605),
(0x115010a83c0190c11800183c30d8628a0319b3,0x4c04c47945408246b038c68c3b06a07987281bc2c481088c7144188a43388283408b454400700b003083f8348d40930ad898820c1cd444f25bc22439b03c64b7a92030cb09122c089e78222b935c20c1cd8a0f27ac226ade88ba478082d3c2287496f001d08),
(0xe301061f01980553018e190c3c060182095000,0x128c1ee6b16a4a0e6290620800aa0238158860c03158463483840889001d59c5a80ac2841b04041946900bc00d68c02571812c03500549c0390090210430470038830250d09dc3788a64016d38a0e4940a1382433d634ace6289100c5c059ca60a2028bc0b418453c82e80122010e1749481ace50991114a00510417262f1c80a005e2495cb1908050dcc0b44f494d06acf2032287b98d5020992c88594263bc5280144089e98b872018eb801116c845012110),
(0x2807059f08a82151e032188c0001e60c055000,0xd18a2823002a03204a05201a06204201202203a07205a06a00a07a08608ff0600710714bdc581cc89322e4a0d2790f060c2069c8f915023496e2a4516aa0441d401443270d91795c919a4883d3161d100164e001707),
(0x3019059f08a82151e032188c0001e60c055000,0xf40a28a3006204a04205201a01202203a07205a06a00a07a08608ff060071064101a81ba46384c92ae500394c8c52f7160831e4b8ad30549e571ccb8a4cf72a453c0ee4022f22c5249c41428111c964001507),
(0x11190c8708a82151e032188c0001e60c055000,0xa30a4812803202a04a01a04206205315001202203a07205a06a00a07a08608ff0600710697b991920a03c190721a448de6945674864e2bc4a2b5ec8c8061860e7a62c81dab44a2b0bc472b9aa904475207122e40001807),
(0x15190c8708a82151e022188c0001e60c055000,0x3963d62dc2de00cb9031c31e3d034634824e4424442541461880ce4103dc39e10e3423442da3c63880ca10c21201280480680e81c81a80881e802810818816814821823801c01ae4929e260a9cf916111bcc14b1ac8390d2246f349ee91d898817040c207a90d9148734a30134a44adc4101aa1ba4638447005045c94e195b258df101a018bd6d4c83029dc8381ca23e4908a0c78dc8291a990189714c86bd4b002f0d),
(0x30190c8708a82151e032188c0001e60c055000,0x4d0ee04600540640940a40340c40840240440740e40b40d40140f410c11fe0c00e20da490986180307320e434891bcd28ace90c9c5789513a02e7a9624c92f745885c8e0808275107142e40001706),
(0x1c81228901980553018c190c2c060182095000,0x4414e14f02416f00440140240340b40e40a40c40f40840940d407410c11fe0c00e00d4f2020c0ad32718ad430115c8675389003c4b92588845e291561339e44b5408b2417044450d303ca20001706),
(0x4c05228901980553018e190c3c060182095000,0x25c04825e01281880a80e80680280481081c81e81681a821823fc1801c0194c70486862e2d31d008b4435c8ae51200789724b0890bc408ba43518a8880f01c96d001405),
(0x1c81238101980553018c190c2c060182095000,0x14e14f02404416f00440140240340b40e40a40c40f40840940d407410c11fe0c00e00ca63ac724400d618a3901b044587508834820793828580450ba4679de44b5408b2417044450d303ca20001706),
(0x4c05238101980553018e190c3c060182095000,0x25c25e00e81c81e81281681880880280680481081a821823fc1801c0198e8045a21ae4541c251022692564509c14c1f2180890bc408ba43518a3881b044987001305),
(0x781201f08a82151e032188c0001e60c055000,0x750f02500840140440c40540640b40e40f40940d410c11fe0c00e20d722bd4989c2683882045a861e467b62b195c09302410c275450d901e58b02d8024b199d1591b004982001306),
(0x2807111908a82151e032188c0001e60c055000,0x87023074802a03204a01a04206205305001202203a07205a06a00a07a08608ff060070062201a80ba4638e0b104cd3954e925f161dd2016085c04d384cf72a517250693c87831e93c40e9320b408e1520901ae40001807),
(0x4885280708a82151e032188c0001e60c055000,0x9460f7358b5250731483104005604884b463903da1de04a00a81281480681881080480880e81c81681a80281e821823fc1801c01c60848d922a88f3bd009246b0c1cf2c5816c00990d04504e390a3003d103b12304a2e011805),
(0x5111280708a82151e032188c0001e60c055000,0x465073dac5a928394c32044002b02220c8d04e04600540640940a40340c40840240440740e40b40d40140f410c11fe0c00e00d0f382091b0327464b2a541834e61840d391f22a04f49e00749915a0af1c40d92e0c088e1520911ae40011706),
(0x181e19e03cc0c0fe07c0000030d861830f7800,0x8bc8c011c22442c40450c01902962461c52c03100600e01601e02602e03703b00368320c10105524ade62c5c951e48034c58b5075492070167644a2485061900c105325416058d89508c12140b6144149cc3418b1521a0924ee001708)]

set_option maxRecDepth 9999 in
private def d18_7 : Ds := [
(0x1987181f303ccf079800000030d861830f7800,0x4a307b9ac5a928398a41882002b8078662d00e40440a58914b00c40180380580780980b810c11c00e00d8b28247489464082068c8891d8e20d6e1054d4b0041a5cb0a851600c553d8b89e09008201b16d938e402c6c4a846090ab0258628d0451c0b6144149cc3418af8254891c1101110a),
(0x2289e30101980553018e190c3c060182095000,0x1e51c62281eb16f02404b00740440c40a40640340240e40d40940840b40140f410c11fe0c00e20dca0098b2452f318e058ca8809ac314e090d6c441a453c2e044526244b8c10651c2e9288e13c110c989001a06),
(0x2381e30101980553018e190c3c060182095000,0x1107187ac5bc1b401d01103102901900d00903903502502102d00503d043047f830038837b980911495c5b05c4c1130e5549447b82988992018e058ca8809ac0aca8849e2044e629c121ad888354c8916f8007271142705317c860001808),
(0x181e19e03cc0cc3e61c0000030d861830f7800,0x9460f7358b5250731483104005800f0cc6042245e014916008bce004b1230629601880300700b00f01301701b81d801b41b9b04ca23311ea80c8093d414b8462822c3a64a5a0837c802731b00906982c2a135801046f59c888300450e504adac0394928d8b711a600c907a9c09092d011609),
(0x1e191987303ccf079800000030d861830f7800,0xe6ca2f831683a926288241800b001e19749b183d8b5250731483104005800cc3c2517b9ac5a928398a41882002b80607e0d00640840240a40440c40180380580780980b810c11c00e00c0b1b12a118242906972c2a1418071060935424c02a495cc5c06f3008303989149ab518a07b10a92567104ed58d048b00110167412436b00b6144149cc3414c77b1285456041c0f104b1331a8381a6286225bc41039072446b6816963cc34114503110e),
(0xc10322291541830260181a0c3c140040cc41b0,0x4461103161dc2dc19e31e2084083963583cc2d824800480880c80e81481681881a81280a80681c81080281e821823fc1801c01996864a0588027105c97aa4d5c0020bdae549268006d231317940a910697355279e20002205),
(0x419807980c3c3301f8187f0f80000060cf7800,0xe08f70468f3887805316828114808b108a88e3801c00c02c03c04c05e066006b069015508a047304c5045cf4ad4883d8b336128a1c520c0e088f2425a208e2e6aa092018b799b03c8ae898af89d2b5410020c02429d209d2801ca41bd267298b7a225748f0319e559d119400c00160b),
(0x1199061f23303cc1879983f000000060cf7800,0x1c81680c804818a9e01e814c527c180300700b00f013021823801c41b61232dc77a1910880372d3253d820816a23e4e48d07024c51c88d518ad048ef53a087b960814460c5aa480a209e261bcc57c0078a1c9698af6a9303ba20299e083927545a62b60e79e48044830204a648e14812a198a2391e800130d),
(0x3b8079802c3030c00781823000c061f3ef7800,0x44a3c22867c1aa23d62d239826031441e45c3a200300700b00f8118019c19060831229456a104115b8921b1e3200496424152c41045837c9cb2106082c499298141dae519925a4a019229508a1640a66bd28049ca384027422c2ac8f001409),
(0x8607061f23303cc1879983f000000060cf7800,0xb78b18012458c08042c38861f0600c01c02c03c04c08608e007106902866284e47a083030223c90a590605a0e18894c20cec485028a8062b60743e4e04464029623c92c0a0e5331aa82411315b17b8f2402053990e6aa29040cd2c5ee448e08460d6190e92ca700120b),
(0x82e101e7203c03f07999833c30d06183000000,0x128c1ee6b16a4a0e6290620800b2085615bc0118a00210392300098a860c0313b003d01901d00600e01604304700388331402510e3424220b2274124302c41620a0899643c1aa70e2963c921050c28ce4598003bd0d715864ac22030c43c905185820216470e27835517b86b226426062758e44020221822c2a0c45906a900d014525536095b860245e0290cd505e21a549011cd340af190606882a8a4cc011510),
(0x8387019f20f00fc0679e03f003c18000031800,0x18d16f1eb00640f4cc0084094c912518118504c002401803805807810c11c00e00e0d538b24b1e6888203906f925681918091968144a83808a308a148cc54c94d444e0841aa8bdc55993220d8092cc22c42209d69791c340040091cb40cef620e0218a29052341ca9184c25100419d8209965400aa499cd444e0814cd0458922a0300160e),
(0x419807980c3cf301f80664cc80000060cf7800,0x8a042248022052012a09f0600c01c02c03c04c05e066006b07062e3269845784c58adf04c9406453002cc2505852c5860a6007ad4b6452530a4182a30634cf1002b2b1715342691602001107),
(0x8607119923303cc1879983f000000060cf7800,0xc5ca307b9aa4a0e6290620800b4086078ac5bc89402d00901903102903d82488cf8300600e01601e026043047003803524051051038de1110125a5ca1b0c568247729f1404407914b9386920cec485028a8062b5274414f8808302d070c44a60c806290192d27314087353153ce62b62f71e480400950cc511c8f410604094c91c2901150c),
(0x41fc01f2940f0010780783320198668cc6000,0x28c00c95c004808bcc28e1dc1ca3d23d63da014c5c01c81ec5e01afc1803007021823801c418c8e79c1258901315326b05008223201cb40a4179c032290b0b04f3882f724c428e401900a42c520bcf0615288a9663b46073ce80ac446844053889915e3325a0815ea0c59169cab839324322d5a4ec796488192a040a26864c00190d),
(0xb500ab014ce0311e01e130301986680000a0,0x261ed1ae14f00840140e40940340a40d40b40240440740f410c11fe0c00e00e2f6a6506190b73e306992b9314e83d6a6c489921841b8ef01572320ca1102580e490422c425eb7494d001506),
(0xc1500ab014ce0311e01e130301986680000a0,0x29e00c81c81280a80280680e80480881481681e821823fc1801c01be08935844b9713ae480b4801898c7c1694480a8b40443ca3599477106e3bc055c8c883d2c74548919a323d6e028f2320c508c4a8924901942204b01c920001209),
(0x599807980c3c3301f8181f0380000060cf7800,0x25183dcd62d4941cc520c410016808332033008a18d8802228008a052012073f0600c01c02c03c04c05e066006b06533c124415159c220448a6ca034ad8f71d101b4b22990f5257161c05301107a98989ce81c8046296e4a0e51a92c22cc020c0d41c2c125c57980b3c1d1620c57c10c04a275b8836a180904eb01140b),
(0x82e181e1203c03f07999833c30d06183000000,0x1150b78012e5097076003203a00c01c02c08608e00700662812838e4a0bcc50a50723c62020e013966095ec6c22e2298958e420a18519c8b30211634445c9c11882c4422091c8b204626b0d12820110c116110682c416448344960809815920091c71000f0b)]

set_option maxRecDepth 9999 in
private def d18_8 : Ds := [
(0x467801f8033ccc0678007b0c30f87000031800,0x4583623e2020bd62e00228108a019c1962ca38238a09c00480300700b00f013815801a41a546731e480cb241c0b2985209188380c41ae4c09422044e86ca045a0e3598a260480104117351259201101041c64b69c413b57124068014c49010a5a46720cce41d4149408395630984c20065311ee428e04b88369940908a900180d),
(0x419e007e0cccc3061e181ac30319861c200000,0x298305c000932802501900600e01601f023003383089c720d5268106281641a651130c50ad49244620044e520e09248d1054e28d246980d7282740249808e873d4d24862809c16906a4240741dd020d4c685e8385ea71203134e873c446ca011844e228e090da8000e0c),
(0x856182e1203c03f07999833c10d06183000000,0xe4805ae5086046002201203a04206203200c01c02c08608e007006628547411e3101070bd8b338a2018a04254191c6f1050c28ce45980c08a2858dc4040416450b248608044c8906b91c100896088d043c184181a20a60a2b21162c816c9c31460c6888b9382300120b),
(0x1a1858182cc03307818600f033180070e319b0,0x83c5440117845bc23c74488478c33048c6387c061489400600e01601f0230033831040e84572629e53351180e4401d07699c384a2f21d0d79a2490cb0315b020e2941c04195c9621673008369dcf348a041d0d240ce93e25001608),
(0x181980866900d0f02078678c03cfe70000c6000,0x8c1c3a045a3622c61162ca00491e196010bc63ca19e00c80300700b00f013815801a4194c08bda1908ec31407089f26c5095418393d6d238a6035713c9e260827590667150041c03089f2814800984c59dc82c42202c642ca2771d0078c85934304a9d08b08d1ae441ba020a8e958083839075052f0254c82dcd23e2300180d),
(0x15600a198840c4f009987990f33d800102c6000,0x3182c01122449401902548c00600e01601f02300338332df2015103c544185a972187100313bc4520068320f122de190ccd3142b4c10a388020953119890380a6889680482f39d1111066915e1000f08),
(0x15302a98f0103c0e1b661330cc10208000130,0x30c5246a87ac6345bc78821c03d0090bc03901501101d40800502101900d025043047f8300380333d8d0960490809019050a8e360841730e99160801c09129055846e609e5306498c00750d2b049d122022418e08164e4a4472a031349c0001a08),
(0x15500ab8f0103c0e1b661330cc182080000a0,0x7884985246a87ac5bc02503103d3240bc01500d00501d009011019021043047f830038030a58e2824789840199ea20565434e8511c0908695bcad610d1148600a4a730a289300f3088104072615e51848088a4d3244831c302c9c0001808),
(0x65100ab8f0103c0e1b6613304c086080001a0,0x818820f58a7017881092860852044033054843807a71047861001a02a00a03a03202204a08608ff060070066280247b24968d07024647484b5008a4346979ccb795ac19a418900d1bd6604552290cc788a08264d094414bd9231e20001d07),
(0x811302a98d0103c0e1b661330cc10608000130,0x40829241c04e2de10e01a9483d62543c400c90c00880280a81280681081e821823fc1801c018c0a4348979ccb38122520ab08dc62a640145e3604ea5b8609262442c887a8126c0e33a8695824e89105124c00c9f13b0c17958292490030467a4b20c220001909),
(0xab0c0788f01c367818790c30060182031000,0x4a307b9ac5a928398a41882002e000d465183dcd62d4941cc520c410016c002aa40880841064002261804a848810a2801214083063907852054012001a03a02a05205a00a08608ff060070063235c1040b24a9227b4e188e48009216c9408bc642354e4c47000a470216979446604ef425608064c1348a100710c9c9021d07),
(0x2a90c0788f01c367818790c30040182031800,0x46507b9ac5a927414c32082002e00054d280c314620d00646100360f1450a400940740a40b402405401810c11fe0c00e00c64734a0826465106a938a2804063bd09582019304a234401c43272483495a093a02505e25a411449a7011606),
(0x42b0b818e3007379806780f108066000c4000,0x10e09000c88c1920d20048089442480500ce01a8148029c800680a81081280e821823fc1801c01882f694f01c8c069c480822493c641b9aa448304810449d408864e18483120106c947001a05),
(0x14290b818ec0c4c78185003012018060c319b0,0x4a307b9ac5a928398a41882002e80814e128b9ed3150708c495118b00170002a708c9cf694c7408890a86c5800b60013384a2f73507314615104962c005c00069c2327b9a7414c4128690b16002d80032e11939ed298e84904150d8b00170000e708c9ee69d053112a1882c5800b80005b61081089039851881889852003903d01101903503100d02901502502d01d021006043047f83003803334ae2481141e0c02cea4bca3105404a18b70ca2091a641472046073910b28e2c9340530d4704132220832b1a083e46399074b4b174880071b08),
(0x202b0b818e30c4379004600c10c0660c0f5000,0x11941ee6b16a4a0e2094c32000ba0141520461c5206285301a452c80800910c1a84b001181003519c0a058818800500d01501d02502102d043047f8300380353886182258212d104603c8907a06d2040880a4e3b1e2304112c0eb089a401e0393d04424ee1c5b2501a3208088064e388e85b4117c881011f08),
(0x20a90b818e30c4379004600c10c066080f5800,0x10e014c4245e314258008a9624801cac20860048c201081680680a81280300e821823fc1801c018c0748485531a81058459e2883c0b600ea2be42325a3208088064e3844b43c116c987001a05),
(0x1107809868fc0c0f1879e033000201183031800,0x260a80d88b1803201208a428b3805a04206a00c01c02c03c04e057f060069063204af62a09102283892a0496e098ae3a54d90208001503),
(0x4c188c18840d03008781f9030cc607ffe00000,0x21e32041a21225429a11226245e2dc2462ca19600cc0a1a000300700b00f8118019c19d0a6a58b8bdd218164628c92bdc7429a962e0f744ec6ba285256f808203460490d2520c02538d22ad241804a7192558507635ca84a295a0ec545a993a0f001709),
(0x2f8057c0500c31818a7ab31316018c044000,0x20a20720910d00740f40d40e406404402401810c11fe0c00e20d8d71630020cb928cc794110c9c8328a01058f7490938d61049f0111644b8e08b64f199886a811749e522ced4822e93c6a419e51442c9012723c62885720044f201261c94700110a)]

set_option maxRecDepth 9999 in
private def d18_9 : Ds := [
(0xc0e300e299d5871302c0060600c0b00183fc0,0x20720920a06918d17000862c22d12114b1b1003401802804c05c00c80c230092b34988690b1830ef525d24810b0b6027c4642c22b4b9a793c411a98059a4d390b1641cd549e7001306),
(0xaf005f061c60714fab389858030c02100000,0x7ac0310358a48288ac8a082082489881c01501d03903d00d00600a043047003803080c438da56244101ca61b48c489ae79e303240c91d661b412489e1731e4844082b64f638b1801446c8430ace051a45480a460c2e13d0a7b5c68440b3b247019a31382f4acc938062705b2591050086e0b24a010aa0a1837b84032d2f389c30b4430910031649504432a00754924001610),
(0x180b80606300c5335618982c00c1803880c01f8,0x7440155c011411c0450190215247a88304a862c4bc64000900600f0130031835a5a589862248020812c89a4542c647412d3958f5906f540e96364e4acad09a512080c51dc241223900837aa0e4b24d38c905bcac4c8ed001508),
(0x14f0c0f29e1598133ac3860600c0800003b80,0x128c1ee6b16a4a0e6290411800bc0029381c8248a489c2a483c0290193843108bc83802119c1a402d59048401500d00600a012043047003803100e3205487192522a263ae120300b091e8534a2490b0898ed525922b4888c0125b125811a762249344430b8067aa48384620256779a48011b08),
(0x1590c0f2e615e010fa338181800e066100000,0x9460f7358b5250731483104005f00151ad208820a08c40e01a80490241e41c18200880c814816810803006821823fc1801c4190ac721501c9203bd62302418b46a104a3044925b82f11c6089a4e5882b51871248e0011705),
(0x5330a3c0207d06730c33000781e0e0e6180000,0x3a04223502480189500cc0c801a9d01c201280680300500900d011015817801a81b8a48254c9010b399f14a9b20216308a0c04492694a47410c585490148e4a96c90208001605),
(0xc00f0c0f2e615e010fa338181800e0e6180000,0xc6854074033032070804a01a00c01402403404408608e007006b31c2f0244868d064c16d29c80888237816e349474c608615aa3488110c073116a93da73440b8224f4b085881504c9c8001107),
(0x82b0781390d68c0b98de1200c0000630001a0,0xe61050c8029123006408407410c2606600a40940140340b405411fe0c00e00c253380991e03138462a4f20c220325e42822893868190af02d32698c50880991e03724c838cb10c880001506),
(0x781c261390d68c0b98de1300c0000630001b0,0x25183dcd62d4941cc520c41001800105673003244864100801301801c60882803a00c05202c04a08608ff06007106534a28205e248cce2880989e4f0844c800f1549cb011403),
(0x7c0ebc70071c1f80e04e05c070000000073b80,0x12400640952100340b46a0ca00180280480580780880a80cc0dc00d80ce944405812413396d5086f032412bcc46362a0496110da07494c82deb6a8c5601d222d4c70c4d03e41001306),
(0x55902a7e02840521826030014d5826b0360a0,0x296848ac6a003569c03171471c8b08bc8b88b403904304700380348991005c7934b1284ec4adcf909447310d30e50001cc2b5263914222a0860dc0934c509e2013d925a4c3811e86024a5a07023ccd0494b30d4f2020b931062220052d921b922895ac382417358e800911c84a00120c),
(0x55902a7302980521806030014d5826b0360a0,0xc50f68e50f70e21068e48c68b4107116905917005a06206a07207a08608e007006f6354b824c088d4483106901ae18d4d790103498809cb10256d909e20a6202b5723b0254b0e08ae4f11068698106496a5120668dc0921870a6202b572788454b8208ae4c3a0c38014b7488f00160b),
(0x145902a7e02840521826030014d5826b0360a0,0x1060220e40e38e31170950d3916907006305907806a07208608e00700693c42e6940f908e18a56568052788e5704116c96930c900218f929693c42e13c122b4e2885c9582456a8d01b88f0490c40cd00296d93c8a240cd1b81262049744056864c3a4470b811648ad00130b),
(0x95902a7302980521806030014d5826b0360a0,0x2bc6b068872c29883463458459c7b873c03d8a80430470038032845249d8f58229009a53a9ec704c482d437024860447880b26356929d217022b93c4830e0052dd223d4d831038824f23d5070d11049a6001108),
(0x145908a7302980521806030014d5826b0360a0,0xe50f18d38118220c29140d10f70679048e58c68b6107006ad7808608e00700622ac2e3b1320454f6b1100192e1a8c380112731e430c0c428b05bc8509d690459278864619aa5a2408144b880324b9871a8900218f934c111d6904592696087b86a8924d33d31694f0049c100150b),
(0x251908a7302980521806030014d5826b0360a0,0x1048d38d78c28950e51130118b60f29178f7116107005a06206a07207a08608e007006a7b588800c970c450ad2763a5101cb14ac4f0482e396227a560905c1395e2049b15a4ca03c832c1cc40d4d8010c3488f895cf11cc192d2620e00431d25a9045386082e4d324b10b8ec0484f00170b),
(0xa50908a7302980521806030014d5826b0360a0,0xb18b70f08f29048d10d38d60063120e7807313005a08608e007006a7b588800c970d446b10349850019501b9ec0112829d21709eb90221600465b629194e202d21245cd284474acad64811311d00222392d4511e204ad927046a83c8d3024c4189062151049c300120b),
(0x14591227e02840521826030014d5826b0360a0,0x22e18d1c504b1c71c622820e1c822d1640821a714912f00c5a820d00d40e410c11c00e00d278b4a1901cf12d107907101e46095208bd8b148e2096204c9ab61c490c4056ba4c39c258804f6c9691a0d0011ed92d50439a6244679288a6a18081a4e189272b411649c100180a),
(0x25191227e02840521826030014d5826b0360a0,0x190b45887a471471822c72011083483853c8b003103503904304700380350d066bc8c9400129e204c98b788022b0e1235cb4a07023ccd0494b29c095bdd1120254c42e13c123b0c822d4083e4e19d25704116c9e21a0d0011ed92d450c44f3b0124ac8a6a18081a4e1a44c8802e3c9a500140c),
(0xa5091827302980521806030014d5826b0360a0,0x1ee0cf1a71c41ac1a200752a22416722600b56806120916300e56e12e00f410c11c00e00cc45b1008aa4e1a1f069947049c30952c3824b8bc4440e00349cd5a8224c40762e4d2a06623e0b6824a288295822e930e3521a604192790c47400888e4b51d2e880b00c9e200180a)]

set_option maxRecDepth 9999 in
private def d18_10 : Ds := [
(0x65111227e02840521826030014d5826b0360a0,0x3ab10458950220a78d38e38d08e2911913006208608e00700634016a2060f698c80296f740851990a8006e5c88f50d0d3020c93c8511e204c98b704223c4099316d284a78804f6496930e0f2222092d44539a60407243122095a08ba4c38ccb80111549e400110b),
(0x54513207e02840521826030014d5826b0360a0,0x55a704422d1c814f12a00d48b12f22300e5c5183185010c11c00e00d447310690db00380c224463a8ad0398a124c7215a450ccd041d2431037c0068924b51cb15a430049e21242d2822e91d8a312001b9f2620e58bc418024b48d0b800d1549e400130a),
(0x1c050202e430d3036000a62b01316018c074183,0x12bc638a1161983d42e23d240e4143220962d819a003805801841fc1818f814cb425ca48e2d59c449040a430402c9a1344aa608089342689c6b4882468251105a55446c92501134f14a17250e220b1a8596475044d5162964868001309),
(0x76017015e02840521826030014d5826b0360a0,0xc08e29049050c28660870258978458168032a78e30c18d38e4008608e00700667a172800a3544c32296893d91008a70b93162e408ac680c087349e13892b2c9ed88140719ac78d092190a23c725ba0030df102204929672ae000c53213ce17c40580a495a0cb800715488f00150b),
(0x74117205e02840521826030014d5826b0360a0,0x35045208830619c40e25444c29e11630c342390021823801c01986452d0c7c8107c4e1441232c9633416a4441279144321808364371c314acb200a0f199f00222492d413ae202c132788a18bc478024b499105a871049e4001109),
(0x923084b610423121624c3001210ec01823180,0x2dc45e2142c401a80880481281881080280a80681480c81681c81e821823fc1801c01a0605a84e911e18458993944688f08a54e6484f3b5e44146081a4e58c4f52d110c9c0001705),
(0x8521084b610423121624c3001210ec01823180,0x1e906a1cd1cc00440940240840140540340a40640b40e40f410c11fe0c00e00d8d4ba50008ea8c9cd824e22219179105182069396208d88045b25a9027a9638064e02c83321f12c9c0001506),
(0x84bc90d610423121624c3001210ec01823180,0x850e6032102002204a06a04200a02a01a05203205a07207a08608ff06007106d94547820222b16f20c0830a4573c8828c11349cb49c859440d33a042bd2b044f2418a43a5668be120090f52c110c9c3001507),
(0x84bc91d610423121624c3001210ec01823080,0x4a307b9ac5a928398a418820030821484cf10110a1e51e600740d40340440840940540140640a40240b40e40f410c11fe0c00e20dc47c8684ae20125876ca00538d169d89940057062a408126bca38856478c0830a4573c8828c113484b011806),
(0x6015600bb8001507800198cc3c140060cc60a0,0x2f1e304f22a04908f00540a40840c40640740240440d40e40940340140f410c11fe0c00e00cc5945070bd6d808a6049eb4b601081e93086b534a962870880e45c8c22ada183a4f004465bc0e4c9a543ce5945a600e0513d260c970680677a5009322d210687b00d4c9c700190a),
(0x8215600bb8001507800198cc3c140060cc60a0,0xf0806305115034846847037803a03205a05202a04201202206a07204a01a00a07a08608ff060070062285267820b6c9077c8a61c480804465bc0e4c9a5181e94102c5b4e83b64628e047c4833b1a89392f018455b430749e019d0c7922993404181ee41e49634a27a4c192e0d0182d714125c5e2001b0b),
(0xa015600bb8001507800198cc3c140060cc60a0,0xbc8281241bc01502902103101901d00901103503902500d00503d043047f83003803181e94102c5b4e743d8530e24040c22ada183a4f0040f498435a9a5021af60cc42b8e71a18f249316812c50e1101c8b904465bc0e4c9a51040969572519e533cf283620120e47a5039320d010687b00d4c9c700170c),
(0xa015a00bb8001507800198cc3c140060cc60a0,0x15011c01480a81080e80c80480881a81c81280680281e821823fc1801c01810d7b066215c7104ab6992e93c061156d0c9d07806c0214b244e974a08714cc590f138d0c792498b40962870880e45c883039e8649476882b019aa7a5c53810f190a9335820996f2b932680833b5807ba49408256ac0f7492600140d),
(0x186601186833003307999e0fc30f870000001b0,0x25183dcd62d4941cc520c410018848333028870072c7805a08ae38e58c70d60b0848804311800c01c02c03c04e056006906020d0d718e584464038e8849a689c08718b12302308807315928bd0a4c1ee69a451ad2a83c856c963300e8198b1838241b8045b4ea44604181a62b95144083834ca049c549203518ad9380901160b),
(0x91998587c0c02c34660198f30f1f80000001b0,0x4a307b9ac5a928398a41882003182560549945f062dcd41cc5104830018812332a926307b9ac5a0e6290620800c4085878248ac01901102103102500902d02903d00e00601601e04304700380300502628a931de2081af516463a483039ec2c8c7588206a0aa924e620c0e4159259cc03a144185822bc41535074962f00d8022567821ee3a004299f26086f6016822a4938cc5034831402870c80615c883ccb2006c315687b8e019dcf61965411072bc4122866020e379424130c0031310),
(0x95818587c0c02c34660198f30f1f80000001b0,0x960032a68013118b5007a478062f1802204200c01c02c03c08608e00710632324b7222704022019472c9af400e81882c31145010ee78ccb2a18a781280b24b38907004c57c94410440498af8a8ed315c08b46224023201857220f32c6472cd004985891c3814cc92c1100140b),
(0x186601186833033307999e0fc303810000001b0,0x36200cac2122358008c562dc0a2004818c4244601082280300700b00f013815801a419003820ee2b6263a011104927158740224186423392a83c856c963329307c8cd12c85702245b4f043064181a62b9313c0417acca0498548c9069940938a9001709),
(0x194800b60c2c0303606099a030f0181efc08400,0x8344bc7840293ac5a47ac62000983803d04100600e01701b0032833162e4a0921ada530a321a56d090830ae0f330a2014d17106d9204b1052d7a8d02c80208d3079945200a68890d2486e48e24015c1408cb3156e4a08d1ca31105242824d198c5889c44c82b194d12344b9392100120c),
(0x801f6521ca40160610061b0c10d061830f7800,0xc70b6074876802201205a042052e58e6116806a07317002bf0600c01c08608e007006628147432295b6127ad2c0c44432920698a389188105e0910ed5c0620acee441af900647824c1283049a254acea8311210467736087900208d6d7410f200644b1aa839f200c0d21542605c90804d190ea43dc2081c322e487b4830a5cd829e200c047a922305ac00170f)]

set_option maxRecDepth 9999 in
private def d18_11 : Ds := [
(0x6521601fca40160610061b0c10d061830f7800,0x1481a81cadc1140128901da24e316008b523987c1803007021823801c4188206ad03910ee1918972a2d7c80c4bc1030ca48a80d3a1260a84f2b80d504886144320d2c6aa2e7c80110d6d03d1123967321e1808b101a0b3b2284964f104eb6a22e7c80b3bc10308a18a1f159d9012432345e961e0458e4600140d),
(0x4075406b8a40d40618041a0c08c6658f0000a0,0x4083cc35c4462d029c34620a34830c0148de3c615400c9123c830e15801895611e3da0d201280480880a80680281a81e821823801c01882072ccd921e520d4d601cf915220a16d015f271c8363d40336454844872c0d348e54c0e862db253e29835e839172546113ada8649ea4c0ed7a92264911002409),
(0xae1007f15c00f319e01f80f30d06183000000,0x72e68d7104104804314001315004a022640a28650a7805205a03200c01c02c08608e00710662852839163101f16a1d00a8526044079d03910cd314045a45219d475810e61a054b50702c466c9812b20e6a56f3c55220de090946744317b64c805424388353cc57062900c80139e5899411040d20cf1419e10090533d6d21cc501c814c9631350c3bc3012e2000190f),
(0x6015406b8a40d40618041a0c08c6658f0000a0,0x9c6bc68451c0b421401d02502102901903902d03100901101503500d00503d043047f830038837a5809116d3c063201c969a457aa4f1402b245a63c0e94322d929eb1050d581cf914e41818e53cc9696074a9ec449ab894c3090111498e001a08),
(0xd61007f15c00f319e01f80f10d06183000000,0x4c4e01880e8129d229e01680c81081480300700b021823801c418c8f049c24862a7c9a87302a14602081e740e442b4412bce823466018a33a922584803142a3a08b18805301020aa4b21c83019ca0c8af4810a5bdc56986c20c0f3055271446285283916310005219ca12c2348c80124af90546641a7745095be43011e9509812b841011af344a818c807082a8a4af001211),
(0xa00b406b8a40d40618041a0c08c6658f0001a0,0x22222410514518502716910a1cd0cf1e41e204508506900240440640940e40840b40a40740c40540d40340140f410c11fe0c00e20c602ac8643c2e635070484a7260181d2d5c942445e5700241a24251924629e38b6120112a634717c240825513a08b6364242e2129dd0018ae0190b1c48112d023ca20484b000230a),
(0xa015406b8a40d40618041a0c08c6658f0000a0,0x78489c73478c5a40bc21401903901d02903102102d02500901101503500d00503d043047f83003883285c83024b88c483816a486226b0414356073e453906c7a8066c8a9195ca3024c884830298d219e5725c5190266095101e096214f92db1001b08),
(0x6015600b8a40d40618041a0c08c6658f0000a0,0x4e28e0d23da35e08a10a00e81281081480c81c81681880480880a81a80680281e821823fc1801c019d3043171049ea41c0b524311358f4b01222da780ca232dc09220409060725a6915ea49d0a8440c6ae441818e53cc96961162967920af494c3090111498e001b09),
(0x804b600b8a40d40618041a0c08c6658f0001a0,0x128328c38f10f20760f6803204a07204205a05203a06202a06a01a00a07a08608ff0600700611016d3964643de9602445b4f01a9844ca03380b15a04794029016252298e1c4d0900a242dc189a12046083aa4b608a93890b6862f8481182d0c4894591c89531a38be120460c52ce44164900190b),
(0x8055600b8a40d40618041a0c08c6658f0000a0,0x4e4100d23da35e01288a10a00e81681881c80c81081480480880a81a80680281e821823fc1801c01a92d920e480c117a5809116d3c0693a1508818d5c84103d0d3496e384405b4e59190f3a22973560805462888174072580a232dc092204095c30901114946001b09),
(0xa015600b8a40d40618041a0c08c6658f0000a0,0x2051472272290cf20816904508500640e40740a40c40840b40940240440540d40340140f410c11fe0c00e00ce9645eb4494081d3043172045ea8c16c91caa32124181c969a457a9e9602445b4f0194265b811448621814c690cf2b92102d0f139a531ca232dc09220408cae5181264424001d0a),
(0x2a60066630f003f067981ac30319861c200000,0xcc0044ca006401803805807c08c00ce0c418a8837950701071608302a0e041e21191f254047445ec8064223a27805c81a88c7c464432017080741e30191f27059119c8f1400c4044189dea2486040a2140c8f92807000b0a),
(0xd610ae115c00f319e01f80f10d06183000000,0x4c1421e01280e808810a9e00c81480300700b021823801c0194c03a9219206b13c31434722020113640444d079c837a841815d100c8f8a9c1908105810a6b0ce29de20bd041c0ad880227c0836c9008bc70231c100a2a1bc8e0c40d50a0f83a241b04d505e41c041549c08c22f7086d9302400110d),
(0xa015a00b8a40d40618041a0c08c6658f0000a0,0x1872291cd0cf10904500640e40740a40c40b40840940240440540d40340140f410c11fe0c00e00c830392d348af54a275aa082852c018a122c6f7304b3a01148981828415bd00336453844872c0d348e52984e5a0112060e290623302a800a6208609060c7422852d2e61647001a0a),
(0x2a60066630f003f0678e1a033301861c200000,0x1e21c91cb18e01140b50912b00940440d40e40a59100640c401803805807c08c00ce0c223024a1bc8548c8b901872a20608804496321a8c028cd0605a222ce882dee2247190c048ad81708b08844f2201050ce1101e41a50a2c4510bc870494340c91808e09302800170a),
(0x11460801ec0c0303606081a33030787ffe00000,0x22c44442843803d045f836286c47b07348b853c74400901101900600e01601f0230033833a20b525cf636462a812805c26b083039eb2c8cc898a0141439058d20c065b832145862a9ac809c1900418bda922872020eb8c1cf6a59241d6c4bdca84641100a32364a8980113c6452d2689401325a38104a018a4830430a9c3200cb608a17b822024836bd4589805141430918d001810),
(0x14600a6000fc33361e081a03030187ffe00000,0x18510a12b14c04d08e00459017122920a050221051001803805807c08c00ce0c60209d0304ac88820494d19346a41da97454b941e83c5707a5926b9078322e52e4d7a0ee635eb54a30001506),
(0x7fc01f0ac017001f879b3c10d06183000000,0x22f0075ed00650e0ef12714800e5e91ca00240440f401803805810c11c00e00e4c53a0d22c698b62c83969429f2104055a072238f09214b699853c5eb0392d1442760c8033122915ea031ee48d6a69c841a92e619e5900413a1eb338b20002222de5198ee0808263ccb28dcd8c0ec4a1eb549b15ba087a98791060094ce93d42781c26ac871b022004cb40ce4715c0791ac1282b1900333142285c9001512)]

set_option maxRecDepth 9999 in
private def d18_12 : Ds := [
(0x40a9005f015c02b0c3b0389858030c02100000,0xb68b7886006270880803202a02206a04a01207ab0805205a07200c01a08608ff0600710620a1241c8d12804b0986089e4a4844a4007124965001803),
(0x15e00be000fc33361e081a03030181f3e00000,0x8e1ae15013116918a01062b20c002404411401803805807c08c00ce0c83032302c96271060598b19382c3a12b6bcae32a483b14e799a55c8410454d24870498a95882819d403158a20d013ac03200a20ae4c89860205d1334ab800228a9a3792091002d31609891474292c3356f914e85b1267a9d22a0ef52d8d325c500130e),
(0x28e014e181d8071302cc06066040806183fc0,0x22f1d02261ee16110600862a1e722c10106800346906b1a106d001802804c05c00c80c2200d476c92c3046a3ac464b24008c4601d0a925842c1cd5bd124c4a44b5c88464b7948b4c5ae7c910001706),
(0xacf053f015c02f0c3b0389858030c02100000,0x251831ed7188942cea28823001901180728c18f7352831167514411800c8083039460c73da941cab3288208c006404029ca307b1ae311283acaa1046003201300e5183d8e6a50621d6550823001900860728c1cc7b528394cb228411800c8040a39460f6b1c622d474950208c006401601ca3073d8d4a16a31c851046003200828e5183dcc6a50b51cc52082300190040a728c1ed7316a310e92a0411800c8013039460e7b58b52506390a208c006400851ca307b9ac5a928398a41046003200414dca1ab1c91c71ea1c80075aa1e808c0065cb00940b5e61851e90a70c412800356a0ac0ad1eb0ae16f001802810c11c00e00c885064578811180a12086c434ea0812830dc461c4d7b94c8ac80848205a8c3711a7104094186c23ce25a4c70820393c4102d461b48f3886241121518b2004094186e23ce25209208de2880ac734ef815208c841618a448ce8019699046f3c002105a6291633a8020b8e82ac6950041195403924b4082f3208b1a5400c2112),
(0x4c210683128414522a2079000b10438a021800,0x9460f7358b525073148310400660400ebc824c29e3c601081880680481e80e81a80880c80281281c80a816814821823fc1801c0195ec9012e1c1477408d5c9e8114c1101035b64a21dec4b4aa8ba470088f70e0d58232011805),
(0x801d0683128414522a207b000f10438a021800,0x8ca0f7358b5250731483104006602610ca307b9ac5a928398a4188200328045260d1ee22e0ef00840b40540c40340a40740640140940d40240440e40f410c11fe0c00e00d888a8cd900f0739ac7a15214220345b24412b0b1c6838a88924b6b0a41c0067ba495b511519d20060c021806),
(0x22530987128414522a207b000f10438a021800,0x4a307b9ac5a928398a4188200350380565183dcd62d4941cc520c41001a41254328c1ee6b16a4a0e6290620800d0058619460f7358b52507314831040067028b0a1828219c004b8820c05438a0de3dc008b9408601481ca4e40635e34400c818c1401aa9c01280e81e821823801c01b8026ac2a33d04190c08242f5c8ac7a4f0502256c88333820808a9590a68006e7c9697a9d00362990982081035b64a21d4c7400d8a64878caf80131348e4041f09),
(0x141902e149044150ca0b83c0048065030341a0,0x8347b85047887a07b088400902d03502501501101d01900d02902103103903d043047f830038039212f3b8622aa311410d93cee58450635ee0c568939406a4ec9110679920915cb2446c805a35088b44a0c5208e0bc6d9192f70c11548a4001a08),
(0x381102e149044150ca0b83c0048065030341a0,0x7b08b87887a050400902d03502501501101d01900d02902103103903d043047f8300380378d209190b2c48c8356e205e25494e2352681d920450a3c249138614418a7b83118a4c805a35088b4491183d43125c193d268806e44885001808),
(0x51610987128414522a207b000f10418a021800,0x46504988540deb3b98d504400340380563283dcd62d4941cc520c410019c044a6f38d48760868d78e20a70e78072d08d40150408e10468c3892852033013115803201242844847001a37802b05007a02204a00a03a06a08608e007006119011598e990883584a68a4520354c7a1d01264053d300322e19da111e205a89240cc42ad23905d003d4980191748ed022807),
(0x92a10987128414522a207b000f10438a021800,0x8ca09310a81bd67731aa08800690700ac6507b9ac5a928398a41882003480894c811a10891c21cf22a2231491a20cd1af00c5ee20a2031a40014095a608d14e00d40e4065ca00440246600f410c11c00e00c8333561809310354e220500be20521a0909c764424199c1014504ad61102233991223d89041477164d495e080ce66488b08a201a0d23914d744088064c10c86880301492b02210a),
(0x141903a149044150ca0b83c0048065030341a0,0x128c1ee6b16a4a0e6290620800d60d0115047887a07b051879800d01502500903502d01101d01903903d031029043047f83003803831a1228435ba420c5a83c00b914418ad05801b23b20472e4a1346f9212f3b8622aa2b79a001c592290c41a9e083a4b4b5c680151648e4011808),
(0x286103a149044150c20b83c0048065030341a0,0x1110f30e40f4002203a04a05a01202a06a03201a05204206207207a08608ff0600700728a86e405f03a54e49c868b512008326a0f002e257988090dc54c16c8b9ea8206291204538716bcd263c903307203a2b001707),
(0x381103a149044150ca0b83c0048065030341a0,0x7a07b050470851879801d03501101502502d01900d02902103103903d043047f83003803649e21c1c14117141c2950865748c47b86082a4b4992353c12744a4831a1228435ba488a5c57a8471c94e2352681d9200de6800916492b001808),
(0xe5065949044150ca0b83c0048065030141a0,0x25183dcd62d4941cc520c41001b01a022f10f4866800af60f70e7916802203a04a06a04206207207a01201a05203208608ff060071072115e782dc60a2487b869828458b22168d5022d12539a439a296480f1ac853452c90190135ee0c568939444b4113c986011907),
(0x8e1070949044150ca0b8380048065030341a0,0x18a20120400440d40240740b40640340a40840c40e40f410c11fe0c00e00d4e490e08b64830830694f10324b48de44480a3162d141875c40e904c47b86082a4b4b20d112217ae4e001406),
(0x1419070949044150ca0b83c0048065030341a0,0x28c39840200481681a81280a80e80880c80681481081881c81e821823fc1801c01c0517b5c562cf22ca3041cc25a4308b4c229dee0adf2415c21c12c899eb290704c640719a722a2984802835678b0b2706302ace17b4d21192f70c11548a4001609),
(0x2861070949044150c20b83c0048065030341a0,0x1e61cf2011c222700f40340940740640b40a40c40e40840540d410c11fe0c00e00e2c43d52111c1199e40496e2a603728e969a244480a8a12c19c8e0c8c47b86082a4b484503adb104985001606)]

set_option maxRecDepth 9999 in
private def d18_13 : Ds := [
(0x150b065949044150ca0b83c0048065030341a0,0x9460f7358b5250731483104007006882ca307b9ac5a928398a41882003783011651839eb63469414c722841001b8110cb28c1ee6b16a4a0e6290620800dc060c59460f71d055118d32d23104006d01422ca307b9ac5a928398a418820036800395e81ec0054075a60cb20e20f0cd10f1e21cc10e0a61c21c81cf0ce0c716600d40b58e00458f1e600640340a40840c40e40f410c11c00e00cf2721a24855182e4d8844429990589a131e0564410139113b0af6c8030a0cf6254b281c46a4c23b1ea809e5622215ba42804eb6a2256484582ce1782286bcc9290115c9c3141f1638ad5a24f024a43096870dc649c808b64f5188f70c115496906250e),
(0xc301070949044150ca0b83c0048065030341a0,0x42517b8e82a88c699691882003580e0454618e1411e21841ec2011e600240540740440b40940d40640340a40840c40e40f410c11fe0c00e00d462352091e23736302b16609c82809925c5c57b4316060a92c821b6115b4a131c921188f70c1054969011b06),
(0xd011070949044150ca0b83c0048065030341a0,0x3c421e3d02980c228c3cc44400480a80e80881681281a80c80681481081881c81e821823fc1801c01808352c266a4ac6484b73c246a211904e3441222a82258225621b038825041a76222b9195173530190e111cb0881686c866494808ae4a7988f70c1054969001b09),
(0x60c5065949044150ca0b83c0048065030141a0,0x128c1ee6b16a4a0e6290620800e20d1058ca0f7358b5250731483104006e00a85b48214002c4845200a94e35629a31031421c31c41e09014c41c21e31e20409820618a4543900c23cc3d039e012bd8304008816b0601881081c81e80480681480c821823801c01c98b09062535f113601721805bce1809682b62c3c94e01c8d4492c30e2c2224b4bc2a444617c950624b0121c13bdac2c9c603524148ef5202538d3050a200c04562cf14364c0ada32414288190105e86c56e93c69214115c906022f0d),
(0x6832253128414522a207b000f10438a021800,0x1e22231e422d0ce0ef00840b40540c40340a40740640140940d40240440e40f410c11fe0c00e20d624402770e209204b705506c4e074590349eb2b5057b2093b871049cf6aa320418411163880c274825001a06),
(0x26032253128414522a207b000f10438a021800,0x44c01280280a81681081880680c91c00e81c80481e80881a821823fc1801c419de54c183502328c1e510d8b748e712c3090d408a2112ade770a4c1c2227acee2c903001505),
(0xc045065949044150ca0b83c0048065030141a0,0x7907a48a432c7301845047b033400501501101d02502d03502103103903d00900d029019043047f830038835804c33c2469461848513ad0c6960262d126942e78612145a5620eb444233c989540ac885a35408b448cf014891496e199c06a48291dea001d08),
(0xc301065949044150ca0b83c0048065030341a0,0x8ca0f71d055118d32d23104006c01422c0e31c3c43083cc3d844400280a80e80881681281a80c80681481081881c81e821823fc1801c41844c82da83c811920ee2894f48606192404c4ab53e4c08dab4115088445045a76220b51880934674c5d01324b0b8af6c602095b1448ec590c353c1174969011a09),
(0x48712253128414522a207b000f10438a021800,0x128c1ee6b16a4a0e6290620800e4006837906186204308b409c33023c70829c88c72861c73c80c52450420878c7b80314a868802900502501d01979c03501100903903d0430470038035222d389804c0262012b2b64170c640142b7c92233d513b59000a495200d385d162c46201690ba4568d4f038e56c049631514a0ef036013c22c1bd0550a4111e2040db25aa2a63d10489b23a8513b43003e4801260c),
(0x49612253128414522a207b000f10418a021800,0x9460f7358b525073148310400730700ac251139a82a82c399641bd20034024a84480ef1c20e804e0ec18604d1e71251270a71011e508f0431c408202a1af22c00c40a40640940140740840d40540440240e40f410c11c00e00c085b82a2b4c713542901d1605e819de51412b046440182e1a44d2ac83482417acb1318a070c8c9212b439809154b6c0d13a9f21246c0c18f3c4099360553d513b59000a4902260a),
(0xd105065949044150ca0b83c0048065030341a0,0x4a307b9ac5a928398a41882003a83011632839eb63469414c722841001c4110cb1941ee6b16a4a0e6290620800e2060c59460f71d055118d32d23104007401422c6507b9ac5a928398a41882003800542e5183dcd62d4941cc520c41001d0001cae38940a6002a00a03ad31078818360730628c20a40850a08638b3006a05a022c50c18f3003201a05204206207207a08608e00700640286e305ec6a6020a1ac3b8ab90450434ec049659362b384c222a0b100ad0be0661da201d61740cc2c04142d87795b2781cc311031256e03d86221424b40f22d261158e1c04c0bd0d2add2501272182d40dd01058742dcd2c8037ad02204cc280c9391456bc6e4986f5116e2c4060394f49c6d29126538646bcf100cc9290115c94f0c0456ad113b24e024e4321a27a94649c808b643710ca1b8117c9a9062317),
(0x51612253128414522a207b000f10418a021800,0x211904c45b06229dc86a92f001cc1c02b0945ee6b16a4a0e6290620800ce009872908b40253b020861c6a06bc1385386884a872c73c2a430c7b438880c71002d03500d8ac02911c03901100903d01501d005021043047003803701ec134a831143226403456f095c80194d5c8a2644e3149e152d3018a2722e007c82a6bc4c045124b8640a5608964232c478803024903022608),
(0x71412253128414522a207b000f10438a021800,0x9460f7358b5250731483104007704046ca307b9ac5a928398a41882003b020074e81890ec14e0ef00848f1cf0821c21e300c60300e4c31cb1a204e0431e21271af12a1c500d40a5c414904700440f402407401410c11c00e00dc07b04d2a0c4529a043d819092e194808a4c75c9e119011598e9908712bd70488923a142049c76060d1949102567919e979e202a89260c612440b49e4612c47880302490302260a),
(0x801d2253128414522a207b000f10438a021800,0x4a307b9ac5a928398a41882003c8046265183dcd62d4941cc520c41001e002292f3913917002a04a05205a04202203a06200a03207207a01206a08608ff060071066200a14ba4b68e502bd6770991198805a42e915a33c82a5893088d0d62a20724d27a1888a8cd800f2721ca881b03484c021607),
(0x808d2253128414522a207b000f10438a021800,0x232831cd7ad4911c8530d01001e402293120e31150270f7095004a05205a04202203a06200a03207207a01206a08608ff06007106121a401c44d4ae47794504ad8a1b9113299202e0d311256c86e0062d62a20724d27a1a85440e09a42621ca881b03484c011807),
(0x2e1150b49044150ca0b83c0048065030341a0,0x128c1ee6b16a4a0e6290620800f60d0117988a07b07087b873c89000901501d01102d02503501900d02902103103903d043047f8300388378d6429a296480c8a9c14104d1c9810204f1c54b7322168d4222d12325e37124a2c006724e4041b27a9915208e0bc6d9188f70c1054969011a08)]

set_option maxRecDepth 9999 in
private def d18_14 : Ds := [
(0xe0152253128414522a207b000f10438a021800,0x212889cd4154161ccb20de9001a812543284526215037acee635411000f40808d8c249310a81bd67731aa088007302ca0c650139a82a82c399641bd2003981618630904c45b06229dc86a92f001cc0a2c31941ee6b16a4a0e6290620800e60496184a2f7358b5250731483104006a004c3ca307b9ac5a928398a41882003d001a0de50470086030e902b10602a0c80ef18700b4c300c4431cb1c50e20a70cc0055e312a06f0034ce0014094074065e700d40440240e40f410c11c00e00c4a4024e3bc306b9a0609e69208a3100b485d22b466200a14ba4b68d683822c118302c86b114e1792305808f08dc72984b348252201170d8a921ed8820973c093906c128a158ca720221818406b1e8724443292050da6790ec0a80d4a04f3b1c128d71218e9802440186d2ade17254d030484c9e17280d4890f3b1c13a989445e10424a430ed04051706078b06543d4b92ce314600404b2082816),
(0x8e1150b49044150ca0b8380048065030341a0,0x3dc39e44244400880a81281a80480e81680c80681481081881c81e821823fc1801c41a9cd21cd14b2408c9ee1a20a1259162888935ee08e4b6c022214cc3c8e5804496990b4b8c49415101dea72487045b2418c978dc4928b00188f70c1054969001709),
(0x4c212603128414522a2079000b10438a021800,0x84a29310a81bd67731aa088006504046ca307b9ac5a928398a41882003e020075e412614f1e300840c40340240f40740d40440640140940e40540b40a410c11fe0c00e00dca0098f5c9056bd2c048ed1aa2520ca9848117acc23c86a5c011405ec4b4aa8ba470088f70e0d58232021806),
(0x801d2603128414522a207b000f10438a021800,0x11941ee6b16a4a0e6290620800f804c2184645311281bc276b1ca5880066008c4c6124988540deb3b98d5044003e00452612889ae4254b61cc120de50019801943138f6917004205a02a06201a05203a03200a04a06a01202207207a08608ff06007006322e4034122285ac5440e49a4f415701b8d201e24341654448c1c9c68156c88d04938642a566786500350a881c13484c041707),
(0x4651150b49044150ca0b83c0048065030341a0,0x9460f7358b5250731483104008006882ca307b9ac5a928398a41882003f0221a6071c81ec00b5ee1661e81cc22318f1c200262d0a618e00546600950e10f2271e600640340a40840c40e40f410c11c00e00dc02352611d8f50149390c86846e8896f0ca082b591105a53b20b44a222bc28831679444b805af39592781252184b438625c4ad0bc1061cc0538646bceb488b159c2f0410d1bcab48224920d112da5830e17c8ce49c808364f5188f70c105496902210e),
(0x46c1150b49044150ca0b83c0048065030341a0,0x4a307b9ac5a928398a4188200420344165183dcd62d4941cc520c410020c1a02328c1ee6b16a4a0e629062080104088699460f7358b525073148310400810442cca307b9ac5a928398a41882003f80a1865183dcd62d4941cc520c41001f4011c2828c58278708628658e60c78022e10013141168530c7002a33004a870879120f3003201a05204206207207a08608e007006d5941111d868058203dab445c1238c954087681f220c0f6b0d14a9689302f128a37462259581821ed90c800bd698a8cc500e371824435202392c5186f6a0867b96c4b6030240e7a8c81b0e43008b4bda55386e0112d53ce3618097b8a831c831322b7844440db25c58413470786437956904492418ce49c808364f5188f70c1054969062113),
(0x64c1150b49044150ca0b83c0048065030341a0,0x4a307b9ac5a928398a4188200438344165183dc741544634cb48c41002181a02328c1ee6b16a4a0e62906208010c0c3019460f7358b5250731483104008504434c65073ca838c8c599a95082004102216632839eb63469414c72284100208104d31941cf5b1a34a0a6391420800fc0825962c33c8843946ac41473013c00913829859843c43878c7986381987887b863c01102501502d8908a401900d02902103103903d043047003803025ee2a0c720c403114f1b4ae5a4b17a162484709162f10e500ad280c90c2894b19e2433dcb625b01824f60891441c35ac6f614440c4c01bd6440229614cf491c364106881e921903815d1011e018989899cb3008b4bda55386a01c6e304886a40433da34b1ca5a8046a4cc3846e1bcab48224920c6711a9040f27a8ce49c808364f53c644ac112c986072614),
(0x6834871128414522a207b000f10438a021800,0x22d00940340c40840b40740a40240f40d40440640140e410c11fe0c00e20c41382081b5725314d0412e3a24f20d6508229908c2534100b8ef9212f3820a2b4726090d801513c9c1001406),
(0xc301150b49044150ca0b83c0048065030341a0,0x11941ee3a0aa231a65a4620800f60285188889863c7086107b033851879800901501d01102d02503501900d02902103103903d043047f8300388300c2833d8952cb15b481940661322d5c02221ccc2c64b2b44638e018adb008885330e620d4f049d15a4ce49c808364f5188f70c1054969011c08),
(0x26034871128414522a207b000f10438a021800,0x93106877803204a02206204201a23807205205a03a01207a06a00a08608ff06007106a101a743a0f585e74b07254410290d22852e045a35350c1020f905c520e2033dd24ac4a6c00879e4e0a047800316c96a001707),
(0xd105150b49044150ca0b83c0048065030341a0,0x2119286b635e9414c723822001c0184a31941cf5b1a34a0a63914208010e088698ca0e795071918b3352a10400840442cc65073d6c68d28298e4508200420209a632839eb63469414c72284100200104b31941ee6b16a4a0e62906208010e064c18ca0f71d055118d32d23104008403228c6507b9ac5a928398a418820042011b063283dcd62d4941cc520c410020008ca328c1cf2a0e3231666a542080112028c19460f71d055118d32d23104008901430ca307b8e82a88c699691882004400a14651839eb63469414c72284100224041c328c1ee6b16a4a0e629062080112008e184a2f7358b525073148310400700032cca307b9ac5a928398a418820044000b850510712718416618b18d08c2212021280c70e60cb1a60c30ce0ca0cf00540740b40d4045460095e600640340a40840c40e40f410c11c00e00c051a58479d0b334e60456e0aa05499ab512038b806845692b5e43c9a622a1201dcb898891b9f15aa003112a7ba2d1c009219ea1c10e880c44bd4382dd1028071b8c1221a9490cf50e0c744002a0ef484c21b9e622d208164e1bc0341149714cc201cf5184363526225c3541af8812623d43815d1028c9390116c86e029272190d08dc9018677a904714c97b86082a45210ca1b8117c9a9102616),
(0x9875961128414522a007b000f10418a021800,0x4a307b9ac5a928398a418820045024a85e41251a80890a91ec18f1af14906f10d08d02418704d0c91cf00844e02616400640340e40a40140240440562a00940f40740c40d410c11c00e20cac7480889de659586901113a5cb1040b520921b4e9218311820d2c9aa63d0e889320354c4a0d10bdc0310ab48e417440f6c5c95480483124899e3901b02bd4988190748ed01270a),
(0x3a128e149044150c20b8380048065030341a0,0x9460f7358b5250731483104008b01c08c043cc00480881280e81680a81a80c80681481081881c81e821823fc1801c41bc6b214d14b24069c060add2508b060d4f885c891224538706bcd263c913307203a0b011505),
(0x3a1465149044150ca0b83c0048065030341a0,0x4a307b9ac5a928398a41882004600e044611e222206620700140540740440b40940d40640340a40840c40e40f410c11fe0c00e20d7013c3190cad63d716186204244228c08b52c1c9d15b0628124f6859113c3070e4d59146881c36492d011806),
(0x46c128e149044150c20b8380048065030341a0,0x90a80256b05347ac43840c7a030c33c01141480862c8901947948b403500d02901980402103103903d0430470038037280d49d92220cc409e183860945650c807898626ac458803263ced72807235124b0d2440627a4aa74582891105b9a17b2220be0d1ae488b06f0c0825c9037956904492418228b0ad801125a9c44b4103c98600200c)]

set_option maxRecDepth 9999 in
private def d18_15 : Ds := [
(0x8259465149044150ca0b83c0048065030341a0,0x128c1ee3a0aa231a65a46208011a038119460f7358b5250731483104008d001d0a063063d021c21439811631c21e31e18a31400a81698e19a0d440640e41a0028c231021838400480c80681481081881c81e821823801c01bc09290c25a1c3481433a0c5238240286e305ec6a48073dac4acca1082d3ac112c1861bcab48204920c6481ea7164339050595b179e4c08de02152c92d060c44d2c1925a0ee51da90449241851430a172e478402c436233c96202250d),
(0x8269465149044150ca0b83c0048065030341a0,0x9460f7358b5250731483104008e01c08bd820630621431419621c21e31e41a01a80ec0e40641e448456002a8221845038400480c80681481081881c81e821823801c01b2445aa2f08dcd605ab512031440c1356e241e18804169d608960c33172845af08c82808275b5122b22f1812b22245619ca3b52089248306023ae289158d7288d49a2764803795690409241a02430e17b6458860c436233c96201220d),
(0x8e146c149044150ca0b8380048065030341a0,0x39045a3dc4423c441a00280880a81281a80480e81680c80681481081881c81e821823fc1801c41844d901702c58744581789521ba0a711a9330f10486f590a682592045830be1212888001a05),
(0x8869465149044150ca0b83c0048065030341a0,0x109446a6b16e4a0e6291e11000fc0d1059460f71d055118d32d23104008f01c08c2517b9ac5a928398a41882003f00542e5183dcd62d4941cc520c410023c00742f60668271078928458c18878860818c78c4000a012a18e78c50870850c7112114802204a308f1103906803201a05204206207207a08608e007006262d0d0be2e041e04948612d0e1a0272a93018a20605ab512031440c1356e241e188202430e17b6458860c434433c971728ed48224920c1135878ad009406f2ad2081248339444b4113c98604270b),
(0x141946c149044150ca0b83c0048065030341a0,0x2080611e21ec2210661e620d00240b40d40940540740440640340a40840c40e40f410c11fe0c00e20e0b932222046f68deb214d04b24072807235124b0c51050b81de094602885e85b1a59192f70c11548a4001b06),
(0x286146c149044150c20b83c0048065030341a0,0x3d03dc4423c440800280880e81281680480a81a80c80681481081881c81e821823fc1801c41a22c0bc4a90dd0728e969a2444801141856c40892c6f590a682592045830be1212888001905),
(0x381146c149044150ca0b83c0048065030341a0,0xa08f30f60f1033106805a06a04a02a02203a03201a05204206207207a08608ff060071072611af8284e1ac30908656a18b8b9474b4d1222408950f0893219e0f40cb280049645e934403722442a926881c344887001807),
(0x826946c149044150ca0b83c0048065030341a0,0x25183dcd62d4941cc520c4100250070232845435b1af4a0a6391c1100126028c59422e7ad8d1a50531c8a104009301461ca301a9ac5b928398a47844004980a1965183dcd62d4941cc520c410024c050c728c1ee6b16a4a0e629062080124028479422a1ad8d7a50531c8e088009101422ca307b9ac5a928398a41882004880a10e5183dcd62d4941cc520c4100240001cef10f70e79068658c1887887085114081902003a86000aa0806a01312115803201a05204206207207a08608e007006c14568935e17418d23a110094b92e019322520c4d8b02d4496e1414f1812b2224561904629e38a5d00308d52c311ba002304082dc36c5ec409c193d40845ca2352689d920045283625620eb6c58412d527060e51da9044924186f2ad20812483322d2060e9284b091f0f),
(0x885946c149044150ca0b83c0048065030341a0,0x8464a195077918b3352e088008106882c232788e84856c698851b94004900a11e128bdcd62d4941cc520c410020402a1709444f231a32a1263ac2e500124000e70a813873c7b831460c43c8a482063842840c63c6284387a08b000501102518478801502d81083400901900d02902103103903d043047003803781252184b4386a011a9330e11b9128ba024bd4562809390c16a06e931a40c1437456c101ed5a20e0914e49c868b5120058d14a2042d509212571c627aa2f19169340ac9004c43a11035e19402c1490b2b471104b15b50c382020c4ad821676486f2ad2081248339476a41124906042610),
(0x886946c149044150ca0b83c0048065030341a0,0x42511a9ac5b928398a4784400410344165183dcd62d4941cc520c4100258070230945ee6b16a4a0e6290620801040150b7b873c0a808c82040c43000900543c6284384286388908a401102518478881083401900d02902103103903d04304700380392227809c55302900c88799ca2b1846a96188dd00208c53c714ba00611ae58a2f5400114a2b821872b5e322d2681592031a15c640209506b2241414b7064e51da9044924186f2ad2081248339444b4113c98603210c),
(0x3a146d149044150ca0b83c0048065010341a0,0x25183dcd62d4941cc520c410025407023118a08f1106806a05a00a02a01203a02203201a05204206207207a08608ff06007106b809e18c8656b1e620243715315c56c18a0493da16444f0c1c39356a235c73452c9022b78c50204d26458118a0a7c9ab011707),
(0x70946d149044150ca0b83c0048065010341a0,0x3083dc3843d82820cc00480a81a81281680e80880c80681481081881c81e821823fc1801c4190c95381268de73114e1a5af3c802884ac59df26c22263c307164d5988e7a9311c8e0001905),
(0x141946d149044150ca0b83c0048065010341a0,0x8b1ec1ee1411e20661e620d00240d40b40940540740440640340a40840c40e40f410c11fe0c00e20e4b78c5030491610c95381268de73114e1a5af3c8101059142ded2c8a20a1703bc128a4ce7a8911c8e0001b06),
(0x3a164c149044150ca0b83c0048065030341a0,0x4a307b9ac5a928398a41882004b80e046020661ec22206120420900440940540b40640340a40840c40e40f410c11fe0c00e20d7178c503049263e0361504145328ade3140813499158de181844931ca2352689d9203c644acd02ca20011706),
(0x70964c149044150ca0b83c0048065030341a0,0x7a07b018478819882481000502502d03501101d01500901900d02902103103903d043047f830038831442562cef9360e500e46a249619707b0b118492131e27422022172001b04),
(0x286146d149044150c20b83c0048065010341a0,0x3063dc39e01681280e80880a81a80c80681481081881c81e821823fc1801c41c18110e2d7ae4844581789521ba01141856c40892d2473d4688e470112a1b8d17c8e0001505),
(0x381146d149044150ca0b83c0048065010341a0,0x46507b9ac5a928398a41882004a800e84611e20661e620d00d40b40940540740440640340a40840c40e40f410c11fe0c00e20d4e49c868b5120061210cad431718950f0893219e088c9e11b8a2541e934403722442a926880e34488e011706)]

set_option maxRecDepth 9999 in
private def d18_16 : Ds := [
(0x825946d149044150ca0b83c0048065010341a0,0x25183dcd62d4941cc520c41002680702328c1ee6b16a4a0e629062080130003a111c63c43863842843083440c62843c89432c6202301a87b833403502573050470822c01101d41c01900d02902103103903d043047003883781252190b1386902867418a47040a23526638233900f72d89698621056568227830c1888ad8224762c864a9c09346f3b9476a411249061bcab48204920d1104ad8224762c51430a172e478442c42e0a2c9a202250c),
(0x826946d149044150ca0b83c0048065010341a0,0x9460f7358b5250731483104009900073a0621e21809c19605421404e21c08e45031431c19a44828639e1180c23c401280891600ea0e00c80681481081881c81e821823801c41b2445aa2f08dcd62e508b5e1190443241219d6e53dae3c404930465059088e425356860a2b449af0ba0d51e20249813386f2ad2081248329c7880886492d012409),
(0x885946d149044150ca0b83c0048065010341a0,0x128c1ee6b16a4a0e62906208013a028479460f7358b5250731483104009c001d0ca307b9ac5a928398a41882004d80039cab06c08c02304f14800150a22c10e18818a10f00250318e04718f22520d06a1ee0095cc1411c21c800440750700640340a40840c40e40f410c11c00e20c807b96c4b4c3130508be4173568311ca7a5a33c809039e7418a4508805352661c2372809390c16a06e51d2e3122d44812424aa3bc23744488c1d22bc276442814987695501060d2c5875a24e51da9044924186f2ad2081248308258ada861c1003290e),
(0x8a5946d149044150ca0b82c0048065010341a0,0x2508b9e541c6462ccd4a8410027c070232845cf2a0e3231666a54208013c028479460f7358b5250731483104009f001d0ca307b9ac5a928398a41882004f00039d8e10f1ab02318f18a02b00e50308c04f1831ee16214110a00f4a712818b10c1a600840c62520d010c11c00e00d82845f20b9ab422213b24570a0a218096a9f25b8e9039e7418a4508805352661c237205183a45784ec88502930ed2aa06491e3038b252d2050ce83148e0900f72d8969862104b15b50c38201144ad821676486f2ad2081248339476a41134904041e0e),
(0x8a6946d149044150ca0b82c0048065010341a0,0x128c1ee6b16a4a0e629062080144020e79460f7358b525073148310400a1001d0ca307b9ac5a928398a41882005000039de418a16404f18e04710a0094075c21ab10f16200340a48c02306410316118f10e0a712818b10c1a600840c62420d010c11c00e00d4049c860b503704508964d3b168481cf3a0c522846491e3038b252d82845f26b82b4354788092604ce606111c84a6ad0a71e20221924b46f2ad20812483388d3a8114c98603230a),
(0x886964c149044150ca0b83c0048065030341a0,0x108c9435b1af4a0a6391c110010a0d1059422a195077918b3352e08800a506808ca1150d6c6bd28298e470440052830c06508a86b635e9414c723822002901808b28c1ee3a0aa231a65a4620801460381184a2f7358b5250731483104008500a85ca307b8e82a88c69969188200528050665183dcd62d4941cc520c410029400e1328c1ee6b16a4a0e6290620801480044b9460f7358b525073148310400a3001d0c0400280484609e31c31021821421c21e30631431e2063dc2823c4008812c0841244845200c80681481081881c81e821823801c01850c18a0a282326082b441af04646231c37b52a5814049c860b50373c09290c25a1c35008d4998708dc92214f1c4ce80189429e3891d00100e7b589599421bcab48204920ce51da904492419e3225608164c339444b4113c9860a230d),
(0x3a164d149044150ca0b83c0048065010341a0,0x4a307b9ac5a928398a41882005300e044661e61411c220900940d40b40140540240740440640340a40840c40e40f410c11fe0c00e20e2b63c222486d848225a0ad1c4f078cc08ad2c2c8915bc6281026931446b8e68a5920322b0bc6d90890011906),
(0x70964d149044150ca0b83c0048065010341a0,0xcb1ee1c21840661e61ec14100240540d40940b40740440640340a40840c40e40f410c11fe0c00e20dca01127649a83304f446000b9723248090dc53a9ee235473492c880510958b3be4d8188e7a9311c8e0001b06),
(0x141964d149044150ca0b83c0048065010341a0,0x6608b1ee14120900240d40b40940540740440640340a40840c40e40f410c11fe0c00e20cc920243714ea7988a70d2d79e408882b415af91e112a02f81d724890f13a1102585924ce7a8911c8e0001806),
(0x3a166d1490441504a0b83c0048065010341a0,0x9460f7358b525073148310400a701c08bcc004a4625e00280a81680e80881a81280c80681481081881c81e821823fc1801c41c56f18a060924c8ac6f0c0c2249915bc628102693191185eb50a44811ca301b14c987011705),
(0x286164d149044150c20b83c0048065010341a0,0x30639e01681280e80880a81a80c80681481081881c81e821823fc1801c418de9290d05a24071d2a21a2d4480c08d128004a5c4a192ce2800686b22378504149508b101789521ba088b02f12a437412473d4688e470112a1b8d17c8e0001409),
(0x381164d149044150ca0b83c0048065010341a0,0x46507b9ac5a928398a418820053000e858308f1e220906600140b40940540740440640340a40840c40e40f410c11fe0c00e20e2578c5030532416111882f5a5125392721a2d448112a049786471c228288703c8297a926880e34488e011706),
(0x70966d1490441504a0b83c0048065010341a0,0x35631a3843080cc3cc3d828200480a80e80881681a81280c80681481081881c81e821823fc1801c41a4c401da353e4e3248090da53a9ee691473492c880510958b3be4d8188e7a9311c8e0001b05),
(0x825964d149044150ca0b83c0048065010341a0,0x9460f7358b525073148310400aa01c08ca307b9ac5a928398a418820054000e850310f10a10e02718e18a0024cb22a04722e18810c22522b00d4095cc1411c208b00440750700640340a40840c40e40f410c11c00e20dc76c8048a44a31d4d90091485c6781252190b13868094e34c5428008050dac4acce0900f72d89698621056568227830c20950b89d806c1ca3b5208924830de55a410249068890c285cb91e020950b81d80945e34948682d120442c42c4a2c9b002240e),
(0x826964d149044150ca0b83c0048065010341a0,0x4650139282a9ac219670bc6004e80039d0310f10c04e02a0cb20910a10e02704722818a18e2241431cf08c0611e200940448b00750700640340a40840c40e40f410c11c00e20e4c590517b8706b2445aa2f08dcd728e08b52c3110c0ac528010d1c5ae3c40493046509887c6005b832511cd49a276480d51e20249813386f2ad2081248329c7880886492d01240a),
(0x885964d149044150ca0b83c0048065010341a0,0x8ca02725055358432ce178c009901423ca301a9ac5b928398a4784400560083965183dcd62d4941cc520c41002b0041c728c1ee6b16a4a0e629062080156003a18ca02725055358432ce178c009b00073ca301a9ac5b928398a4784400548003965183dcd62d4941cc520c41002a4001c6360278119161048c78c70238c40c50878818013149128350f7004ae60a08e10e4002203a83803201a05204206207207a08608e0071068884ec909c5828a811e120242f8a1827860e18232501272182d40dce51d0d0259131086729e938db20292e618911a0e04a0af38a0e1c4011460d921653b1474b8c48b5120205183a45784ec78d2521a0b4481141d212ba0a148ee535208924830de55a4102490607240f)]

set_option maxRecDepth 9999 in
private def d18_17 : Ds := [
(0x8a6964d149044150ca0b82c0048065010341a0,0x5240196ac6385903a44287900a823040c11c1b038400d7080290ac43c1904a063c08c7b849c62062c4300210318908240430470038037a4a359a044480d51dd288186091026383179c109064c10e112b50b538f10110c925a9195607c092419eb190a9602503388d3a8114c986002408),
(0x825966d1490441504a0b83c0048065010341a0,0x4a307b8e82a88c699691882005680e0465183dcd62d4941cc520c41002b400742238268850c50c40860878870940461170138350c7112915803aa08e1002206a92845804a838c6803201a05204206207207a08608e007106902867418a4704807b96c4b4c3105928362810d4b6a8f2026240b8c20acad044f06188050dac4acce0a2213b24570a0a481cf3a0c522851104ac59e486c03112d056c987818897014f3c86d735470122693131121850b9723c0412a1703b01288de55a4102490602250f),
(0x826966d1490441504a0b83c0048065010341a0,0x25183dcd62d4941cc520c41002b8001ced58861140150270168268138e40c70238850870a18e78460308f1002312045806a04a838c6803201a05204206207207a08608e007106c9116a8bc23735ca690c989d9200992836280bdcb6b8f10124c11941620718016a14a4c590511b9f06a9a7881d2604c4235c750229930ca71e20221924b46f2ad208124831dca224116c90601240b),
(0x15900a750c12050853051054c18026b0360a0,0x251831eb729a941c8219825002bc10b0328c1ec5b9aa4a0e628c8110015e049819460f7358b525073148310400af018c0b8e39039e3ce3d039831c41641a00c814806816c5445600480880a812c5a00281a81c81881e81080e821823fc1801c018a4e7ace9510b1888ee0bd692aa521b1ed42541342213b04f6a4aa944a77064b489ac3410c239a91ae513944d0b94b648f10b04f6b8aa922066916c50dd2032009),
(0x25900a750c12050853051054c18026b0360a0,0x4a306394f5b52839046194200580216065183d8b7354941cc519022002c00930328c1ee6b16a4a0e6290620801600318179c7a08ac83073c8387207b082883401100901501902900d02d00503503102103901d03d043047f83003803432503c46f335d042cca938648b4f1115e15b1ca9410c1ba4d21a2f3c44b0a9cd2be504456c728cd7ca085122b1b9ed92227629ae83d72031d08),
(0xd1100a750c12050853051054c18026b0360a0,0x9460e7b58a5a5071848611400b204884ca307b9ac5a928398a4188200590145065183dcd62d4941cc520c41002c402492f4001205ae38e60e7905905106803202205206a01a00a04b11806204207203a07a08608ff06007007223dca825621a22c335c519e099322e7993219cb0724cc9400f2923041163539a67c92c338712bc128418379a28749a9031b07),
(0x318100a750c12050853051054c18026b0360a0,0x9460f7358b525073148310400b306088c2513bcce1b44c424812a960059020866128bce673462620ab0a544002c8084a31941ee6b16a4a0e629062080160002598ca0f7358b525073148310400af000acb8e3ce3903d041241c41e00280ac5c41441641a00880480680c81281481681881081c80e81e821823fc1801c01c4904adc313cd21bd218440a61244820ca1ba2b7ca3020dc6549eb4920e79a281c969051e05),
(0x514100a750c12050853051054c18026b0360a0,0x46506394f5b52839046194200598216063283d8b7354941cc519022002c804a131941ee6b16a4a0e62906208016400d117a47b07b871c7a083083873c82482882c83400900d01101501902502902d00503503102103901d03d043047f830038037a46c2402e0464a8bc50205671ca516a8a78086b0aa2f0c06269c9291cab0b5ca13230321c392d246b2321056a4b4a43ca2a688f02ade13410c239a91ae4979043938208460f1a132538916120858d4e899f203200c),
(0x3181022750c12050853051054c18026b0360a0,0x128c1ee6b16a4a0e6290620801680c11184a2f73505090ec5984a48c00b000688c2517b9ac5a927414c209060058000565c720b1cc20c20d22f1e70ee2071e81ec18e0ef00240340440540640940a40140b40d40c40840e40740f410c11fe0c00e00e2480dd2525eb312305396313cd2821cb7c8ca230e880d847b5c6549f12087270530549cb2922748a06820ea63d636ba48838c7611ab7ca248386f5a4ca912083286e8adf203210a),
(0xd1104a750c12050853051054818026b0360a0,0x3ce3903d045c006c16008c1a01681a80cc4c01280a81480e81081881c81e821823fc1801c41bd3180a432302e819c48a5035b2488186e935ec591c93325003ca48b2320c0657b4c98a5f2640460b87060de68a1d26a4e5105608b64e5418670e287c9a9001909),
(0x126304a750c12050853051054818026b0260a0,0x25183dcd62d4941cc520c41002d81a303171178f70e78e40f40850e38f61068740f38570450b30760022012831059118f5116805203a04206207207a08608e007006b412001c5ae5188e84532409667c50f82a4e690e34422492c667b5cc334650c128901e4941517212218d0d0448c79a0a51dab096224480a3ada22c428902285c14d70c87930c34b4102c90101210b),
(0xd110ca750c12050853051044818026b0360a0,0x128c1ee6b16a4a0e62906208016a0122379c83400d0193a03b83bc8b401103500902501502902d02101d03903100503d043047f830038837a63014864605d0349c38a1846a62e4bcb261e06132320c0657b4c98a5f2640460b87060de68a1d26a60c3387143e4d49ca2081716c9ca011a08),
(0x294104a750c12050853051054818026b0360a0,0x7a07148a83b03b800d01188c89002d00503500902501502901d02103103903d043047f83003883384ac5440f68a4a3882b2bdb1902485b5c6530e48120e345281adf23410460d69736517906e4a992141317308f28e42814e20ac116c9ca001a08),
(0x25090ca750c12050853051044818026b0360a0,0x25183dcd62d4941cc520c41002dc0844ac38548f60c7915801a03306806a02201204a02a05205a04203a07206200a07a08608ff06007107223d28188d15413171186149e581c2568972532207a5838c0040ba49730cf814809462e219e95b24281d62080b16c9ca011a07),
(0x25190ca750c12050813051044818026b0360a0,0x470f70458148920928f08a78f38760c78e40c29158c4002ac0800a04a05313085906806a03a04206207207a08608e007106559c11128cd0b967082256b9521208658db253a00624ce9400f28e2d4186b2414c900ab104078b64e51c418816f74945002107),
(0x300b04a750c12050853051054818026b0360a0,0x25183dcd62d4941cc520c41002e00902af39138f40e60f7112914905906801a00a05a02201206a03204a02a05203a04206207207a08608ff0600710648c1d24a04b33c908a50670deb945c4121693bcd251c41595ed9440823d5088163748e5589aa885d203a264a0857c970011d07)]

set_option maxRecDepth 9999 in
private def d18_18 : Ds := [
(0x304b04a750c12050853051054818026b0260a0,0x128c1ee6b16a4a0e6290620801720d1818c24361d4229101735e959800930420da1821c41e30a18820e3dc05e3d845021438e3d041a3ce1142cc1d8008804a0c41644a3d445201480e81081881c81e821823801c01c48f425ca5c8507265014584315ef2460a9246e120e55824a704516b0cd194304a240712295c1e61224a3ada22a032880e2502257b8325b0c34b4102c901022309),
(0x306104a750c12050853051054818026b0360a0,0x1140e6117111883906905804a06a01202201a05a03202a05203a04206207207a08608ff06007106478d4992040844d2639b04aca34448e4a2021c96f4bc6c8c00e092512206e829325bd47089a58adf20122e425eb1c850001a07),
(0x306304a750c12050853051054818026b0260a0,0x128c1ee6b16a4a0e6290620801740d18184a2852c2479d83699c249400930211a85e41e3dc19c2883901de3d03d844e39841a008804a0c4164463d445201480e81081881c81e821823801c018df24a22123150790695022282020638e60bda8495041a8cd8adf002203645e67349251c0d105125bca7281616ba4262a247251010e4b7c4881ba0a4c96f619a328609448048b9097ac72141861a5a0816480a8e2584116c9e5021d0d),
(0x2ca30ca750c12050853051044818026b0360a0,0x1de15800a85e39621c11438e18a0462423ce3d01521d829e021823801c01c22f231c3349288c1cf3212391190899c3231f24a2304bcce1a24c2460c1b909248cf8448e1a50c919f08a06e79932612117a12461a437460933d84449c3001409),
(0x318104a750c12050853051054818026b0360a0,0xe28f38f40c7107917905906801a00a05a02201206a03204a02a05203a04206207207a08608ff0600710682006b33e0a7349030dd193d0b4920e79a281c9694c5e37102690a0672c92881282c0ea0056d7c8482c48f1b92a34850001c07),
(0x2d110ca750c12050813051044818026b0360a0,0x18f1cf1e11c51c716e1211251662231811851e70820ed2270a90024ec00a4ee0ef00b40d40140540740840c40e40f410c11c00e20d6a0050d148a438e062452d7a192640667c5ae449306186e8b5e892589184d1794109110658dae54a0040c90035ec928c5388205c5b2728668308d881324322f70d273483000230a),
(0x320b04a750c12050053051054818026b0360a0,0x128c1ee6b16a4a0e6290620801780d18179c4387b87a83b42987a05104b86ac8bc71c12483c7b041c73063c4300118947a402942889861483403502103101d03903d0430470038038ac8614905829cb4188d1c54e8022e5c05233d052208f5422058dd2395626aa217480d618654c028901834c00d7a24131d42584116c9e5012508),
(0x31810ca750c12050853051044818026b0360a0,0x9460f7358b525073148310400bb06042bc238a3ce3d43961dc1de41a00681a80480880c81280a81481681080e81c81880281e821823fc1801c41a62f1b88134850891c67a56390a0a088a7045b27ae2478dc951a428452e33c851c850011c05),
(0x50a104a750c12050853051054818026b0360a0,0x1c82281ee1cf22900260d00960b00340b40140d40440640540a40740840c40e40f410c11fe0c00e20d06591b170c1284091425e672c723a8026adf20a0b18190922ded90c717a50409a4a8410658dae91191001b06),
(0x42250ca750c12050853051044818026b0360a0,0x8ca0f7358b525073148310400b701284bce44e31e1d845e00c80880a81281a80681481681080e81c81880281e821823fc1801c41c46833c8d931508b5071c96151990349838a50e23547089ab79651045062320b7c9a31c50f6c092519881c48d83cca648eb0822a2a0526c50c79a07249a3011809),
(0x42650ca750c12050853051044818026b0160a0,0x128c1ee6b16a4a0e62906208017c0820f7a073072c7b07b813c50c42861c4845a02b060479c63863c61841c01943803500d8900058344180298ac02d01d02103103903d0430470038835880733952090a824a0a8986e5bd4b69c258891200d908a64d0a0cf40e246c1e653247506205bd12135c6490a082e4c11c2d580b11498a012608),
(0x526104a750c12050853051054818026b0360a0,0x9460f7358b525073148310400c3068c0ca307b9ac5a928398a4188200610216065183dcd62d4941cc520c410030410a3328c1ec5b9aa4a0e628c8110017e025099460f7358b525073148310400bf00688ca307b9ac5a928398a41882005e8010e5e92090ee0036240044690890ec1c808a1cf10618806a18f1e71ec1ee1e80ef0e820f1871c710a20b20d1ea00540a40840c40740e40f410c11c00e00c9278dc98994284a081b8d14b56c13c040a9d149c724b8cf2146c1406f94151621212408879a5148d6e799c8491833c010419c362de46c9aa01c880c4a358d0d8296c21811790021a9d14a028812265bda3748ea6856088a4829d4b134110c90506280e),
(0x48610ca750c12050853051044818026b0360a0,0x4a307b9ac5a928398a41882006002102d852290ec0ee20d00340d40240440640940540a40b40840740e40c40140f410c11fe0c00e20e4f88a04538e848d8d44a20798307a48e8c00c10e43831098b48693d4111d658b5f2044682320a4c9af011906),
(0x48650ca750c12050853051044818026b0160a0,0x8ca0c0a46772d0a2984f69000ac00915c6506052831043514eb7b5c0056003465ec0c90cc18522916418e1e11ea18110a1c714300240d4e80ec0ef00540b40140a40740840c40e40f410c11c00e20e2f1918954901845e890e074a98412ca09382451ccd9218a398305c5416c8058886758960704a49194778c8950221820438c1127b14d4902a3b44092e2f2b583305302a2201c50464149935e6724850417260a23625100924d7be2c4246724830021f0e),
(0x49810ca750c12050853051044818026b0360a0,0x9460f7358b525073148310400c400505bc238a3ce0523d431c1d81de41a00681a80480880c81280a81481681080e81c81880281e821823fc1801c41c066232327a1a9225ee8c00610e46624b0881ae1ca237918951a418282229c116c9eb011d05),
(0x851904a750c12050853051054818026b0360a0,0x25183dcd62d4941cc520c41003241a3031941ee6b16a4a0e629062080182052619460f7358b525073148310400c802850ca307b16e6a928398a3204400638121865183dcd62d4941cc520c410031c060c328c1ee6b16a4a0e62906208018a006618980190258a44387b04943a07b843000d0116380353b03b883c41c79c61482c83471401502902103101d03903d0430470038034ba502c48c788c89356331c8a641f24b86c120818006a414ef6102d231cf324e341410331281c48e6c9400bdac120e51b586195300a220619a3286094440e598854c048881c602d254448c122061ba4d7b1648b0ad498f00ba4e8956931e02648e5105608b64e51cad584111498a062210)]

set_option maxRecDepth 9999 in
private def d18_19 : Ds := [
(0x858104a750c12050853051054818026b0360a0,0x9460f7358b525073148310400c600330b8a3d83dc45c39e30e38e41a41600680281680880481a80c81280a81480e81081881c81e821823fc1801c41912e7c600188d281a2c935c84ac65381616ba4262a267118958e458262c1b8c1248b0011d05),
(0xc0850ca750c12050853051044818026b0360a0,0x8ca0f7358b525073148310400bb018c0bc238a4523d439621e1d01d841a00681a80480880c81280a81481681080e81c81880281e821823fc1801c41c92c8be05205c38990464169934638a08c8293269a26625102924d1ad4d29c1114901011d05),
(0xd1810ca750c12050853051044818026b0360a0,0xf18e31151071078628440960e28e58012570768f08148178a20f51068c08850118b20c2853006a85804a54802a05200a05a03a04206207207a08608e007106201caf62d2a704e0535e35b0a80c9e470d026255080ccc225af4465030d09235cc8c8a13b44b64640515671342e8c80a1c0c46222f4b64151c4d2be3202ce0589aa714880956d89d4614801505b1394629016a0880558daf89d6a144e5236400942289d696c80a002a0f),
(0xd18104a750c12050853051054818026b0360a0,0x11941ee6b16a4a0e6290620801920851984a2770d090adec2184a2b400ba0420ec2513a12e1856f610ca134a005d02106e3283dcd62d4941cc520c410030c0a4c30945074bca6539820ac8d18017204a618ca0f62dcd525073146408800bc0250ac6507b16e6a928398a32044005d0121965183d8b7354941cc51902200334090c31941ec5b9aa4a0e628c81100172048558ca0f62dcd525073146408800b602132c25143ca74994e6082458da005c80c9863283dcd62d4941cc520c41002f0064171941ee6b16a4a0e629062080174030639460f7358b525073148310400cd01830c6507b9ac5a928398a41882005c80c12e5183dcd62d4941cc520c410032c0528328c1ec5b9aa4a0e628c81100194025098ca0f7358b525073148310400b600931ca307b9ac5a928398a418820065003445e910608a0a906a0a612520f00340440640958510a20d20b1c51ea00540a40840c40740e40f410c11c00e00df2430833a5ca848915a60a708664a0c37300f216088186e935ec590703250c8bc8d92832688e3045e5819046c9d15b06201d4e5848f2a147009ab7c8282c0864a1d178d72501af29d021ac26821636ba24648d02450b4b46e9350058cc782984380ad72c28508ca3802b6be4241568034863c14e1c0666124d7a2295016f29d01234400bce3609aa4a0053ad8d119417140b688e60b1ca3814b791ae2a047029af1ad85404a700562649ae540c36922c5a132131d1a),
(0x2272d8150c12050853051054c18026b0360a0,0x128c18e53d6d4a0e4118650801980c1119460c7adca6a5072086609400cc04884ca307b9ac5a928398a418820066014506271cc22d18f1c81ec0ee22f1e71e822c18e00240340440540640940a40b40140d40c40840e40740f410c11fe0c00e20e0e499f22c58224249798628848c4446c23dae32a5142dcd9118651e4c30cb0885ae4a22a58c87335f24c18e0bcc228e5141dca5b08f6ca283a98f58dae944c8611cd80d7203200a),
(0xd112ca750c12050843051044818026b0360a0,0x9460f7358b525073148310400ce00911b9e01a9dc00880681480481280a81681080e81c81880281e821823fc1801c41bd3180a432302e1c9e88b14620611649c331d256c1267325000ca48b2320c0657b4c939451005cc92da98b0cf1964e0c0271340a8ae4f2c58f70d2734830011509),
(0x12232d8150c12050853051054c18026b0360a0,0x4a307b9ac5a928398a418820067830445e71c81ea1cc1cf2271e80ee22f0ec00140640362322600240440940a62d00b40d40c40840e40740f410c11fe0c00e20e4c19829415af8260f130242b8725c50e51cc2236526142649c6d7422820d667b54e93e091888c885d28a90f59c622364e824c2232257c91151c8f6b9639448833c6b8395201200a),
(0xa1809028108d828209a41b001316618cc441b3,0xa49120a88e49038b70518578a60a78c28e80868621118b39148660458d30e51170c8800e016006107f063480ec23a4f8b52401c6c849b17883052dc62ca28105458222b919c20a16a71a322c02282d46716488882852cce8ca05001c07),
(0x31812ca750c12050843051044818026b0360a0,0x4a307b9ac5a928398a4188200688302165183dcd62d4941cc520c41003400442af08f10e28f5077077802203204a02a05201206a05a04203a07206200a07a08608ff06007106323d11800ca4ca29719e428e428448f9260a3086e508e12ac117b651238cf4ac721413178dc409a428144b3854e04a2d021907),
(0xd1812ca750c12050843051044818026b0360a0,0x8848888948a88ac8b41381102986a060470842871442c4340a42b82b00bc7847886147a872c63459008c6982a401502900502d00903501d02103103903d043047003883005a219caf5b147289a902d8a70567009aa714880b4e02ad4c11901694e112d919014a11c2b2be320356229daa905d102d4d394520a220114313ad2d9014a0b62710cb202dab2c4ea30a400894b89ca40c80d002d0c),
(0x2215318150c12050003051054c18026b0360a0,0x21c21e31c31e00680a81480c80281681c81e80880481280e81081882181a823fc1801c01a5a0304a490c4c4340b198f25308d381450a24b608ce5a0b223010885e34aa0c10232001805),
(0x50a12d8150c12050853051054c18026b0360a0,0x46506394f5b52740885098600678208663283dcd62d493a0a61048300330004b2f08f10f18f20e30c41078f38e40f60f7114002a01200a03201a02204a05a05206204207203a07a08608ff06007107278950884674920988e4f230c20c464329096c1f28246124582919f178c818204a9260920871706467be2418a080aa49021f07),
(0x52612d8150c12050853051054c18026b0360a0,0x128c1ee6b16a4a0e6290620801b00d1819460f62dcd524e82982219000d506088ca307b16e6a928398a32044006a8302165183dcd62d493a0a610483003541221328c1ee6b16a4a0e6290620801aa0908384647611c3515e8498226ac00c10430cc2513bcc84954c70c81689600608218561289d09798aa73083589a10030410c1708c8ee1b08a2a1e64ada20801820860784a2f129c11990c3b4a9590006e01305c2517b82250ccc434e45a4a00370038561193d87434c37094122565001b800cb308c9e86b0e6189c1515692000dc0062762043061c7a43b863c8b43bc8187a83b071c72043843c73c00901902901500d01102d00502503502103101d03903d0430470038035012f288871ac29029eb20dc1308a06a4ea3098b0a40a7b464608c1911e24452b80d4190e298344a63e42790f182d215490b2362e198ea930a1324e36ba059384c82c27325723890a291cd889c02912782de691d626c5c12a14e9144649c8b641a70056a644a812d002354e898e371402324f05b09151deb404826c920715e2305843a80821d6313dae82583718247965151c286886f5c98600ca9441ae0c12f7058428872481c6790a36090c2802649e0d70d403b5e158d02635001ad4c898e459c026a9d12a02f8a82419e02449e3229228851003c8352431122000d2320),
(0xc085318150c12050853051054c18026b0360a0,0x21191d847996172123289aa002cc1043308c98723d660b9025152d1801660425184a2f734e6189882ad2122800b300924c2517b9ac5a927414c20906005a000966128bdcd62d493a0a610483002cc002b2f08e28f41140f48f50e58e60870c79120e41148f60c7087802201a02a03204a05201200a05a06a06204207203a07a08608ff06007006e100855be0939904028cb7c46e6bc402054e824e38248f88dc111a44825d133d621ca261b209415a490e264408c53532052407),
(0xa7d18150c12050853051054c18026b0360a0,0x4a306394f5b528390461942006b03044651831eb729a941c821982500358122131940ee1bccd131092142b5001a8082199460f7358b525073148310400d6028a0c65079cce68c4c415614a88006a01094651831ca7ada941c8230ca1003500528328c1ec5b9aa4a0e628c811001a8025098ca0f734e6189882ad2122800d400924ca307b9ac5a928398a41882006a0034465183dcd62d4941cc520c410034c004b328c1ee6b16a4a0e6290620801a40015978c7907a48b88b08bc8a48a88ac8b400900d01101501902500502902d03503102103901d03d043047f83003883201c241d2a2bd600bce3609aa4a1cb310a940a2c012285196f80dd2890cb1c1ca4265120e08925667aa436a98883c2688e506a62a6048691a0b4c5ae28c8d78e205256c0a0e02b5cb0a182308075396123ca88990c249a91add1321c392d246b2234308f6a4ca944c34408c5b5320b1e10)]

set_option maxRecDepth 9999 in
private def d18_20 : Ds := [
(0x227d18150c12050853051054c18026b0360a0,0x94607611c35150f325ab08800d706088ca303b86c228a87992b6882006b82442651831ca7ada941c8230ca10035c10b0328c1cc51c642a1ed099691001ae051419460f62dcd525073146408800d7024c0ca307b9ac5a928398a41882006b80c60632821c1609463bca95b4830034c052831941e82b9a121d8b328434801a6025098ca0f73505090ec5984a48c00d300688c6507b9ac5a927414c2090600698005662322422622a22b22d22722c22f22e00240340440540640940a40140b40d40c40840e40740f410c11fe0c00e20c036b1472bcc14100f70d023254c3c94f6a04c0ae267006c6a6242a22442c6a740cf93c0d1ad41224e8380ad72c28608cb400c76922e531cb01c882c4465450d38d8b7a8d2444ea73da45b24888d847b5c6549113ad8e519af92a286906782df20a1e0e),
(0xd1812d8150c12050853051054c18026b0360a0,0x4a307b9ac5a928398a41882006e03480632831ca7ada941c8230ca1003601842b19418f5b94d4a0e410cc12801b00920b84a27611c3515e8498226ac00c90430cc2513bcc84954c70c81689600618218561289d09798aa73083589a10030c10c170944ee1b08a2a1e64ada2080192086079460c729eb6a4e8110a130c00da0410cca306394f5b528390461942006d02081e3283dcd62d4941cc520c41003600a4c30945074bca6539820ac8d18018604a6184a2e38d8a215e80b44959800c902528c25161c8e50ca87ac4d30520064812896128bce64152a7316d110230030c0942b28c1ec5b9aa49d05304432001b4042519460f62dcd525073146408800da02112c25143ca74994c704436916006180c986128b98a38c857a02d488cb003240649309458e51c832a1eb119a90801920322384a2f414e64a9cc5b48218400c301905c251430cf69c6e1116a484a0038808966128b10679da3138a90ad44001c40444f28c1ee6b16a49d05308241801b4012499460f7358b525073148310400da00911c25143dac31c6e1116951420038802966128b1e7419a3138a95848a001c40144f0945ec3a1a61b84a0912b2800e20065984a2f4358730c4e0a8ab490007100313ca307b9ac5a927414c20906006c8009665183dcd62d4941cc520c41003640044ec69151158e58f50f48c49079061070e4801203205202a01a02205a00a04a06a04206203a07207a08608e00700619159181c6d1265131470585a44a8076bc2b1a04c031c63a12d2bd6a0216f234471b9a0418eb1958a7016e408e6510af49a032b0808b82f4c04c0900e1940f09c6c121496b9302bc460308149602338208b08c4c0af0980e189307118610de59260160a4373e25038c46256f4146f4c08c1880e0992483cc3101d16240e2bc460b08782622190af09a49038cf2146c1206c01829441af2a4d0215c3045824c1c52099133e49819911b8252486f010294414c12490189e6045c11e1e1b),
(0xd2012d8150c12050853051054c18026b0360a0,0x4a307b9ac5a928398a41882006d80b805e11e21c61ea1cb20c18d20e20f1e71880ec0ee0ef22722810c10e10f00540640440940a40b40340240140d40c40840e40740f410c11fe0c00e20e4c19829415af849c4309282adf07c841240e353930910624983173df2088703914c4c24128d22345ec8c86a3102b6c112104aa3c1697c5d2288c93916c84985099271b5d04c18374824794c9831e6704832ca48511b17986759e4a1356f285118c8cb190aa6c111915611194d81d306382f308a39412f70d8231032012712),
(0x3181d18150c12050853051054c18026b0360a0,0x11940ef32125531c3205a25801ac084158ca07799c3689884902552c00d60410cc6503bcce1b4486112a584a006b02081e3283ce64152a7316d11023003580902b1941e7331640b9056892a1801ac042518ca0f399cd1890c595440a400d602112c65041d2a299eb6882e2306006d8088563283dcd4142461ccb48c4a0035c0182b1941ee6b16a49d05308241801ae002598ca0f7358b525073148310400d700113bc23c43c63c844a3d23d444645445e44244c45645c00a80880c80681281480480281681a81881081c80e81e821823fc1801c41c8417952a71e118904f849c34ad521282b8bca7240053b9a911961601045bc4e3992a4c6061486e204a403d28188ce53131814860b843944828392b329f28448b4994510e51808a4584c9548a11a98089e0969861530114412d5a86140227811a07b10919c8e09a111292158c85944905a4ca708720a2211),
(0xa186902e10a182b20a26030013d6618c044003,0x968a68e28e41040a31020978a28a4103096106903802204206203a02a03206a01a05a07a05207204a08208a00e016006107f062099a5911ec5a02223172694c7188235b247311e5930c568a2f510220b0a43496f68cf25a081736031082f1b4e5231120890f314ec6ae420b4ec2206f34841611e331da59044b31c856a072104cd5a187216420a0e65bc8d2c822698e862e4f2082d430c72bc920898f234a719a4110deb3b105248412ade331d0c908241b58b79cd2105e53a18b1b642094685b0ef3482221ccd1a16c908245b0c728db2104672bc885b2420996c220656c8223148c40d6d908286accf248a708964298ec9206208d87215b25be008b8cb4a14428446431ab79492036064910c51e220ac8830db229c4143566790e59082530d88249eb1050f595a339a40515f16212e30e205398580d267ac103c4881b8c9039701c509394801c5c4494eb64022310ab68d88908233b1eb690b200222b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_0 : ∀ p ∈ mp d18_0 ++ (mp d18_1 ++ (mp d18_2 ++ (mp d18_3 ++ (mp d18_4 ++ (mp d18_5 ++ (mp d18_6 ++ (mp d18_7))))))), StV 5 [(11, 2286572151)] 18 T19 p :=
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
private theorem g18_1 : ∀ p ∈ mp d18_8 ++ (mp d18_9 ++ (mp d18_10 ++ (mp d18_11 ++ (mp d18_12 ++ (mp d18_13 ++ (mp d18_14 ++ (mp d18_15))))))), StV 5 [(11, 2286572151)] 18 T19 p :=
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
private theorem g18_2 : ∀ p ∈ mp d18_16 ++ (mp d18_17 ++ (mp d18_18 ++ (mp d18_19 ++ (mp d18_20)))), StV 5 [(11, 2286572151)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_16 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_17 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_18 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_19 (by decide +kernel))
    (batP (w := 129) (by decide) d18_20 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e18 : (mp d18_0 ++ (mp d18_1 ++ (mp d18_2 ++ (mp d18_3 ++ (mp d18_4 ++ (mp d18_5 ++ (mp d18_6 ++ (mp d18_7)))))))) ++ ((mp d18_8 ++ (mp d18_9 ++ (mp d18_10 ++ (mp d18_11 ++ (mp d18_12 ++ (mp d18_13 ++ (mp d18_14 ++ (mp d18_15)))))))) ++ ((mp d18_16 ++ (mp d18_17 ++ (mp d18_18 ++ (mp d18_19 ++ (mp d18_20))))))) = (T18.drop 387) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f18 : ∀ p ∈ (T18.drop 387), StQ 18 2286572151 T19 p := fun p hp => (stQ (by decide)).mpr ((e18 ▸ (stV_append g18_0 (stV_append g18_1 g18_2))) p hp)

set_option maxRecDepth 9999 in
private def d19_0 : Ds := [
(0x1fc0201ff01ff03fc0ff07f87f8ff3fdfe000000000,0x180580280380480680980a80b80c80d80e811c10c12c00e40ce428c0890a660b5ee8819054d69001102),
(0xa1602e17801cf00013016069b2c048065030361a0,0x3203a04a04206a07208608e097f060070061435603c4b350943845249b82643927334136490a5b50201e219b8ae50d0c045b3225262298e802721a58e3281224da341c22036059a96e231464c41390ced2ad0090669129281b5d064ce0000c0b),
(0xe03c701f701fe03e7003803800f03c1e01e3cf7800,0x1ca1800300500700b00d00f01301501901b01f821823801bc194c7431b203c2e110035a9b370527320b1832409be517c0c5521693c5f091d0b32a65001105),
(0x13e031f00e0e0003cf80fc043807003c1e1e3cf7800,0x1880b00700500301b81d825801b4188640b16d045f0298ef93813445ad8ba4209c8628dae944c523c5338c41235c09b232000a05),
(0x1561e01861f33c153356600180c0c1800608c4000,0x9ca307b9ac5a928398a41882000000055404583011c6c02b06800940a405407401403410c12fe0c00e20ce82c00c8ae633082d795311ccc020dcf3aa219a00a231271c8334004d0940989a6f5ad88800f234d45011106),
(0xfc007e017e01fc0200f0078078f03c1e01e3cf7800,0x1601a00e00a00603f043047003783399057c01364a3283e2209c68291f08c8a72203330c81141e09ae51000a04),
(0x7fe03ff03ff07fc1ff0ff8ff9ff7fc00000000000,0x5405c06406c07500604403c03402c02401c01400c00608608e09650044a61869235cf9354c802715a507310450cc60001203),
(0x412a208b0cc145c13c060006990c04c065800360a0,0x6f24a00c40e6490ae08f00640b404407410c11c12fe0c00e00d444b58698cf1004487941074dab510c969e2364c03629e6249d34820e8c88f98ca264a2a33d6974d0c001106),
(0xf81d9c70038e071c1f80fc0e05c0f0200000073b80,0x1280900b01b005003017815819801a818128390b19082652dac10df3838216b86c50171788c523d8a94c1058c4d729809c42b000b05),
(0x68322a1926190f300fc0780e1ac30c0600000319b0,0x3204ab7006a05202303800c01c02c03c08e0860960070062484ed548089b82e13d409322968a2143e4a99dd0848ef104ae3223283ca20ace6744a662e30248137c441920ee9bd50001007),
(0x6902002f2a810f0c0cf047899a330301860c0c4000,0x31c448018c4c00c812c5000a80681680481480e803021823825fc1801c019e684b2226a88b714cf4b60b928117b9709348c34e5021862895e808a41198a899130324b3734519014112a093225301452094834ccc880829928a884c06001409),
(0xaa02002f2a810f0c04f047899a330301860c0c4000,0xde01ac50454016c4c01080681881280480e803021823825fc1801c01c5a97496a798f3391681862264809335450c44e9022b3b24d43c899864229069798f0104e890d3004c8419e4812e13004225412644a6028a4129069998f0001309),
(0xcce0666061e3c303f07e0019c33800001e3cc6000,0x121868001207a06a02c03c01c04c00c05e066096006b06d0383078cc489441024832cccd514ca04d018092781de8744ac3024b64a3380ce4721e03404d3b9050a5449802b3306220d2e1058d5a80c59c70929c9445074c0c563d6a049d18118d9bc6b000f0b),
(0x666030f030ce7e01e070000000781e0cece0003b8b,0x4963e201c82095e00a81281100d015019009003805807801841fc190a604dec834ee1882b7c9b161a611894c6ca713ac62684c75bd4c99ccc79482705a0188326a8f37b1630999211d6d7a843931e151d7130c470b5925bcd3001209),
(0xcc0e6606061e3c300cc606061cc3b018060c0f7800,0xe78f2803207a06a01c02c03c04c00c05e066096006b0653306e548115a42201c836cdea418ae52d8d98209818af4ba4d8ac0111260521c71a6062c58b04dee914ce825608bd4c83cad89cc87480e299aa4c02f5812a1b8405b584098b07498f9b62b000f0b),
(0x700e1e0729873c0c30f18606600c3018060c0f7800,0x32433469403502d00e01601e02600604704304b0039034a8930064c80c411016a49e6d23100389cd1848f5b9a55bce643220191137c83011e283bdc48826d1c9071822f0b444745cf914c79a1b0000f08),
(0x1430e6606061e3c30ccc606001c03b018060c0f7800,0x88007207ad4801206a01c02c03c04c00c06605e096006b06c92d3319546891078c08c04de35802268d4773c89191138b03211d6a9313328dc459963610b23a9114b2465a930244b3001007)]

set_option maxRecDepth 9999 in
private def d19_1 : Ds := [
(0x3cc03e6000066300c0cc6060784f0bc1e0060cc61b0,0x1cd9ca307b16a4a0e6290620800021e60104103902903503d00e01601e02600602f03304b00358320e708a160648e62c41311dc89040d73c292a8c2810738316849e4a52571708801b02980d407b1ab2393050c0f59d8e239a05144f4c0c1314116b9013bc4a4c06c5be60711ca4856c04db012d811b9328444a010f0c),
(0x143c3e6001866300cccc606180700bc1e0060cc61b0,0x62e728c1ee6a928398a4188200008287840a40644d0084891a100d40f40380580780980180bc0cc12c00d60ca06c5e61202e3b9a204d4681429680ce43c30114ed038d0784e2515cd028a27a6060ad888cc65918e43a0a368230599ec596330a247308c569c417c50e020f12198098cab01120a),
(0x3cc21e6006660bccc3c47e0018c3031980102001b0,0x3501102d01900600e01601f02304bf830033831a08c99e26848a11190054e27495c20b4aa9262701d030b0b15488684a2f391d36a06740a6553992098c55050704d2c110708a0ef98192000d08),
(0x69022a8107e10fc00f305989e23c00c061830001b0,0x27807a03202203a06a05200c01c02c08608e097f060071072888cf0cc68815e373251005a4808319be48598b0315323a06222a60524882b4ce38d0629e4254d3108c91541c569a5331507909534c425311528a5001ce0f8c98222c7308c928a4d053e6500100b),
(0xaa022a8107e10fc007305989e23c00c061830001b0,0x240a406407401803805810c11c12fe0c00e20e4323cc56860988c8f8b5c59c81083d6c909d16cc26284f112a60448a6444e154a601044b64a0089df3298e89095104c307c64c111639846494526829f328451920d03be65000d0a),
(0x330e1986019e0f30cf05f800630c00e070000f7800,0x240f40380580780180ac09c12c00d20d6c018477cca141611325409bd920880341db372c91816407a5aa338a6831497a012398ac3a54b982088c9cd50e137a4895147089dc8348a6832497cd7153a518114d9bc69000b0a),
(0x100562a8107e10f800f305999e23c00c061830001a0,0x864622e22a00340b40f40d405407409410c11c12fe0c00e20e0c7ae229c9a171060718ad8bd2a511c978e456c40c0ac4e7a227041cd2020b530727b1f058dc100a2d5c98d41e0970a66524b32222090cc82c4ea0c8409ba0f6cd839122b7106083d4c4c5af8c0241b0a274d905be626c5d20c9cd8288b8b13300110e),
(0x680e2a0707870f0c0cf0660f82f0030180000f7800,0x1499a35e34a00481a80300700b00f023821825801c4190728ae0861e6f004627b0ed41160089a41a58a3ac415258d42cf3010719320859e6f7c22c3388d1c8a008d4b621a72080112d076918a1b163041e16888e3a2514988a1ccaf8317123a4d98ca68c948825d338c8b64a028826f000f0d),
(0xf302798019862f0c03318180630c0c26160c0c61b0,0x3903102d00e01601e03500602b02704b00348394613190a933d4323a074822d429c3221a0531303c08379dd26c5204a8617224c890e861c4a4826b7050770d2a6cc0c240837494f98229000d08),
(0x98c22a611f813f001c31618198030301860c0c61b0,0x6204326802203205a00c01c02c03c08e08609600710632364e7b233041ae00cc52418b7a40159d066144a49d0a105855c806281a17a60b138a0525c60b44f598ae6a9704be603a13250991980211464a4412f99df06ba44344b31907193a086b26f000f0b),
(0x3003f061e01e00fc0c335998663cc00201060cc6000,0x64001901104500600e03d01601e02702b04bf8300348341dc0914666a62a48cb0121872050e21e6a6c803498ac9094b9c429000f04),
(0x16802aa01601f803c0f0078099a3333198060cc6000,0x640f40180380d405807810c11c12fe0c00e20e5139483808c808444981b24c46e24a3338dcb1050323a403c50262e062be274cd52422077c8ac9ae2608951499d2980a3231714364099d0782e3279186998b04c64f128f3000d0a),
(0x300cf186607803f000cf66180640c83c1e60c0c6000,0x121807248008201c03207a06a02c03c04c00c06605e096006b06c5aa699190571d123cd2a1ac916255271d712b50c340a15b0137b84c5a42e322075154970247321ac8a9c99198d9c4ab001107),
(0xc3e181e6066b0cc0cc666180700bc1e0060cc6000,0x128112913808a01c05202c03c04c00c06605e096006b06b6147240a0131d2a03c836ce21818ae9098d9c42b3c9115960e7b0c74419128cc4049103c88b7ce23619c59098d9c42b000f07),
(0x1ac02ae01061f003c4334198660cc3c1e0060cc6000,0x3206a878062678042f38f2807a01c05202c03c04c00c08e0860960071069501641366f18520228ed0bc43746450a0e620a030246c6a84f091c418a60545d20a4418c98622c7329d0e8be0430da53157279c48082041b5d242a2099cc55b242845f309d11938906966300140b),
(0x30ce6066019ec30cc0ce065e03c003c1e60c0c6000,0x82c0317a433c89c4048a490c02901601e02600e02e00603703b04b0036833cd126b86a20925328300396d4bc83021828cceb0ad80788659982441c609444a0912f02d8980cc48964a4c10d8cde772930919af9c4ae001408)]

set_option maxRecDepth 9999 in
private def d19_2 : Ds := [
(0xbc020d190a9913310cc78001e03010d0660c0319b0,0x8a44bc93c03102d02900600e01604704304b003803105f3731b0902308bda530a617484141e125c5936c1f12882e9198d7b9a0898490c0b11064e81e6d63e307ba450cc4d3460f309ae99432000e08),
(0x1430ee18007980c30c0f6061e07c080c0660c0f7800,0x4532863c51454400e01601e02600602f03304b0035835b20f918530c4ac5c22628a617c92a00cc5448ed8b1719087099824000f04),
(0xa80e4a0707878c0c0cc6078e02c00301860c0f7800,0x18b18500c403805807811c10c12c00e20c647ae3204d8782d8073ca1808661be246a200648f08be4530e64635f08b24622c732906f4424099d71000b06),
(0xb00e4a0707878c0c0cc6079e02c00301860c0f7800,0x1e81299830a00700b00f023821825801c418c8f64a209ad101be246a200648f029a2b6347273e117c8a61cc8c6906f4422099d92000c05),
(0xccf00666618303cc03e01d98330301801e3cc6000,0x4500961c90c00e01601e02602e00603b03704b0036835b200920510ccec58c128890121dae8c9437cd09235cf348e999628000f04),
(0x303f00666618303c033819d98330301801e3cc6000,0x29e004c9200700b00f01301700301d81b825801b41b9a98cde34115289dc81b1e09356f3c9062b8114c1cd246695c98351d11649c09aded000e05),
(0x6222218908270b0c983381b020600c0e06020c61b0,0x8287a43b802503502901501d00d03903102d00902100604304704bf8300380320d2f52e6e820045a9c91cdf140070521d34b4923965134c2f3b96220dca782099b5702250f629a38cc52095313ccca58827930ca8cc05001508),
(0x42c2080f31a10b0c983381b10048030981880f7800,0x16e22a1eb0045e900740340d40840e40c40f402405401810c11c12fe0c00e20dc41b6537c4103c24b4b9e18a87338832031439a0831482c3c00b9905208d303cc8a590ec900710cda2001506),
(0x2aa00ab140718f18cc0998981c3700182080000a0,0x72004a33034124851071003a02202a01a03204205206200a01208608e097f0600700738adae829ec348061254542c2474e122c5c730deb5156e21a4298c09119050c4f370188208678866d028c410cb10cd60001707),
(0x6a200ab140718f18cc0998981c3700082080001a0,0x48408a04c05020201e81298420400880a80e80480c810806814818802821823825fc1801c01a8ae584d31c84024103898eb6a66113949048d379522320a189e6e004453b8127cd49001905),
(0x130c2067819e0c33033099858630c30180060c319b0,0x4c09000260300c40f40380580780980b80180ec0dc12c00da0d079b88363566935d19044899d906c5c23b24b82028734f392c8c88c301480988daf539b19304899d61001106),
(0x30ce067819e003f0333999d8630c30180060c001b0,0x24003d02103100901900e01601e02602e00603703b04b003683939b044e2479c62081ea4ae6c340ec5a020695d1314064a0e21a98441d63315c46b00b601e8385c22c5ae8a2125918f3b9b19310f9c167001108),
(0x80962a2115811e0d988101a0180c030c0603ca7800,0x65065802ab3007a03a07200a05206204201a03204a05a06a08608e097f06007006c68de804ce649071088ce43c9381cad5b01254de69c224705e3918453b14d34d72780c55b5478326e01ccc534b15cde0001607),
(0x67c00fe30ce1e1de070cc0cc0781e0c0c0000000b,0x1e42e401cb9049401ec8c40802082482281101500d019009005803807801841fc1ad4c44802805b1088a3424eb31263134263a8ab64c4130dac22ca75044d1ad4649d93001605),
(0x1f002f800286600cc00f1860783c00ce671e3cc6000,0xd104c0ce05100380580780180ac09c12c00e40d4983e481cd9139070649409be294c0ea8c9e472067441d25026f8a48383e4904d91529302224f9b0f1000d06),
(0x50cef80028660ccc30f1861f83c0002011e3cc6000,0x4983203c601680700b00f003015813825801a41a5478ce06215124c4ea848c42a0710a84728c044994914664348a119d11349209960a000d05),
(0x1fc00fe00ff01fe07f9f81f83f003c1e1e0000000,0x1601a02202602e03204603b03f04300370373e305b5534c98e845ea4b26d9220f74512625ab53e0e8b1aa5a672000c04)]

set_option maxRecDepth 9999 in
private def d19_3 : Ds := [
(0x400cef80028660ccc30f1861f83c0002011e3cc6000,0xe5901d02432470cb04d1a116500380580780180ac09c12c00d20c839416c501337a9238ca02404875261199c861c90a4c23321c4890d2a246501202398451494c498c0a001206),
(0x140cea066061e0c303f01e0199f33800001e3cc6000,0x15124900580780380980180bc0cc12c00d60e519b1072406a5882023da91a8ae280cd41c500a9f289c705a5ca4318b83e4874db13906e6c98098a2b000c06),
(0xccea066061e3c303f07e0019c33800001e3cc6000,0x4ba03dc49e00700b00300f013017819825801ac1ad91920e3991505b224849531a1cb89c70629c9448648aa4b04d2e631719290399127000e05),
(0x50f0300668780003c0cf1e1999f338301860c0c6000,0x2901103d01601e00e02600602f03304b003583848936b02e10d6324e4b609a14412a0162f14cc873171239a881de362e2d20df271e083bc690c44b5014049a2f09448718a05044e9be0941e2920de152c08392220b12b1802228250511261ad8d8c86e9be04000d0c),
(0xccf18668780303c0cf1e19e07c08301860c0c6000,0x93801193c00e01600601e02602f03304b003583315209b82d129ec5c06e68a61348c514e0153120598a06882e63d3062e0d11873204ac8146e6864232d078a4837855202d9014866985a4000d08),
(0x1280e0a1706a305a0055181a982c0030081e0875000,0x2020ed18d1cd1af1a510f08d1ed08606714e1661cb0651ab0ad0ec14618822324324e00640840540b40f40e40440c40740940a40d411c10c12c00e00e4534db148d6838deb04c4d6160171a4d4ae0044c886454d74c0783e4d84563315c499a4d822249acee002806),
(0x1a80a0a1706a305a0055181a982c0030081e0875000,0xf28b68e68971078468f68f59118620760c40b70f41030178b3051904001a03324003a02206204a00a05202a05a06a07207a08e086096007006d848688ade434d078a9a6981922ac8204dc33060941a514960a6ccf08b50f64a661b9a6940f15cc85404645b0127cce2002607),
(0x1aa020a1706a305a0055181a982c0030081e0875000,0x91c6947248184a00bc38c5b859893401503902503501d01190802d00503104704304b0038036c4a81ccf0349e8345aa3c00e994011114359d2f63d8a0450168a6e398ad4a2249280642a203b9b3494cd940f15a08598883900304cd8b001908),
(0x1a80a4a1506a305a0055181a982c0030081e0875000,0x2431eb08d2021af0c402b1ed02c1e802f2480036060e300662600740440c40940140a40540b40d40e40f411c10c12c00e00dec72270045426a0072b1c67a5aa320aa944134b4f2315136a6075c4237b1608926512c8204dc33060963d4244c30045c834a292c14d99c2322d8093e6714a27199a58051300210a),
(0x1aa024a1506a305a0055181a982c0030081e0875000,0x3ca34e0583583da2de4101460ce04849a00a806b48008c8401681e81a80ec4c002818823821825801c01a0ca044e96ba652a15101e6d7a4c3695719020f398235824911de42ac89900461cdc1336503c5682166c7a848986008b8a78b5489007330883900304cd8b001c09),
(0x1aa024a5106a305a0055181a982c0030081e0875000,0x159168d28d39268d20d60769030d78d58718d7001a06b21002a03b11104000a02206205a07a08e08609600700621bd718024164d263cc089388550da72164c58233189847866b8440a401c53326f3a44408e72041895846b049223bc8529d209982d5490b2264011873705ec8a8629811008823900914cd8b001e0b),
(0x1e2024a5106a305a0055181a982c0030081e0875000,0x83c79461c0907288b40ac81838c03900902502900d03501501d88882000501103102d03d04704304b003803494d202a615a0ea498123a02e9944408e72041895c5ec1360a9850308c8b6024f99c411ac12488ef215ed4327100dc5835887ce201b8f029e41326201cd4b2264011873705ec8a8629811008823900914cd8b001d0c),
(0x1e202685106a305a0055181a982c0030081e0875000,0x20408920f18a02c0a31691c91ea0e31421461ca00264a1a51a70ca20600340a40d40e40540740960800140440c40b40f411c10c12c00e00d7020dd393c466882e62c8a1bd204a8f30c9023162549a6742e3202861611e29acf100883900304cd8b59132008c39b82f6454314c088054549a2704d0190823900914cd8b00250a)]

set_option maxRecDepth 9999 in
private def d19_4 : Ds := [
(0x10d46474521e90298055181a982c003018122895000,0x49031c2980463562c6012ade2c435c30601c88230e2dc2ca016a1830401aad22c2002b023d63d83da0c43dc39e01e821823825801c0189c9342689014b0bca099d6c4c54a4be603c0ce0944e42a534c0066466b685f238e0522c50185d190268301432ba6969d646ba32041e39a4c0509c599d685980268d327148c4004d1aa4e3908c1400193dc35119288a0d08dd300240d),
(0x11446474521e90298055181a982c003018122895000,0x3960983582da48c3982cc2c62dc0c22c41de3da1963d824e15400a81081280280480680e80c81481681881a81c81e823821825801c81a0e61a4b20b54001caf1a14c099a272993920803402b7949348c108ad20705e6808a43a8050bd1333124581e32b62e3046d302475b0b3438460490b6266a612127c44d7066464a228342374c6801c8c348a26a906901c764d2200240d),
(0x114464a4521e90298055181a982c003018122895000,0x2843583dc39e3d831a3063c83900980584503023d439831e04e3ce49430431c2da21248e09024e19400c80e81280480280681080a81481681881a81c81e823821825801c418086715a27a86b9ad22784c47160274d6834004925a33b271410059315088a6f405d2138c09296c4cd083c5856c80a98d478b0af9011309d12331b302a23002e09),
(0x2b024a4528690298055181a982c003018122895000,0x3a44242a832804304701901102100900d01d02502d03503103901502900503d00390389d03830a16aa613be6c516090454883122880f370da5880f3648c8001704),
(0x114464a4528690298055181a982c003018122895000,0x4e5183dcd62d4941cc520c410000802b02a08638550d60260868012160e78032e60938d40f50f38340150a7001ac7800af6013854114002a04a03a04207207a05206206a08e0860960070068148cc54c03839a33b27141005928272c1e09a5913a2466366054467449866c00a98e0753e514cc286414c8b9019bc52012707),
(0x1280e06a34a5505a0055181a982c0030081e0855000,0x9386342986b06948a051819c72873c3b009039863828c6bc7b462002100d02501d01103100900502901901502d03503903d04704304b0038836c50e83e5330d865a64271633010ce58a5104d2d2046c790105cce27b1d36a05050228349a93c40e995a32be50045679b9664c480989b2002608),
(0x1a80a06a34a5505a0055181a982c0030081e0855000,0x1110160f68d38c68848328468d28120730338158460b78b6914021924001a04a03a02206201200a05203202a05a06a07207a08e08609600710716a1869c08f939003958e33d2d520c9048ee6aa6508dec5820499446708115a9a9990011114359d2f61ca90490a6866668caf9401159e6f63a6d40a0a045a8844f279985984645b0127cce200260b),
(0xc0ef101685105a0055181a982c0030081e0875000,0x3921c602182381a81c80680480881882581281680281e81480a80e801c81ac890442e19a623aa088a586984ab2262014c66706456a073340eb78443881704cde4001405),
(0x1906e047007f0a6025418630183c080664ea800000,0x9ca307b9ac5a928398a4188200018141440640a408402404410c0e411c0140540d40940340740f40c400e40e4c892091b8b3425108ba4722e6c4323024a6e3952d788127058b99a4c712093466f40c462841254de4011206),
(0x60c2e047007f0a6025418630183c080664eac00000,0x4a71835ee62d474a0c4194410000c01c0633802a05a02204204a05207a01a01206200c08608e097f0600720714260a94d6c21d11548f3241255882d794cb1ba604c24b8a9c87ccea8c8e940e1322c41238a0936633464740d3022e6a011207),
(0x1906e807007f0a6025418630183c080664ea800000,0x139460f7358b5250731483104000402828bd201480c81080480882181c82380280a81a81280680e81e818801c81c90c8122d9b8a96bc409382c5ccc321851902616150c8c0929b8e54c9912412671668011305),
(0x60c2e807007f0a6025418630183c080664eac00000,0x94e307b5cc5a8e8498851882000200380dc806700a40b40840440340f40940540240c401810c11c12fe0c00e40e2938d12612705215191e645a4b05b9f268533800524a0ee845ea9ac41238a09366332a513a5035cc90011306)]

set_option maxRecDepth 9999 in
private def d19_5 : Ds := [
(0x1906e807043f0a6025418630183c080664ea800000,0x2728c1ee6b16a4a0e62906208000a0505100981889801904b01104303904700501503502500d01d03d03100390369a4263e602c1c233da30c8ae98248640916cdc54b2518112674c68011304),
(0x4146e807043f0a6025418630183c080664ea800000,0x3900d8016c0c02581a80482182380280881c81280680e81e818801c81a249241ca9c56c7b9a658a0164c02080ca1ba6f2164983a28591f36424c7a1265ce2e001305),
(0x60c2e807043f0a6025418630183c080664eac00000,0x129c60d7b98b51d2831065104000500701b9001a81481081c81281680681e804818803021823825fc1801c81882628c0d54de4426115c98a9b8f24262b8126a71c41238a0936633260743e517326b011205),
(0x1906e807047f0a6025418630183c000664ea800000,0x93493c2b001500504302902101103901903502500d01d03d03100390319541310e29c40233da30c8ae9810984d92590ee8c9cd7a20249a6c198450824a9bc926389049a337a20c435323be71732497a2036ce2e001308),
(0x1906e047047f0a6025418630183c000664ea800000,0x139460f7358b5250731483104000602828bd202581481080c80882181c82380280a81a81280680e81e818801c81a5108ba4722e6c290c35064264c0e119a00c97323d0c8c0929b8e54c9912412371668011305),
(0x60c2e047047f0a6025418630183c000664eac00000,0x2538c1ed7316a3a1262146208000c00e0301102d02102502903d00d00903100604304704bf83003903105af2996374c088aa47992092ae284c1529ad843c5325416438e68945474a0709916b9413143d4e99c41238a0936633464740d3022e6a011008),
(0xa0a20e0320670a6025418630183c080644eac00000,0x5c02385e3843c402180c81481680481080881c80a81a80e80281281880681e801c41ce1140e4e491e76bc408b82c5ccc78493343d438ac46238a18b6630082f1b8d224da0001705),
(0x12092421320670a6025418630183c080644eac00000,0x18b8400c94e3c401e812c4401a808802823821825fc1801c41a2504c4ee5126b105c479a639340613c6e0c493682505a9c9890f344a2a2ad1368a07001105),
(0x47023079061f01980553018e190c3c060182011000,0x12c02901d03102504300d00503504701502101100901903902d03d0039039398a34de2241662b4104116399c418ad27901534496e82a269b04f001404),
(0x1c6023079061f01980553018e190c3c060182011000,0x114825847047803ab28140558768758f58b78b08828b70808b60b38b10b30158810830578508b5007ad38e5865806a01a04205a00a02a07201203202208e08609600720672996344032680d02a1933b9b25926a6046e2bc5222921988127b86a485e224dd1180a66820722c7341d0b880504ccc13160d59d809c90e7b1aa04133590418a56750272418eb801126cc45002d0b),
(0x4702e301061f01980553018e190c3c060182095000,0x3d602582381c80c80e81a81081480482180681880a80281e816801c81906a0c6409a582532445ba201cdf19307032a645964b2bcd00ba71618eb801116cc45001305),
(0x122124885280708a82151e032188c0001e60c055000,0x29200480680a81880e81281681e80281081a81c80c808814801c019c8a120730ca003b9009bc8b141318159248e6f518e4105009aa4e1b4a1881f264d63001205),
(0x3c321987181f303ccf079800000030d861830f7800,0x68c53870402988c03100e01601e02602e00604304704b0038035806c52446090a1101a321e685b80b484c52206a618a7801285498f8c1ee3265369547414cd7ae0c049e5819ca90111494cf4460099d52001108),
(0x3c32181e19e03cc0cc3e61c0000030d861830f7800,0x41f3945cd62d4941cc520c410001c03c3208af88023050033228f3887920806201c02c03c04c05c00c06e076096006d06a4946c5b88d301e20827040cf2208207b0e39c1688106f53813125a95360628c047450703cc50c84b8b9b1928d09bd25011507),
(0x10ac282e101e7203c03f07999833c10d06183000000,0x943801900600e01604704304b0038836c22c9b88b1aa4628547411e310041430a33916600c92689900262160e24585a0848420b112882671ada41aa5104d2c8464c1408b985a3000b08)]

set_option maxRecDepth 9999 in
private def d19_6 : Ds := [
(0x8332599807980c3c3301f8181f0380000060cf7800,0xe40a54305024d1a300f41140380580780980180cc0bc12c00d60c226cc0382a4e23e0d5c4ae3301220dcd4301311d6b63d1233a678156c799b03ccae919e54496099e0c001206),
(0x2aa00ab0c0788f01c367818790c30060082011000,0x4a08a892872c83c0350250b41884a80903a400d01d01501102101902902d00500904304704bf8300380350dcd30242994879a20179a455a5670a0ac798520362924a02729f341de958a0164c026a5400c4737902938de29b64802886114710cdc0001c08),
(0x6a200ab0c0788f01c367818790c30020082031000,0x22081054114812041001a06a40801203204a03a02204202a05205a00a08608e097f06007006113da704c72424e87ad2011a61629241b45309a201352a006239bc841b9a654133280224a00f22e6d38d412a41234da4001907),
(0x40a614290b818ec0c4c78105003012018060c21930,0x122876007a82006a04242927092803a04a05a02203200a01a05202a06208608e097f060070070690d308dc57c4cd8b8e8096044aa4573208124735250e588a134808698850447371d0549d4690e6e00c85620f05ccc0001907),
(0x532014f0c0f29e1598133ac386060040800003980,0x1650471210024e100740640840a40b404401803410c11c12fe0c00e40e11635d323ca790828324723cd60538c201e439b02110ce602553438a44416d346604844a59c724ccc0001306),
(0x54601590c0f2e615e010fa338181800c062100000,0x820c20a304400240740540640840940a40b401403410c11c12fe0c00e20c8e508a090e6c085e2380715cdc67094520e618c80a20cae14c2890043310e09166f0ace14bc116cc46001406),
(0x10560781c261390d68c0b98de1200c0000630001a0,0x4041ca00c81c88c20c01294402381480e80280681680a821825fc1801c41b8462a4f30c64030caf02628984864b8402c83379d2641c65906640044b800f164caa001405),
(0x10a42084bc91d610423121624c3001210ec01823080,0x39a48400481a80881881c81480c81080a816802821823825fc1801c41ce47204c91c60b624ed9401371a2813d4b1c433200620ad4093e6c445a76161253a69001305),
(0x4833386601186833003307999e0fc30f870000001b0,0x115a424c18f04b16e003805807801809c0ac12c00d20d504ba4f22c6669060716074a0cd4aa12734d379162094127a18732d2a8196f1cc8d914d02492098dea000f06),
(0x12b0291998587c0c02c34660198f30f1f80000001b0,0x1eac611601080700b00f003023821825801c81906042d8599dcf84a2b2ba63499a20b64a49a65046516a60e14c255c24e5c5a498ca96964930a007442e2ae041b4d10488372cd204d85814cd14240985d1000d09),
(0x20b20acf053f015c02f0c3b0189858030c02100000,0x9ca307b9ac5a928398a41882000401300c0440240f40a40b40e40540740840940c401803410c11c12fe0c00e40d52415f11343373a51541a85966f3cd3232c2d10e0f7422b931534b64a2a1b113c33708294187224ce0011306),
(0x2292801d0683128414522a205b000f10430a021800,0x139460f7358b5250731483104000902610c1a21c3dc02180a81681480880281282580c80680e80481881081e81a81c801c01ba1288a6542ded49d8554c7203e2a6bc4c04d124b9614184389267040ab24dc678e32011605),
(0x1003a4c210683128414522a2079000b10438a021800,0x2519c1ee6b16a4a0e6290620800120114979c02100d03103900903d01501d02d01102904300502501903500380332e0e1964044c919202c6cd2781a06736482466b64a2c4a1b309e06011304),
(0xa2c222530987128414522a207b000f10418a021800,0x9ca307b9ac5a928398a418820005038055c41ae0025ca0ec24d1af08200d5a20c314900c5e21870a924b00940e5e50af14e20a20300540f407411c10c12c00e00c6b2024231cb30b54f131d344a0020d2129a6b9400e5310f6cc51801623c801892681946f8013134ce4012006),
(0xb0c222530987128414522a007b000f10438a021800,0x2329c126215037acee635411000140e0156bc68888c6241bc41830c7906b002978861c03902553880c91092003500903d03101d00502d04704304b0038036b9ec1020899144315691b8338014291da8881f30b1f04b9530162d1bca99c0f20448e5310f6cc518012483cc3901b328907900316cd6a011e08)]

set_option maxRecDepth 9999 in
private def d19_7 : Ds := [
(0x1254222530987128414522a207b000f10438a021800,0x2728c1ee6b16a4a0e6290620800160e0157103380356bc68841830c03972853888c92804704304b00380340820928ee5cdaa73c4c68d11801ca621ed98a3003d90725510166d190d00264f984ab18a400c4d33914d7400c926687946f8013134ce4011108),
(0x1c02a22530987128414522a207b000f10438a021800,0x94e307b9ac5a928398a418820005824a86519c126215037acee635411000140586194e307b9ac5a928398a4188200050145846f0015861411e714900e4430c300640c60a0054ef00460300940f407411c10c12c00e00c084b4ac0b947318654ac900c9c03ac62944080966a430ed14432701ae63d0080a66518655a4930ca00629c8844126be6349a00249f30946583cc99823223149801f274ced03180a),
(0x1a022141903a149044150ca0b83c0048065030341a0,0x14114910c201010dc21461e61c800140540740940440b40d402411c0340a40840c40e412c0f406400e00d9058da17a882986325cc476951010648696209ace89c5f22886e0a5c669c8a9a63000d66801f264ca4001c06),
(0x1a02200e5065949044150ca0b83c0048065030141a0,0xcb0cf011c10c0440540740940b40d40140340a40640c412c0e40240f408400e20c500b5125cd853c58f1b90b512130c2428ccac42da3326602496553e019444d4326759949390126cc6e001606),
(0x1ca150b065949044150ca0b83c0048065030141a0,0x1248669268f70e7809608602202a03a04a00a08e01a05205a06a03204201206207207a007206c9410d9bd4e586707b8a261e488bdd3149116193080a27595c16be692394f34c72881e62ad238905303a446be2a83133001907),
(0xc18a150b065949044150ca0b83c0048065030141a0,0x4e5183dcd62d4941cc520c41000301a20ad21220530b31261248679208870658c70879078c7862881005ae40260c10e7804a022f3006204207207a01201a05203208e08609600700639212c5148f0cce2834a1702285c04d0ba6b432271160b385e08a1a67348704533129637b0a22064602ca27ce00918317944b9c0123222f588b3802466446f225609166c3192e7a8111cce401250b),
(0x1808a150b065949044150ca0b83c0048065030141a0,0x1248870c70e6066800a02202a03a04a05a06a04206207207a01201a05203208608e097f060072072984aa4412760c5132dcd2c1e79c83042e67195ac8090e29d9178670905a53b22b44cc4729e998db103cc55a47120a60001a07),
(0x1a20a150b065949044150ca0b83c0048065030341a0,0x2538c1cf5b1a34a0a6391420800180886594e307b9ac5a928398a418820006018316728c1ee3a0aa231a65a46208001a028459ca307b9ac5a928398a418820006800395c412808c0c70e61a61c62410ce0cf00740d40540b4095e600640340a40840c40e40f411c10c12c00e00e533b4b152c2982c4e819ed2b0116988e5c542049f0104ac59de86cc50415cf0c4ec9c0e20c668915cd1816f088c82158f2b9064c062880097b8661290523ca74193018a20501ae08888330e2839ed8a16c3cde022d261158e19c506942e0450b1160b385e08a1a580a213be4b44cc473d4088e6d4992353c1274ca4041c12),
(0x1a20a60c5065949044150ca0b83c0048065030141a0,0x467283dcd62d4941cc520c410003002a1723906107103885000aa09161069079140c50938628678818f2002b150f3065836002205ac1806204207207a01201a05203208e08609600700638b0819be4b42a01134a7649689b02b68c9050a203880d285d0321628058742dcd2cc258225110ceb9c02b909b139593329272024d98dd108d925a20a2cc091a9e64382520de9214115cd0601260b),
(0xd0648712253128414522a207b000f10438a021800,0x3c400c82182581682381081480281281880880e80681a81c80481e801c81cdec2c60919d5220cab482419bcca644ed4c0089be30121e793263529f169d8204e09001405),
(0x1c02a49612253128414522a207b000f10418a021800,0x108ca613116c188a7721aa4bc000a04950818808bce4581d2006c4801499800a9c43c604e012a0405010a2540c408600280e81e823821825801c01b54c7a1d11266058ca72264181806281c3232684ac6022de531c29118ab04c684ba44545f04b0529b4f091d8b2c66a1a0f1849ea9a462631474c2409bd11011c09),
(0x1cad105065949044150ca0b83c0048065030141a0,0x3cc19a19c29819e49600e81a80880a81281681081881c81e80480681480c821823825fc1801c81c02259cac8b513931e37216a2426b685919088084cca49c808b663724837a8d374a20001a05)]

set_option maxRecDepth 9999 in
private def d19_8 : Ds := [
(0x1808ad105065949044150ca0b83c0048065030141a0,0x3c83d249628229819a01281681080680e80880a80281a81e81881481c80480c821823825fc1801c81c82838d508959390c3164ca45a14a3112d744e3981261bd449b8b104a013ada899591001b05),
(0x1003a71412253128414522a207b000f10438a021800,0x48e49c02181081882380c80681a80281481280a81680881c80482581e80e801c819467881f022d893aa500c5824266c44946740079b5e93c4055126c18df121ca204e09001605),
(0x1011a71412253128414522a207b000f10438a021800,0x24400840c40540b40a40340740640140940d40240440e40f410c11c12fe0c00e40c2459a33024629457321c52196016a90263a6f0c80f49e202a89360e4e43173515b030df121ca204e09001606),
(0x2292801d2253128414522a205b000f10430a021800,0x4a84387b804b04300502501103501902900d02103100901502d03d01d0390038830b524548c20466b0a0c21c4933814794131131e19bc52511d001e6d001604),
(0x2312801d2253128414522a205b000f10430a021800,0x25421c3dc02180a81680281482580e81280c81081881a80880680482381e81c801c4198292466058db241c225cd50044676153098d407c42d491533081193111519d001e6d001705),
(0xd06e0152253128414522a207b000f10438a021800,0x90c93433803103d00d02102d01903501503900901d02500501104304704bf830039039b4867c82c489c61952b244339016a3c0088b8a114e025a8e38c9e86b8487824c991432c973810e67c4ab938668027120d6534220990f2001708),
(0x1a02202e1150b49044150ca0b83c0048065030341a0,0x14622d0c30ce0cf1e21e800140940b40d40440740540240640340a40840c40e40f410c11c12fe0c00e20d716104d1c1e19c8224362551d739c9a758a053442933c6e24d45800c4729e998db00458f1b90b51053001c06),
(0x1003a4c212603128414522a2079000b10438a021800,0x42728acc40b06249da8728af000240231339460f7358b5250731483104000e008a480480681e81a80881c81480281280a81081681880c80e801c019cb37a93000e4c32e0e1964044c8d931098a82e99883484a09ae2f3424862dd129e66021105),
(0x11c246c1150b49044150ca0b8380048065030341a0,0x2411e21ee24222d012c10c0140940a40540340640d40440740240840b40c40e40f400e40de3594808a66c349039b229129e1105b13ad85902662394f4cc6d801e622563815d3049827862e1cda8001806),
(0x110d24651150b49044150ca0b83c0048065030341a0,0x139460f7358b5250731483104000f06882c8249231e1cc00ab4c44645e44e004bdc006bd03d8018bc448845a01081eb8401c823821825801c01882c6a22b3827278d65202698b0c70a053901a55443111d8d2cd0b910c04b5e38296e888333c8b05a1a679169040b370dca69c809266c3442c434433cd72225ca79a439c0067a4a40417370e423b511831d30c84d3b23043a61011b0d),
(0x50c246c1150b49044150c20b83c0048065030341a0,0x1e21ee011e24012c0940740b40140440640a40d402405403410c0840c40e40f400e40c8e32a09049af9b4a23ae01302336ae2c28a602402f1aca40453361a4f741022452c9b2430be2a14c88001706),
(0x1a20a4651150b49044150ca0b83c0048065030341a0,0x94e307b9ac5a928398a4188200078221a64322f12312f08f20200b62700440540146622d1e600640340a40840c40e40f411c10c12c00e00c8030dcb5312d7c42b10e6d432450246a7990e09489311ea1c0ae9000931de3721442812e7a8c21a0e40394d41cc2224258864238e0b44cab8c9f009862984b159c430490d12e25685e0830ee324e4041b37a9710c84d1c0ac9992353c1274ca4011a0e),
(0x110b246c1150b49044150ca0b83c0048065030341a0,0x9ca307b9ac5a928398a4188200080344150f10e1aa24c24918f1ee1ec22800158e1e200540b62422d00240640340a40840c40e40f411c10c12c00e00c48905276022e2c4526166d78608591e0888cd1c1862006e52e6f6a58142a32034629bc6b290134c58603cab48c440a0c760412435cb50a47415c90c04a990061b94f62d2d1322d44d6e0be515b1af206021cc2828a71030e3919e9290105cdc3688b10060c91d6a71da9048934184d9403172cec988b18224b3bc33011d12)]

set_option maxRecDepth 9999 in
private def d19_9 : Ds := [
(0x110d246c1150b49044150ca0b83c0048065030341a0,0x139460f7358b525073148310400110688289e484450482004a4a002b1c49221e21c4883c444845a00c80681481081881c81e823821825801c0189013b2457023363492589c15022c2354b0c86e880061bd445b8ac4ae22641e1234b36b2440c5cb50a66029c3235e75a4cf4948082e6e1b94d390124cd86889700b5f22b26f1aca40453361a4d61051541c19912e53cd21ce00011b0d),
(0x1a02246c1150b49044150ca0b83c0048065030341a0,0x45a4483c43d000480e80a81281680280681081880c81e821823825fc1801c818a322cd617a1b0311ca7a6636c001920622a9733c63228602434735962b10e5043e61001505),
(0x1a20a46c1150b49044150ca0b83c0048065030341a0,0x2538c1ee6b16a4a0e6290620800220886994e307b9ac5a928398a418820008022166728c1ee6b16a4a0e629062080026028619ca307b9ac5a928398a4188200090023864310512518b0a608c20200b62800140562d0094660046241e600640340a40840c40e40f411c10c12c00e00dab944e5808860940f5a0e3099220c563130a893673894430c18f920091a9e6438252346452d9209a206cc8c845427496b2360c119f2045eb2320d188068bc8b1b8d14b2004988f50e057480030c874adcf2a8ab8c9f0098629a406515c3411e7010ce5a92c78db15c8ad80c4124cce49c808366f5188353c1274d69041d12),
(0x110d264c1150b49044150ca0b83c0048065030341a0,0x129c60f7358b5250731483104001406882ce5183dc741544634cb48c41000581a02339460f7358b5250731483104001606180ce5183dcd62d4941cc520c41000541808b110c10271210012278871108878c70c78f1002204b12114922124803201a05204206207207a08e0860960070069780624122671661608686964a8812353cc8704a49c44c83d04915692394f3486880124729e690d90011e018989899cb2280e0b0d248da89c5f2615c9088c973ce82160a000c37a88b715891302b44daf04a2f1aca40453361a4e690f062542999e45a4102cdc333d252020b9b86e534e404933619ca225a091e6c30de9214115cd06041e13),
(0x1860264c1150b49044150ca0b83c0048065030341a0,0x111121000a01312114802204a02a05a03201a05204206207207a08608e097f06007206e034ec1190a5844b636330402f92e2580e4223c338944b985e38224b941b1118242ccce49c808366f5248f1b8d354600001707),
(0x1a20a64c1150b49044150ca0b83c0048065030341a0,0x139460f7358b5250731483104001404434c672839e541c6462ccd4a84100044110b319ca0e7ad8d1a50531c8a104001104134c672839eb63469414c7228410003c104b2828c59219111208b30f18530330f3004a02202a05b12114803201a05204206207207a08e086096007006f490c81c0ae8826b24983805af8cd61148ac834719c0ab39a2d1264f491c364106880b11c9e90c1689bc645a4cc2c540489ee2a207244041ad866c54f90006190e95b9e55162b0be7240e020246a7990e094803a0ae484c253d232bd468911202ca33466083c327916371a296400f4946e34488800835bd468a592019e45a4102b5c32ae327c02618a66724e4041b37a9462352091e63711237a8d374640041c17),
(0x5c2d105150b49044150ca0b83c0048065030341a0,0x2021e62480cd0cf0c30ca00140b40d40940540740440640340a40840c40e40f410c11c12fe0c00e40db09c8d1111c75924b1b62f532137988958e0574c0d219508824e5cd92538686bc819992a1b8117cce4001b06),
(0x11c2d105150b49044150ca0b8380048065030341a0,0xc32490ca0ce24124200140440540940d40240740b40640340a40840c40e40f410c11c12fe0c00e40d23312717c8055012353cc8704a459e6d28a203402c929c14104d1cde622563815d30192a70c9379e20001b06),
(0x1254209875961128414522a007b000f10418a021800,0x1a408924a08d1af0811410621a20cd02904f00640e5c20c10661640c30046431e41ed22a0095ee00f52600d58d1ca14e011c10c12c00e20d8574c0889de65ad0039982985c5495f100d8699c8419a400c4534ad4d7440c9266878c229017034ce4002506),
(0x702203a128e149044150c20b8380048065030341a0,0x80480804704b04301101502502d00901900d02902103103903d0038836ae6609e20208a72ccc26c8090ad4e21a136c8114c0719314f44c81001304),
(0x702203a1465149044150ca0b83c0048065030341a0,0x2823c43d0025bcc02380280880a80e81281681a82181480481c81081880c80681e801c41860b8966c934628c04f0ae63935830c111615525cdca344049326968de68809264d2b001805),
(0x7428259465149044150ca0b83c0048065030341a0,0x9ca307b9ac5a928398a41882000b80e04412d411c2241001404405410c0b40640d40340a40240840e40f40c400e40c5062161995f2898644adf32aa406c8225460e5cd8e500e46a26961a0b645f20cda3132120ac438cded011406)]

set_option maxRecDepth 9999 in
private def d19_10 : Ds := [
(0x70228269465149044150ca0b83c0048065030341a0,0x24200d412c0b409405410c11c0640740340a40240c40e40f408400e40cf244151104ae9ad93845af08c82499ca792433cc0951a4070d1321cf2444b054dc1122502c42f38e62001306),
(0x7428869465149044150ca0b83c0048065030341a0,0x139460f7358b5250731483104001801c08a82016825c1a02180880e82380c81a80681480481081c81e818801c81bc645a4d22b2600c192144735a1ac9282e88c532360c92e2d788730a9c921c116cd06011305),
(0x1ce826946c149044150ca0b83c0048065030041a0,0x9ca307b9ac5a928398a41882000c80e0450c10224800c64d20400f50310a10110e22420d00d4cb10f22b0cd00340140a402406411c10c12c00e00d0c0c46a14a009a9c74c660919a853889682479b0cf1aca40413361a446457074d4f6c5ac9056e9a850011c06),
(0x5086826946c149044150ca0b83c0048065030241a0,0x81091c89004b04304702d03501100901900d02900503903d02103100390378d330164b220ce51d2d34888982488ba023bd5363251839047cd42001404),
(0x508e826946c149044150ca0b83c0048065030041a0,0x78873c7a043c40c42813840413c6044084380218908ac01502d81083403100500d02900903903d01904704304b003803231aa84c1272e2f1aca404133619079c5321382552e0c20a239bc2d53889682479b0c112cad040f3619e3225609166c345ac2060e9a84b002008),
(0x50c6826946c149044150c20b83c0048065030241a0,0x486354002c1a35801ac4801081c81ea02150023821825801c0199a0514249b9675860560a601c5b2445d011dea9b170610511cde16bc645a4d02b260611cd78a2b5480e5112d048f3619028c1d20be6763251839047cd42001109),
(0x7022826946c149044150ca0b83c0048065030341a0,0x140d409405407410c06411c0340a40240c40e40f408400e40d8d22a13005cb8b8f24193100a6a0c9112c15338c4f1aca40413361902844b261e6f0c9113c02e2aa62001106),
(0x702203a146d149044150ca0b83c0048065010341a0,0x8308f1e6011c0d40940b401405407404410c0a40240e40840c40640340f400e20e72788a8706298388a6a4f13326062e309b5e21902379a20249934ac23845125a9859b9468809264ced001606),
(0x7022886946c149044150ca0b83c0048065030341a0,0x56241e2001642007410c06411c0340a40240c40e40f408400e40d935904d1c5e183c6b290104cd8692227805454cc419222582a6718902844b261e6f0a9c921c116cd06001206),
(0x702203a164c149044150ca0b83c0048065030341a0,0x100901000a02a02204a05a08605201207204206203201a07a00710659426143ce91888b8998f981b01a9c74b4c824a6008e114496a616637c4cc2481382dca344049326968de9214105cd06001207),
(0x742825946d149044150ca0b83c0048065010341a0,0x9ca307b9ac5a928398a41882000d00e04411d411c2241001405404410c0b40640d40340a40240840e40f40c400e40d928cdaa81041718644adf32aa40886025b5122cd8e500e46a26961a0b645f20cda3132120ac438cded011406),
(0x1ce826946d149044150ca0b83c0048065010041a0,0x2063c811828221449621e49044821c01080881a99645619a00680281480480c823821825801c4191d29aa2f3a58d78d65202099b0d1634905ba6a149ca89d84981126c5ac9056e9a850001a05),
(0x7022825946d149044150ca0b83c0048065010341a0,0x4a7183dcd62d4941cc520c410006800742f4002a04a00a03a08608e01a05201206207207a042007206a718123910d9a6228150199d6c9062281e6b2b1b24a8d203868990f240a078bcb37062891e05709530c4304144c3cd72011007),
(0x1ce885946d149044150ca0b83c0048065010041a0,0x3d845a09e2822861d020445819a20221c21e21420630239e01ac4a41a016c9601081880880e80280681480481c81e80c823821825801c41bc6b214d24b2603289301d211b9a9239ea34c72380a89c0f1189e90c1927b66810e2b088a759a2d44c0f1912b048b3619476b8c08a6612320b905af88c53002509)]

set_option maxRecDepth 9999 in
private def d19_11 : Ds := [
(0x742885946d149044150ca0b83c0048065010341a0,0x9706805a03a02208608e03206a01a05201204207207a0620072070649716bc43984a89c0f1189e9098644adf32aa400c98d5c15388c4c945a28296e984c44b9407b663386028c9859a16d001207),
(0x508e885946d149044150ca0b83c0048065010041a0,0x9308347a029c1386046286388a463c38889460c02191c02531403101101d00500d02900903903d01904704304b00388371e33524446a24d3a82e34c51201ca248076226d4c5133c0ae0a64278d65202099b0c20b4eb044b3619124c4657414f9a9d2410f103269002008),
(0x1ce8a5946d149044150ca0b82c0048065010041a0,0x92040892443043892c40c43c8341a85b060413c5846ac13033401502103101101d02502d00500d02900903903d01904704304b003903088e569a2b44c044bdc334953580063852a10dae21ccd501c14cc44595e219a618240e2292d048d361d905c82d7c46298df24b16804e04002408),
(0x7428a5946d149044150ca0b82c0048065010341a0,0x9ca307b9ac5a928398a41882000d80e04412c10c04401409411c0b40640d40340a40240840e40f40c400e40c867826e59c72499237a88572e600c98d5c15388c506497110daf9860c92e2d788730b2418ae131286d011206),
(0x1ce8a6946d149044150ca0b82c0048065010041a0,0xf71241278810860b60871068f20350818879258b08f6066802a04206202203a04a05a00a01a05201207207a03208e08609600720641a6407a99332c8e94d5179d2c6b5938c8905096e089ab39a0564c0e534f220266645905c82d7c46298df24b16804e04002307),
(0x7428a6946d149044150ca0b82c0048065010341a0,0x8f012c11c0b40d401406407410c0440340a40240840e40f40c400e40dca89e4441a6c6988e7a9331c8e022a468b4679b1cd9322b83a6a105928b45072c930b24a0ba2314c8d001306),
(0x41ce8a6946d149044150c20b82c0048065010041a0,0x9ca307b9ac5a928398a41882000e000e858318816c10118e18f14818a08c06104b10218224b0025031811e222410f0075aa1ae20d00d50c1a408b1ac16d006410c11c12c00e00d0c0c46a14a009acc3784a41266078d322a0905826d3a82e04453218455b40681e6f0a9c921c126cd06012406),
(0x742886964c149044150ca0b83c0048065030341a0,0x4e5183dcd62d4941cc520c41000740702302125008e08606a00a02201a05201204207207a062007206f1a6602c164418649198b981507a9c74b4d122260149915c1d36bc326460d14d647044c8c1b242e6e0b24a0ba2314c8d011007),
(0x896886964c149044150ca0b83c0048065030241a0,0x7200098a489082402d01504700d04b04302901900503903d021031003903728e969a2444c0f1a4a4341689824c83e225b89344a082b0495ce2f001404),
(0xe12886964c149044150ca0b83c0048065030341a0,0x22400d410e0400b411c0340a404412c0240840e40f40c400e40e020b0b28bd135bc6b290104cd865388d49a2764c029322b83a6d78592845622366f0c84c7062f3ce0d001106),
(0x702203a164d149044150ca0b83c0048065010341a0,0x8308f1e6011c0d40940b401405407404410c0a40240e40840c40640340f400e20ca99190f980f01b88a6a4f133260690d102a6c59dc379a20249934ac23845125a9859b9468809264ced001606),
(0x702203a166d1490441504a0b83c0048065010341a0,0x11d411c200540440740140b40d409410c0a40240e40840c40640340f400e20d719b60c208cf0a4ca1b8137c9a46466d82d4220c2f9220e99623489ca235278999300de68809264d2b001506),
(0x742825964d149044150ca0b83c0048065010341a0,0x9ca307b9ac5a928398a41882000f00e04411d41209012c10c0d40740140440b40340a40240840e40f40c400e40c2c8a24a10e0d9bc69290d05a2600c9915c15368c4a234c07493361d815b61204c438b2427062f54d6d011306),
(0x1c6885964d149044150ca0b83c0048065010241a0,0x82492c8a404704b04301d01502500901900d02900503903d021031003903511ae39a4964c1278d68810534b24c83e225b87342251839897cd42001404)]

set_option maxRecDepth 9999 in
private def d19_12 : Ds := [
(0x7022825964d149044150ca0b83c0048065010341a0,0x4a7183dcd62d4941cc520c410007800742f4002a04a00a03a08608e01a05201206207207a042007206a718123910d9a6228150199d6c9062281e6b2b1b24a8d203868990f240a078bcb37062891e05709530c4304144c3cd72011007),
(0x742885964d149044150ca0b83c0048065010341a0,0x22914100d410c07401411c0b40440340a40240840e40f40c400e40ca88243179c629b940391a89a58678d2521a0b44c029322b83a6d7842c8c1b29ad0a132427062f54e0d001206),
(0x41c6885964d149044150c20b83c0048065010241a0,0x60c9282bc62013800589400900d2a078882403103d0396046b004704304b003883684e23022b9a8a6225c053db319c864a80e1b66f3a50e3bc512aa4093c6b440829a5845392d048f36184c845f20ba6b42251839897cd42001608),
(0x742825966d1490441504a0b83c0048065010341a0,0x2728c1ee6b16a4a0e62906208003e0381104704301d00501103502d00d02900902103903d0310039030b228928438366f19169348ac981815b61204c438b222836485cdc10c9915c15368c44538c06c8f3625910a8529b90b6b2427062f54d6d011008),
(0x1ce826966d1490441504a0b83c0048065010041a0,0x49021849a20220645621e0c821411821c018b4444801099600880e81281a80280681480481c81e80c823821825801c41b9a7311424ce205189301d211b9af1ac853492c9818b8c09308c4d9082559c106cd067293239111981af1912b048b36196c68a51040249b94d3c88698131002009),
(0x6302015900a750c12050853051054c18026b0360a0,0x31e31c41e00480881282182380e81082581881c81e801c01aa13920717ada4144ae0c8ef5cd328b8af4cc2b80a4f8c0495126174a0f70c9134d49001005),
(0x6302025900a750c12050853051054c18026b0360a0,0x63883c8bc02902d01102504700904301d04b02103103903d0038038cc2269cab931538b5453c048585f24cc901282e1c5d33c96c122057492234c8b7c0a889d4c7ae0d74c903387243d734ca0f70c9134d49001208),
(0x24920d1100a750c12050853051054c18026b0360a0,0x1061171278096c7808601204a05201a03202a05a02206a04203a06207207a00700716426f4982d70e0442dea34dc391c2568a6c5023273e301498449e7060ccf4b5c89c51252df03b9b32410b72a467cda4001607),
(0xa2820d1100a750c12050853051054c18026b0360a0,0x82473c93c88c04304700500902901502500d03502104b03101d03903d003803908e5785699aa311c24c4cc2d33e298324f704d31c5e16492784c43001504),
(0x18222318100a750c12050853051054c18026b0360a0,0x20e2091cc20b18600e62e00640d40140240960a00340f40440840c410c11c12fe0c00e00e30312534a9c3592111b8cf429338122a72c6879a72284f11316d4ce301bcc99b952241261ba327b264001806),
(0x182223181022750c12050853051054c18026b0360a0,0x3d241a31c45e40840c40e39841c48e49845c00880a80c81281481680680480281a81080e81881c81e821823825fc1801c01be634aa2c1060494cd16256181470428676918f5ce08339ac21d639c0915396343cd3904a78898a6a6648be09728c314db23c02c58d459c2243286e92df3002109),
(0x24460d110ca750c12050853051044818026b0360a0,0x106877077802208e09604a08602a03205a01a06a04203a06207207a007106b534e50c848982501bcc88ba6d21a128a06e64c8d001403),
(0x1a302126304a750c12050853051054818026b0260a0,0x19c05e208016a882cc41a008a0c4164463d445a01480e81081881c81e823821825801c01ac4a390b37464039402685d35b1535b8f0415a234628812635a9cd7b0cd194304a26052e2d1490539268712205c0ef3086648612035849a06d044867b20a221d002563899ed5a912982072c50b8b4903994e19206939638a5138915278d701226660d2d040b34056a3c4a2449a098e06921a989193001811),
(0x844a25090ca750c12050853051044818026b0360a0,0x3d831e02382580681280880c80a81482181680280e81081c81881e801c41b1e11c640824f3346702b88c92d328188c44df168d670c80a8a2656ca0c79913245a3001405)]

set_option maxRecDepth 9999 in
private def d19_13 : Ds := [
(0x902a300b04a750c12050853051054818026b0360a0,0x3d049241e01a82382580480680c80882180a81481880e81c81081e801c41a8e1134af5ce40345d02cc9242d328192864df168ce55480d8b26b0c608799d34c964001405),
(0x1a302304b04a750c12050853051054818026b0260a0,0x5905200110a433849483c59851082c0314180214288340398947a861403d00501d04704304b0038031cdb244024530c6681844160158c90444d37c9c3588b17297302647601a63ac6e0a0a332430901ac24d455b44798651011f182a691b84833069682059a02b2464e828c244d8668ca182513008aa880f274c2b001b0c),
(0x1a302306304a750c12050853051054818026b0260a0,0x7182b811089c8347a841801182c88c8a442802903102103900501903d04704304b0038031a48f3060c8c8037a5918010124ce5009a174d6c534cc0c060915135a08650e0d744047a5c3809008b1041a8cd8adf0021c4881703bcc272c86126054440c015a932c67704d042c6d7488c9b0cd194304a260240d272c714a26660d2d040b3404ea12c208b66f2c4891b9f244c50001810),
(0x1810a31810ca750c12050853051044818026b0360a0,0x44c05244241a00481a80681280880c81681081c81881e821823825fc1801c41c2464b5849c50394068899936a48a0944d5ccf19013123a507cc4330e464448c9b530001505),
(0x1a302320b04a750c12050053051054818026b0360a0,0x35025c35621430a0923d441a00c808c1644a45e01cb92010bd2023821825801c01a8e20acaf6ce205990e6b2252400b4188d1c54e8006d4c00c922613456493a0a989061b130035e8984c55aa203c9d3688cd4c00c92265192069222998dcb001609),
(0x872526104a750c12050853051054818026b0300a0,0x20d20b1cf012c11c06410c0140940240b40d40a40340540440c40740e40840f400e40dc65cc04826482b126980b20c1c351d6d1162144c08590d1981ae5418e7a1323981381a085b1a49b872001706),
(0x1041e42650ca750c12050853051044818026b016080,0x34648a0d039830e31031e31c0d829e3963ce44830c3dc3d0456014806c1a01081881c81e80e804823821825801c41854202ca36be676c8e89b150596315208758e6f6c80622d226950373c64524510a26071965202499a04d3acb1502614491234164645ae9a2111c9af3126c001f09),
(0x1a22526104a750c12050853051054818026b0360a0,0xf38e41271179278c3905906808601202200a05a04a01a05206a03202a08e06203a04207207a007207371928815f2590ea13d730202589e4160a6d7162f93209998657b5d27a6019ba2c10d1032c6d7448c9a8ed584b112260001b07),
(0x1081648610ca750c12050853051044818026b0360a0,0x1d81d000480680c81482582381682181281c80e81e810818801c41ba4930a705b0857c5433848c40a6b288ea0c9ae98250625069922d7221190d8434ded001205),
(0x10a32526104a750c12050853051054818026b0360a0,0x139460f7358b52507314831040020068c0c8c008bce3dc002b9e3d8004b9044844649238e20e01681ac1e00cc1641a00a81481081880e81c81e823821825801c01a5938164333c2e2220f58dca99a249bdd1425621c160510e53390d139338164433c4c6b0c32a6014480d028e32ad88305d0321335bc92649c55a4c7809936a16a312233c0072ac4d53832401cb310a98091200e08611ed49a338a14b791b038e668218b70e4d24ccc835324146e9c1036922c599f351da1582229a0a17806253229390a7089a092e6c51cab688120cdca012015),
(0x10b02526104a750c12050853051054818026b0360a0,0xe38f6126127106806202a05a06a04a02305803207207a04205208608e097f06007206e924c29b170291b3606122c4e618d2c7ca00204d380e469b4884c58a3ada22c428980d060dd2411b34ca041b8d364569001707),
(0x1a302526104a750c12050853051054818026b0360a0,0x129c60f7358b525073148310400200428cce5183d8b7354941cc5190220008804a1339460f7358b5250731483104002200688ce5183dcd62d4941cc520c410008400873119120b30248160270d3123014835045001a06b078022851059068f5002a05204206203a07207a08e086096007006f6a14c1c427801a81b14181cd10284038deb89481512221bd6092026811c34ad8894da343147804d102c88728f011a207ad0a712223c0080198b70ced2154b891a8102471a004539633bcc2240cb1c9d14266d8aa48586033cd036822433d9052a2193c4d20cf380cd24353123270222265be4374d4712c208b66f2a8e1688115cde5041f13),
(0x141649810ca750c12050853050004818026b0360a0,0x3b03bc01502904304b00d02501d02d04702103903103d0038837925174d4912211619a99c82580caa69e330096194226230727cda9001104)]

set_option maxRecDepth 9999 in
private def d19_14 : Ds := [
(0xcc2851904a750c12050853051050018026b0360a0,0x41a3d83dc02582380882180280680481681a80a80c81481281080e81e81881c801c81b2476bd11805d37907302a4282127285a25456c9820e9226b619f12419244dae33e23001705),
(0xcc2858104a750c12050853051050018026b0360a0,0x43043804b04300900d02d01101503501902501d02904702103d0310390038833a8015b5f3120ae8a4c29c16c2147089a4d4a0936408e8a249999eb001504),
(0x60c2851904a750c12050853051054818026b0360a0,0x1c720b0ee00140b649004402406405410c12c11c0840740c40f40e400e40d2f208737041090a4f704e48a5536192584c0d70e2440d509816f3494712c209366f2c24e4a0911cd6f001406),
(0xa142851904a750c12050853051054818026b0360a0,0x45249241a48c41600c80680880281680481a81281e81880a81c821823825fc1801c81ca03235095bcd31ca089bcca6a4889106b829af998a7089a08ae6c54a064a0917cd63001705),
(0x1a302851904a750c12050853051054818026b0360a0,0x119ca0f7358b5250731483104002002930ce5183d8b7354941cc51902200090090c339460f7358b5250731483104002401830ce5183dcd62d4941cc520c410008c00cc3148f48d1892907803206a01a04ac29059068e2802a05204206203a07207a08e08609600700714ccb0305c2931ac30ca980511040d14ae6c239b26a8c51b1619200e598854c0488826f49183121c1845a564a6780566700eb620462bdac599cd2c0e88818668ca182511040cb44a6e1922d500ef5b824115066ae4821471040e0695060b94c5997069111049c37196428a094440684871691895ce06249cb1c528994e20ac116cdca041913),
(0x1a22d18104a750c12050853051054818026b0360a0,0x24e24d1ea24300140940260d00340440640840f40e40540c410c11c12fe0c00e40d8978dd2098138264379a0174e2c81a499c584734653844d0497362a033353144d8494a09644ce6be63001606),
(0x5282d18104a750c12050853051054818026b0360a0,0x105906800a01205a06a01a02202a04a85003205204206207207a08608e097f06007206990e2f0905064d89905c3782702c9307cc831322e5a4d0039af894901ccd24a08d64670191a67ae4c8c0c48a26968dcb5144b09e6d8c80f4b06e904809c1450b4479ae32026441b9f164c5000170b),
(0xa28202272d8150c12050853051054c18026b0360a0,0x1061120e3877076117117808e01202200a03201a04a05206a08604209606203a07207a00710704cd92095e610e099c98f104ae1c506735843ac7391d415cde5145af244738212a748647aa1204d098c1f24cc6460a21001907),
(0x60c2d18104a750c12050853051054818026b0360a0,0x24824b00364120d00640950a20b00b64300240464900a40c40e40840f410c11c12fe0c00e40e4f98a045242870d2f0c2408b093241c84c96334de6821636ba2464d4712c209366f2c8891b9f144c50001906),
(0x24460d112ca750c12050843051044818026b0360a0,0xec0ee0ef011c0940340a40540640140b410c0d40240740840c40e40f400e20c470a8ad7ae7103a714ca02215e6645232ce0d7983240ccf24dcd5422c7b869998e181da22a9710ce40001506),
(0x1822212232d8150c12050853051054c18026b0360a0,0xf50e5906077913877117911801a02a01313002200a05a03204a06a04203a06207207a08608e097f0600710704864f19662231830a672019ed81e4d2c56113153245ee5220b10e698046593cd3131302983270e6263209194cf985d2001d07),
(0x442a31812ca750c12050003051044818026b0360a0,0x259dc1de01480a80c80482180281680881280e81a82381081881c81e801c41a8e11156f6ce401cd5141030935f38992b74044914c3626506c4089956a388336ca20001505),
(0x1810a31812ca750c12050843051044818026b0360a0,0x24804a54801a01206a02203205a04207206207a08608e097f06007106921a20149f01b8d263608291331a6247ca0e988c3918688c1936a48a595a20ccf28813123a507cc4330e464448c9b530001307)]

set_option maxRecDepth 9999 in
private def d19_15 : Ds := [
(0x2b200a7d18150c12050853051054c18026b0360a0,0x22a22b22d24a24b24d00240340440540640140940a40b40d40840740c40e40f410c11c12fe0c00e20d2c78dd1098129a96d44227202537b1237442804a719b92b33e12412241c10a4accf9c6705246b7c8c498d4d7c60c0910d52cf09a0208ca536ad8583a2138e2451a0f6a133148e55057073e659c1a90ad8614a24199e88392a99a6e4ae2c81504904a93b20f136697b06e8848094e4538562641ae9adaa4426730251001b12),
(0x4b200a7d18150c12050853051054c18026b0360a0,0x24b22e22a22d22b00140240340440540640940a40b40d40840740c40e40f410c11c12fe0c00e20e4b389aa740a89b6533c5654320a8ce0a48d6f918923bd4c409a19b8d11b0936b9104adcc900b1120c7429608bce36c8923a9017ad8d14e47715ec5844898e2451a0f6a1337c50374d4924991411eb70e4a34daa59e13404119450662dc393493001a0e),
(0x1a2200a7d18150c12050853051054c18026b0360a0,0x139460f7358b525073148310400250092480281480a808c5a00c81280681881e81081c821823825fc1801c41b12f1ba21302729302f2cc6e4b4f11bd12610ca4ccc36b212424138c4666a6089b0924c9cf3304399631619c3921f36a632625a37c1d331a29832446cdc3011209),
(0x1210652612d8150c12050853051054c18026b0360a0,0x3c43c63c838e31049021e00280480680a80880c81281a81681080e81881c81e821823825fc1801c81c89140a6372a0b9c06f9118209a29714c2930809c2449b870419714a24b236261ba6a824c52498298dd04904693cb31ba2a5b49238e6243a462160812e69001b09),
(0xa28200a7d18150c12050853051054c18026b0360a0,0x1e922f22900a64d00140962b22d00340440540e40662a00840c410c11c12fe0c00e20d803bca3425cd0aa4410e0f0ae338c0646c8cb4cd5123c734a20a74a506ac6a292618c464526089bcd2001706),
(0x63020227d18150c12050853051054c18026b0360a0,0x1e222622a24b24624a24e24f00240340440540640940a40b40140d40840740c40e40f410c11c12fe0c00e20c524be01728859a661796437320270164388cf4155284d63514860c51150ced231eb9a22f1b98a310f34458d71c6b33e64925d033e221ce2b31270429cd9488f1454983873001d0a),
(0x1a30252612d8150c12050853051054c18026b0360a0,0x84e323b08e1a8af424c11356001002186613944ef32125531c3205a25800400861584e513a12f3154e6106b1342001002182e138c8ee1b08a2a1e64ada20800400860784e517894e08cc861da54ac8000600982e13945ee089433310d3916928001800e1584e327b0e86986e128244aca0006001966138c9e86b0e6189c1515692000180062739483c8187a47a88b401501100500d00902902103101d03903d04704304b0038034888f2aa0174809111eb5402e901222394b815f2024827297033e404846f6aa026480908d8a6c0af901230b14d819f204d64409463ba5134c6c925056921390e0a89844684a30b52c91950018236a5922aa00381cc115017ad3150e482056d7ce0913825231f29c54138da243e532412f94dd111860521eb38c446b94b891a8102471aa223c96f68493434035a99131c898124e10ca67cd8043da3704e6545486906792df30258e1bca43050f088e92c58a801e322922885100261209862614937906a48622440102264f11a2374cce010a94416c1062a93c4d80cf3081620),
(0x44ed1812d8150c12050853051054c18026b0360a0,0x49641e48848c49449849a49e48e49c00880a80c81281480681680480281a81080e81881c81e821823825fc1801c81ce4a5bd0d744e4549035b5f121e719986b6a5502c892199e88ba0a990081b8ca4bd6c34868811ae645e98082e7c58524de322922905100490a7b4e460d73825c4299f113272419cd610eb1cc921a2267ad509c1312044678cb3001f0d),
(0x2446d1812d8150c12050853051054c18026b0360a0,0x91c7a893c90801900d90c91801100902502993402d03502101d03103903d04304704bf830039038244f885c3994840206e3292f5b244888735bd4683c835426012132791d200e0a125133464982dcd29209095ec8b8439c96a8a262310ed5490f59c6223672228629a20f5c60988ca1230c29925033dd140c53001a0c),
(0x5c02d2012d8150c12050053050050c18026b0360a0,0x121126010c0140440540340240640a40b40d40c40e40f411c12c09400e20e33289a792a015a26432a2e6c9634b66608d602a992810469bcae1c5c9310a080a6c5a5e110c1024d8a001406),
(0x1a402d1812d8150c12050853051054c18026b0360a0,0x3c448a3d431a48248448648c49048800480680880a80c81281480281681a81080e81881c81e821823825fc1801c81c1227c42e1cca489a4114069690a983d84704c314cc52400e9322b4ca22586646aa05826232848c30a6a93628584833ce51508615c08d9c64411a0a2ac73001f09)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g19_0 : ∀ p ∈ mp d19_0 ++ (mp d19_1 ++ (mp d19_2 ++ (mp d19_3 ++ (mp d19_4 ++ (mp d19_5 ++ (mp d19_6 ++ (mp d19_7))))))), StV 5 [(11, 2286572151)] 19 T20 p :=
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
private theorem g19_1 : ∀ p ∈ mp d19_8 ++ (mp d19_9 ++ (mp d19_10 ++ (mp d19_11 ++ (mp d19_12 ++ (mp d19_13 ++ (mp d19_14 ++ (mp d19_15))))))), StV 5 [(11, 2286572151)] 19 T20 p :=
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
private theorem e19 : (mp d19_0 ++ (mp d19_1 ++ (mp d19_2 ++ (mp d19_3 ++ (mp d19_4 ++ (mp d19_5 ++ (mp d19_6 ++ (mp d19_7)))))))) ++ ((mp d19_8 ++ (mp d19_9 ++ (mp d19_10 ++ (mp d19_11 ++ (mp d19_12 ++ (mp d19_13 ++ (mp d19_14 ++ (mp d19_15))))))))) = T19 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f19 : ∀ p ∈ T19, StQ 19 2286572151 T20 p := fun p hp => (stQ (by decide)).mpr ((e19 ▸ (stV_append g19_0 g19_1)) p hp)

set_option maxRecDepth 9999 in
private def d20_0 : Ds := [
(0xaa801561e01861f33c153356600180c0c180020844000,0x184011c0f412c8c10a00340940140a410c04406402408413fe0c00e20c2321df404d498b52258032351e53a0c42b2838c00f1106a4d03190144624e39068800c2f5105305229001306),
(0x3c3000c0cc78066198f0303009804784f0bc1e0060cc61b0,0x1ea8202280300700b00f01301981b81781d801ac1b9a39d1671208c7366c088742156e69a74121672858b08e0a749a24b9ac9d08240563000e05),
(0xac0914464a4528690298055181a982c003018122895000,0x54008608e09602a05a03204a00a01201a03a06a07a07204205206209ff06007306f0d12754c10896148a881908f360e54330f340a2da4c925ba2683db243154744476c27408a245c92381d112b06a0524d001607),
(0x282881906e047007f0a6025418630183c080664ea800000,0x1682180281480e81e823825818827fc1801c81c5104ccec54a8b3ce2a82ca81d121134ae04c9459a0b3c5b34d14f44e291a0f22d20a000d05),
(0x282881906e807007f0a6025418630183c080664ea800000,0x35001080281c80a81681480e81e823825818827fc1801c81a20992a2ca38f392224824aea4d81134ae04c9459a13425a793e345ce291a0f22d20a001005),
(0x282881906e807043f0a6025418630183c080664ea800000,0x10c0740f411c12c0c413fe0c00e40d924c0917d1c3408a151813251a37b9ab30a818480c94604451c62a613425a78be545ce291a0f22d20a000a06),
(0x282881906e047047f0a6025418630183c000664ea800000,0xf4805a918086072d4003a07a08e09606209ff06007206110ca604c947aa134352ba3e513ce291a0f22d20a000f03),
(0xc0f033c01e601e193c32cc3e61c0000030d861830f7800,0x12238c018b0a4821960a400300700b00f01301701d81f81b821801b41c8838a9c0a092d6ba6f316548aa107c6480ce8e389f099a4e3d0b16b9b33460aa164f001305),
(0x2601820b20acf053f015c02e0c3b0189858030c02100000,0x2b404b01902503101d02901502d04304700503904ff8300390340c85506626501383d2d650f2898434a1609aa860b6129b9e765171001104),
(0x261082292801d0683128414522a2059000b10430a021800,0x1102d01501903901d02500d00903102102903d035003803545cc951076acb38a02c6d12781a8d98921849f1240cc74d058d06d001004),
(0x700a8a2c222530987128414522a207b000f10418a021800,0x8640601eb94023825821827801c01b0403b94f88da830ca9592019b80e5310f6d051802479c42350a895c873884f01512b000a05),
(0x700a9254222530987128414522a207b000f10438a021800,0x9a841853888c92830c01172890c04704b04304f0038034283200a8e99dad538cf62132040643400993e812b54e900500d1e8195f002626a1c835c8460d0119914c4c00f9ba8768c26900931512b000f08)]

set_option maxRecDepth 9999 in
private def d20_1 : Ds := [
(0x68828c18a150b065949044150ca0b83c0048065030141a0,0x79872893c03d01503931432c33c00900d01904704b04304f0038031c9840d1f35a150121870bdae2d0d1225b379dcba196079c4488da593cab40e2c8242d301c51122a59d6928e32310137b02b68c9050a408142794c5142e925bc9088e6c2d20b0b65314585a162f5d2469893000120c),
(0x729a20a150b065949044150ca0b83c0048065030141a0,0xf4936867802a02203a04a06a01a08e05204206207207a01209608603209ff06007306619169048b453e935b4618aa12619446a4123d06e81c51095d26a28b83591985e2950c97b8608aa852248e53cd41ce20001707),
(0x8a49003a4c212603128414522a2059000b10430a021800,0x501102d01502502903503901904f02100d03103d01d0038034498e8c15469ccb9c0ee289542492188da6a00f222e1371642310f4001104),
(0x6882910d24651150b49044150ca0b83c0048065030341a0,0x45e00280681c814c5a44e023825821827801c018971785850428d9b6069516a244e92394f35072801e3594808a68c30a2c4342f3d1724ccd0510b238e87942626a434745b29c02720a8a89e4d8066ea0951000d09),
(0x6882910b246c1150b49044150ca0b83c0048065030341a0,0x45045a49800a80c80280481481ac8a492010818806823825821827801c01b28e6a0448a9f2906286d0aa14d828b03442cad7c94e025a4450ec305122b287189515c66d1860c2168b245a364013784835bd468a59302e307b68560a642b6700c962344e4339690347053ccf4948082e8e1b022881f21b50b6c833145503b2923aa6e4860d4522b98e040bcada44ab8066f90874001411),
(0x6882910d246c1150b49044150ca0b83c0048065030341a0,0x1cc8849200c806c4845a010818814823825821827801c01bc6b290114d18691d53724306a28d8c993a0961810c01bd445b8ad491806bd6a8b862511ac32e4374c04339690347053da479a2b74c0c8361214e2e59c9433d252020ba38715cc70205e56d1245386693e93036503c66e0889400100d),
(0x4709a20a46c1150b49044150ca0b8380048065030341a0,0x4c44c245a02180881280a81a80681480481081881c80e80c82381e825816827fc1801cc1bd711c0ac310543288d48247a0dcb69c52a02213426164543149a8a192f70c10550a4001805),
(0x14309a20a46c1150b49044150c20b83c0048065030341a0,0x264224001410c0440940740b40340a40240840c412c0e40f411c0640540d413fe0c00e60deb88e0561882a357161454012012b64182e8239a33521211ba476522b80a4da05e4299446a4123d06e001806),
(0x44349a20a64c1150b49044150ca0b83c0048065030341a0,0x1360d1101002312114932134803201a05204206207207a08e09608609e00700748bd692b242441712c072111e1a4690909690cde55c4b27c02418a84339690347053cab8c072119e1a044c5a22d2827469e727502650a097946e34488801b3549d40c0ec21e6e8292293514511ac32e637480a311a9048f41b860790a96296833c6b290114d18699db05484970690924a489d669d124729e698e90024837a8d474640001513)]

set_option maxRecDepth 9999 in
private def d20_2 : Ds := [
(0x6022910d264c1150b49044150ca0b83c0048065030141a0,0x9801481c82182380c825804827fc1801cc1c6655a074641218cc23921692b2864bdc304154291939454120e8d44e476a15065121000c05),
(0x6180910d264c1150b49044150ca0b83c0048065030341a0,0x98889002103103573003991003d04704304b04ff8300398330c8b48265a29e6724e4041b47a993945a122e8a146622b0301d24b001004),
(0x1c08807428259465149044150ca0b83c0048065030341a0,0x5a03a06a04208608e09606209ff06007206a71a4024d944b4519c1079068e28651831b31514b000c03),
(0x1c08807428869465149044150ca0b83c0048065030341a0,0x1502d0217b804304704b03104ff830039032ce071a0490be8a748cc24c148b6628c0e8a164e0c03199c522d1a8000c04),
(0x1c08801ce826946c149044150ca0b83c0048065030041a0,0x32c01104304704b00500d02901900903103903d02100398378c898501332e41146079acaca226894123a162a7c9845c5a3a3d50001004),
(0x1c0880742825946d149044150ca0b83c0048065010341a0,0x2a06a03a04208608e09606209ff0600720664a86e04df439233140e89068e28651831b31514b000c03),
(0x1c08807428a5946d149044150ca0b82c0048065010341a0,0x2a06a04205a08608e09606209ff060072066191eaa026b4ca33140e89068e2c831835935d142000c03),
(0x1d0841ce8a6946d149044150c20b82c0048065010041a0,0x1104302501504702d03504b00500d02901900902103903d031003983089b129d889828e3a92d250c8882649322e5b47454d701b1e125052001304),
(0x1c0880742886964c149044150ca0b83c0048065030341a0,0x1502d0217b804304704b03104ff8300390344e3038925a38237c8cc24c1482e628c0e8a164e0c831835935d142000c04),
(0x1c0880742825964d149044150ca0b83c0048065010341a0,0x2a06a03a04208608e09606209ff0600720664a86e04df439233140e89068e28632835931514b000c03),
(0x1c0880742825966d1490441504a0b83c0048065010341a0,0x5a03a04206a08608e09606209ff0600720664a86e04df439233140e89068e28632835931514b000c03),
(0x68c090a32526104a750c12050853051054818026b0360a0,0x22403101d03d02d83c91c03502983482c02103904704b04304f00380368ccc5160144c0b219ca2c048980947a62374c4881934816436126e8b6725060758e868266e90d6465203430946a4d17ad0d5187121e008206c23dae346919b42ba0c4a8484f0102a74527194e1134125d18a096496b04099ccb6c51381cca911b388e505182ba2a247cc4808d746c5689d0e354a126ccb1a18eb804ea589a0886882c266249638a5b4001314)]

set_option maxRecDepth 9999 in
private def d20_3 : Ds := [
(0x21c9a302526104a750c12050853051054818026b0300a0,0x23c9989a482c83404b03103900d01102904304701504ff83003983545e40891219e8d8ad5091c689d02d51c658b29204e064a1d27d16c001204),
(0x6889a302526104a750c12050853051054818026b0360a0,0x4c64de41a4cc00c81cc1600881281e806802810818821ce2025827fc1801cc1a4d0a32642c86e5c5524345021e8a385a204574796061b249451a49c263799317524c001505),
(0x3309a302851904a750c12050853051050018026b0360a0,0xd82c83401103904b01d02103d01501902504304702904ff83003983515ab09e4235013a34670c1f28b20660e29449aea2e7114247239b4001304),
(0x18309a302851904a750c12050853051054818026b0360a0,0x26326e20b00140b66900840740e40440240640540c40f410e71012c13fe0c00e60e262b52c5c24ea4c4b21dd27aa34988327aa2449e849a20aa3e4e1aca75b4408868e5426970c914524f001606),
(0x92481a2200a7d18150c12050853051054c18026b0360a0,0x24d24300640940466522d00f40740c410e51012c13fe0c00e20c0f3b041425ca1cd64822226d1ca8a90d24c70a3d728a5901bdaea1a72285c283db43b6138864b1a8b4001106)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g20_0 : ∀ p ∈ mp d20_0 ++ (mp d20_1 ++ (mp d20_2 ++ (mp d20_3))), StV 5 [(11, 2286572151)] 20 ([] : List ℕ) p :=
  stV_append (batP (w := 139) (by decide) d20_0 (by decide +kernel))
    (stV_append (batP (w := 139) (by decide) d20_1 (by decide +kernel))
    (stV_append (batP (w := 139) (by decide) d20_2 (by decide +kernel))
    (batP (w := 139) (by decide) d20_3 (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e20 : (mp d20_0 ++ (mp d20_1 ++ (mp d20_2 ++ (mp d20_3)))) = T20 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f20 : ∀ p ∈ T20, StQ 20 2286572151 ([] : List ℕ) p := fun p hp => (stQ (by decide)).mpr ((e20 ▸ g20_0) p hp)

set_option maxRecDepth 100000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f18
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f19
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f20
  exact absurd ht List.not_mem_nil

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H4 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H4.leaf
