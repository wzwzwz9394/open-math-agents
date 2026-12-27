import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H1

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
private def T16 : List ℕ := [0x3fc0ff07f87f8ff3fdfe000000000, 0xc00003f7e001f83f0fc7e7efc00000, 0xe0007c001f81f83f0fc7e7efc00000, 0xf0003c001f81f83f0fc7e7efc00000, 0xf00001f00f9f03e007c3e3e7df0000, 0xf8001e00f000f81f07c3e3e7df0000, 0xc780e0070000f81f07c3e3e7df0000, 0xc07cc006001f03e007c3e3e7df0000, 0xfc0000f0078078f03c1e01e3cf7800, 0xe03c7003803800f03c1e01e3cf7800, 0x60fdfc000000003f0fc7e7efc00000, 0x980180010faf001f7803e3e7df0000, 0x9c01800187a7800f3c1e01e3cf7800, 0x91c18001f8207b8003c1e1e3cf7800, 0x903d800187a783003c1e01e3cf7800, 0x9c0180020f9f00e007c3e3e7df0000, 0x9e018000c7b3800f03ce0e03cf7800, 0x938180020f9f030007c3e3e7df0000, 0x87c18000c7b3818f63c00003cf7800, 0x8f8180010faf021f0003e3e7df0000, 0xe00003f3e03e003f0fc7e7efc00000, 0x1c01c000879780f003de01e3cf7800, 0xa6016000f833800f03c1e1e3cf7800, 0xa1c16000f83c000f03c1e1e3cf7800, 0xa03d300207b800f03c1e01e3cf7800, 0xa6016004078381f07c01e1e3cf7800, 0x8f01c0006399c33801c0e70e073b80, 0xa1c16004078c01f07c01e1e3cf7800, 0x83e1c0006399c33831d8e000073b80, 0xf00001f1f01f03e007c3e3e7df0000, 0x380198023800780f7c01e1e3cf7800, 0x3301b0021c00380731d8e70e073b80, 0x30c1b00078007bc003c1e1e3cf7800, 0x1e0198023810780f1c01e1e3cf7800, 0xb8011c041c0039f87e00e0e1c73b80, 0x8f010387800638c701c0e70e073b80, 0x91c1380438207b8003c1e1e3cf7800, 0x1c01c0017008f81f07dc03e7df0000, 0xcf00c0060001f83f0fc7e7efc00000, 0xa1816000f03c001f07c3e3e7df0000, 0x83c1c001e001f83f0fc7e1e3c00000, 0x938130047020fb0007c3e3e7df0000, 0xf0003c01e001f83f0fc7e7efc00000, 0x380198023803800f7c01e1e3cf7800, 0x30c1b000780603c003c1e1e3cf7800, 0x380198010780798f1c0e0e03cf7800, 0x3301b00063803b070e07070e073b80, 0x30c1b002078078c03c1e01e3cf7800, 0x2e01e000478079701c01ee03cf7800, 0x7801e0000f80f9e07803e3e7df0000, 0x81e1e0000f80f9e07803e3e1c70000, 0xa1c07804c7b0000f03ce0e03cf7800, 0xf80001f00f8f01e07803e3e7df0000, 0x601d3c001c26033801c0e70e073b80, 0x266178003c33000701cc0c01c73b80, 0x2f01cc0083803a3801c7070e073b80, 0x3e0178043800780f03ce0e03cf7800, 0x7c01f000078078f03c1e01e3cf7800, 0xc01c7c04e031c00701c7070e073b80, 0x38014604c000f81f7803e3e7df0000, 0x29814604c000fa1f6003e3e7df0000, 0xf8001c00e001f83f0fc7e7efc00000, 0x7000b301878078f0301801e3cf7800, 0x6060e603038039806003e3e7df0000, 0x50c0b30187a078c0301801e3cf7800, 0x38018702c00c000f7c01e1e3cf7800, 0x330183838018000731d8e70e073b80, 0x3c01a3026006000f03de01e3cf7800, 0x2e018702c020020f1c01e1e3cf7800, 0x78017800078f80701c01e1e3cf7800, 0x63818e038038001f07c3e3e7df0000, 0xa6006707078381806001e1e3cf7800, 0xe38070038038001f07c3e3e7df0000, 0xfc03f003f83f87f03c1e1e0000000, 0x66011f0007b3818f63c00003cf7800, 0x4f013380039e3bc70000070e073b80, 0x4cc03f0660187b0f000001e3cf7800, 0x27c11f0407b0018f63c00003cf7800, 0x38005f01c78c780f1c000003cf7800, 0x2c006f0387a07800001e01e3cf7800, 0xb0003f03879878f0000001e3cf7800, 0x3f80e1f70f8000000003e3e7df0000, 0xc00007f7c003f87f1fcfefe0000000, 0x8781e0000f80f81f07c3e3e7df0000, 0xe00078003f83f87f1fcfefe0000000, 0x8e01c0003f83f87f1fcfefe0000000, 0x7fc1ff0ff8ff9ff7fc00000000000, 0x3c0070f5f80078f0000001e3cf7800, 0x3e007f07078380000001e1e3cf7800, 0x39c07f07078c00000001e1e3cf7800, 0x707dfe000000000007c3e3e7df0000, 0x43013006000a3ab811d700ee073b80, 0xc2603006000bc2871e10ec01c73b80, 0xc21c3006000a3ab811d7080e073b80, 0x2a013806000b820f1c01e1e3cf7800, 0x32013806000b820f1c01e1e3cf7800, 0x38013806000f800f1c01e1e3cf7800, 0x46012606000bc2874600ef01c73b80, 0x440d2c06000f820f4c0181e3cf7800, 0x42612606000bc2874610ec01c73b80, 0x43813806000ec2271604e0e1d83b80, 0x4b013806000dc2470e08e0ee073b80, 0xc40c2c06000f820f4c0181e3cf7800, 0xc2602606000bc2874610ec01c73b80, 0x2c0133060007820f3001e1e3cf7800, 0x340133060007820f3001e1e3cf7800, 0x43012386000dc2476008e0ee073b80, 0x42612076000c3a78600f0c01c73b80, 0x43812586000ec2276004e0e1d83b80, 0x470123860007c307300700e1c73b80, 0x4e013186000bc2871800ef01c73b80, 0x4c0d3306000f820f300181e3cf7800, 0x4a613186000bc2871810ec01c73b80, 0x32012f06000b820f4001e1e3cf7800, 0x4a612786000bc2874010ec01c73b80, 0x4a1d2476000a3ab84017080e073b80, 0x45c13c0600069b2c04c065830361b0, 0xf0000c719c1e03c001c0e70e073b80, 0xf0000c719c183b073018070e073b80, 0x9803807000ac0a701c4eb01d83b80, 0x150038070009c08711c0e70e073b80, 0xc10c3807000b808f03c1ee030f7800, 0xc0e03807000ac0a709c4eb09c03b80, 0x5c14c058021601334d065830361b0, 0x15014c058021c00731d0e70e073b80, 0x17014c058021c00731c0e70e073b80, 0x35014c058001c00731d0e70e073b80, 0x480d4304603061034c19866ccc61b0, 0x44314304603061034cd8066ccc61b0, 0x5c14135802160c034d065830361b0, 0x16014985802038603e0f00e1c73b80, 0x14614985802038603e1c00e1c73b80, 0x17014435802460301cc666630c61b0, 0x1e016184c020386001cf0f01c73b80, 0x26014985802038603e0f00e1c73b80, 0x24614985802038603e1c00e1c73b80, 0x25814385802038c03e1300e1c73b80, 0x2e016184c020386001cf0f01c73b80, 0x580d5034603060304c19866ccc61b0, 0x5814c058006c31809c0e4e1d83b80, 0x5614305800783c003c0e1e1cf3800, 0x15814c058006c21809c0e4e1d83b80, 0x34017004601180f003c1e1e3cf7800, 0x30c14305800603c003c1e1e3cf7800, 0x35014c058005823003c1e1e3cf7800, 0x49814184c003c1e06600e0e1c73b80, 0xa6119870003c18741cc0c01c73b80, 0x28616184c023000701c3e3e7df0000, 0xf8001e003c03c01f07c3e3e1c70000, 0x4b0118c4183061c340c6060f0319b0, 0x4ac11e04063c007310c260630c61b0, 0x4a6119843030c18741cc0c01c73b80, 0x3812584c022c2276004e0e1d83b80, 0x2e12584c022c2276004e0e9c03b80, 0x23812584c020c2276004e0e1d83b80, 0x270133046021820f3001e1e3cf7800, 0x2c0133046021820f3001e1e3cf7800, 0x28c133046028020f3001e1e3cf7800, 0x2a012704c023820f4001e1e3cf7800, 0x2e012704c023820f0001e1e3cf7800, 0x540123846021c207301f00e1c73b80, 0x940123846021c207301f00e1c73b80, 0x93012384c021c2076008e0ee073b80, 0x98070050c26002701db04e1d83b80, 0xa0c10c0187987bf0000001e3cf7800, 0x2b06185302c000701c3e267d30000, 0xac06605062c001300ce68630c61b0, 0xa181180303b038180603e3e7df0000, 0x16053051826000f43d801e1cf3800, 0x1e051850c26002749d804e1c03b80, 0x96053051826000f41d801e1cf3800, 0x1a0051850c23000741cc0f01c73b80, 0x540053051826000f43d801e3cf7800, 0xc30083819c183bf8000000e1c73b80, 0x12c06606060f010063026064c361b0, 0x12c06606c003600c63026064c361b0, 0xc6000783303f00180600e0e1c73b80, 0x29806186c000c0606000e0e1c73b80, 0x4c05c07800298132b01826b0361b0, 0x14c05c07800298032b01826b0361b0, 0xf00010706391c0f831df0000073b80, 0x19805c0780023807260700e6073b80, 0x7000b3819c0038f8301800e1c73b80, 0x1c3c70f3f83f8000000001e3cf7800, 0x5400f0050000780f3c1e01e3cf7800, 0xc0ccf0078000780f3c1e01e3cc6000, 0x7818981b0230307260300e1c73b80, 0x2661a180f023018761c00001c73b80, 0x27018071e03000f80e0700e1c73b80, 0x2f018071e020033801c0e70e073b80, 0x64319030782182cc4cd80060cc61b0, 0xb01c3c079c0600c001c0e70e073b80, 0x10cd0337800780c003c1e1e3cc6000, 0x15010cc61818620c30d0660c0319b0, 0x1541033606181a033c1401e3cc6000, 0x15410c36061e02800cc466080c61b0, 0x55413300078798a330d061830c6000, 0x433103378000780f3c1e0060cc6000, 0x8660e002cc0c38071e0c0c01c73b80, 0x550c0c2618198300fc5678a000000, 0x1540c3038618180330100668cc61b0, 0x2540c303860460c03c140060c319b0, 0x4cc0f0c606001803301801e3cf7800, 0x4660787403b30018060c0c01c73b80, 0x10b078068c13004001c0ef01c33980, 0x18c07806b010600c00c26d84c361b0, 0xd0608600f00c39877e000001c73b80, 0x24c078068612006004c06d84c361b0, 0x268078068c12006001c0eb01c73b80, 0x5c07c05e020982c0b018260c361b0, 0x153073059822188010c06e600c61b0, 0x19805e04f020381861c30301c73b80, 0x17807605b0203818260300e1c73b80, 0x8f0100761c1e03c00e0700e1c73b80, 0x50605e04f0203a0061c30301c73b80, 0x54304f0478281a0070c601830319b0, 0x50e07c05e02038000e0700e1c73b80, 0x53007c05802038380e0700e1c73b80, 0x3f017c040381c0380e00e0e1c73b80, 0xcc004f0478281a0c30c781830319b0, 0xc80c4f0478281a0c700781830319b0, 0xe00018730383c198660c0c01c73b80, 0xc00c30c606198330301801e3cf7800, 0xa060187703830198660c0c01c73b80, 0x80cc30c607998330301801e3cc6000, 0x6060f803c003000701cf0f01c73b80, 0x4660f8070003c00701cc0c01c73b80, 0x5800f804c003807003c1e1e3cf7800, 0x67009c730381c1f87e000000073b80, 0xbc09b03d830604300c860630c61b0, 0x1cc0b0c19e0780cc30180060c319b0, 0x19e19e030c30c1806000e0e1c73b80, 0x71c1c70e381f83f0fc7070e000000, 0xf00000f1860783c00cc661e3cc6000, 0x6300fc038000383801c0e70e073b80, 0x7c0053301980780c3c1801e3cc6000, 0x1fc07f1f81f83f003c1e1e0000000, 0xf0000c719c01f83f31d8e70e000000, 0xb30100719c01f83f31d8e70e000000, 0x50cc30f1861f83c0000001e3cc6000, 0x7c07301b9a5e043230180630001b0, 0x22508704e03000d34b0265030341b0, 0x615188c081b0004f6c0988680f5800, 0x185087048e3000c848d80460cc19b0, 0x191087048e30009848d80460cc19b0, 0x2114870489b000d34b1805820361a0, 0x2214870489b000d34b1805030361a0, 0x255098c4a630004f6c0068680f5800, 0x215494c4a1b0007363060e600c41a0, 0x460d4434181a1b3023018e030c61b0, 0x25408b0436300073630468600061b0, 0xe0602600e0380047260700e6073b80, 0x60558230e03800532b05826b1041a0, 0x60718230e03800532b05826b1001b0, 0xe0300230e03800532b05826b1061b0, 0x898181c0e0380053230582631301b0, 0x18600ac50c2c00607800e061c33980, 0xe00c13010626003c3c198060c319b0, 0x2b180710c2c00787800e061c33980, 0x185006c50e26010870046460d019b0, 0x9240063509a60103700585831061b0, 0x24c066057020618043006264c361b0, 0x2530a83521a181434c100e000c61b0, 0x4c6149840394c2071810ec07df0000, 0x22c0154407b8003c30d0618a031800, 0x1541c0c078181a033c140060cc61b0, 0x53013c00079e630c00c0660c0f7800, 0x54c10f01018798c3331980000c61b0, 0x4cc1f00007819833301801e3cc6000, 0x5701cc0007981a033301860c0f7800, 0x2a80950419a060f017158060c001b0, 0x80cd3c0007867bc30301860c0c6000, 0x298055181a982c003018122895000, 0x5a0055181a982c0030081e0875000, 0x684154186281ac00c00038a0219b0, 0x15414c058001e02c0cc46668c001b0, 0x14c140c4181e02c00f018060c319b0, 0xe1004a01c030c1401800eb01c73b80, 0xa6025418630183c080664eac00000, 0x303cf0c1e60600c000c0660c0f7800, 0x1980553018e190c3c060182095000, 0x8a82151e032188c0001e60c055000, 0x1501c0006198623030d061830f7800, 0x303ccf079800000030d861830f7800, 0x8541c00078181b0c3c140060cc61b0, 0x541830260181b0c3c140060cc61b0, 0x50d80326018633030d001830f7800, 0x55180c2181e00c30cc4678a0001b0, 0x1541830260181a0c3c140060cc61b0, 0x34018032061182c003c1e66ccc6000, 0x30c180320606030030d861830f7800, 0x1d00f0016606600f0c160060cf7800, 0x2940f0010780783320198668cc6000, 0x23303cc1879983f000000060cf7800, 0x14ce0311e01e130301986680001b0, 0x2d00e0311e01e10c201601e3c31800, 0xd40bc011e01e33300018668c001b0, 0xd30b0c1780783c3000601800319b0, 0x2940b0c161841b33001806080c61b0, 0xab0140c4218980730cc9e1e00c6000, 0xc330133481a7810f33d800000c6000, 0xc40c0cc3062c60436c08006c0f7800, 0x8f0103c0e1b661330cc1860c0001b0, 0x83e0c077e001c0380fc7e0e1c00000, 0x263118c421a1804f0fc8666c000000, 0xc0500c31818a7ab31316018c0c4000, 0x61c60714fab389858030c06180000, 0x381d6380e38fc1c070000000073b80, 0xe02840521826030014d5826b0360a0, 0x302980521806030014d5826b0360a0, 0x3060c2561186030014d5826b1021a0, 0xd4145015027030003106180d361b0, 0xa6022c21624c3001010ec01c33980, 0x610423121624c3001210ec01823180, 0x20b029425624830012146808d019b0, 0xb8001507800198cc3c140060cc61b0, 0xca40160610061b0c10d061830f7800, 0xc0c02c34660198f30f1f80000001b0, 0x8a40d40618041a0c08c6658f0001b0, 0x15c00f319e01f80f30d06183000000, 0x8a4114060607830318160060cc61b0, 0x111515070001988803c1e6688c6000, 0x8ac100f618061b0c10d6618f000000, 0xac017001f879b3c10d06183000000, 0x128414522a207b000f10438a021800, 0x15c02f0c3b0389858030c02100000, 0x49044150ca0b83c0048065030341a0, 0x50c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def T17 : List ℕ := [0x1ff03fc0ff07f87f8ff3fdfe000000000, 0x207fc00003f7e001f83f0fc7e7efc00000, 0xf0011f0003f01f81f83f0fc7e7efc00000, 0x8781f00003f01f81f83f0fc7e7efc00000, 0x807fc00003f7e001f83f0fc7e7efc00000, 0x8f81e00003f01f81f83f0fc7e7efc00000, 0x807fc000fc07e001f83f0fc7e7efc00000, 0x80ff8001f8003f83f87f1fcfefe0000000, 0xf00100fc03f3e03e003f0fc7e7efc00000, 0x9c01c0007e040f8f001f07c3e3e7df0000, 0xf801007c01f1f01f03e007c3e3e7df0000, 0x91c1c0007e040fb8001f07c3e3e7df0000, 0x93c1c0007e040fb0001f07c3e3e7df0000, 0xf0011e0007f03f83f87f1fcfefe0000000, 0x903fc00041f5f02003e007c3e3e7df0000, 0xf8010f003c001f81f83f0fc7e7efc00000, 0xfc01007c01f00f8f01e07803e3e7df0000, 0x9e01c00030f67800780f3c1e01e3cf7800, 0x8f01e00007f03f83f87f1fcfefe0000000, 0xc7817001c0001f81f83f0fc7e7efc00000, 0x1fc1387ce1f70f8000000003e3e7df0000, 0x9f01c00007f03f83f87f1fcfefe0000000, 0x3f8160fd83f00000003f0fc7e7efc00000, 0x7f0181fc00003f83f87f1fcfefe0000000, 0x7f81c0fc00000001f83f0fc7e7efc00000, 0xfe0103fc0ff07f87f8ff3fdfe000000000, 0x1e01e0004f018780780f3c1e01e3cf7800, 0x1e01e0003e020f80f8e007c3e3e7df0000, 0x19c1e0003e020f80fb0007c3e3e7df0000, 0x17c1e0005e010f80fa1f0003e3e7df0000, 0x3f81e0007c001f81f83f0fc7e7efc00000, 0x407fe0007c001f81f83f0fc7e7efc00000, 0x5c01e00001f3f00f001f07c3e3e7df0000, 0x51c1e00001f3f038001f07c3e3e7df0000, 0x53c1e00001f3f030001f07c3e3e7df0000, 0x503fe0003e020fa003e007c3e3e7df0000, 0x807fe0007c001f81f83f0fc7e7efc00000, 0xa601b0010f0007987b0f3c1e01e3cf7800, 0xa0e1b00100f1c01f83f003c1e1e3cf7800, 0xa01fb0010f0180187b0f3c1e01e3cf7800, 0xa03f98011e04003f001f07c3e3e7df0000, 0xa601b0003e067000f81f07c3e3e7df0000, 0x8f01e0006700c78c780f03ce0e03cf7800, 0xa1c1b0003e078000f81f07c3e3e7df0000, 0x3301d80087000780798f63ce0e03cf7800, 0x30c1d8001e000fbc001f07c3e3e7df0000, 0x93c198011e040fb0001f07c3e3e7df0000, 0x8f81e0007c001f81f83f0fc7e7efc00000, 0x3301d80080f0078381f07c01e1e3cf7800, 0x30e1d80080f0078c01f07c01e1e3cf7800, 0x301fcc008f00782003f003c1e1e3cf7800, 0x3301d8001f003833800f03c1e1e3cf7800, 0x29c1cc008e000fa0fb0007c3e3e7df0000, 0x1e01cc008e020f80f8e007c3e3e7df0000, 0x183ff00001f00f9f03e007c3e3e7df0000, 0x1f01d8008700c780780f03ce0e03cf7800, 0x1cc1d8001e040f8c001f07c3e3e7df0000, 0x2e01f00010f0079780f003de01e3cf7800, 0xfc1cc008e020fa0f80007c3e3e7df0000, 0x3c01d8009e00f000f81f07c3e3e7df0000, 0x3e01f0003e007000f81f07c3e3e7df0000, 0x3f81f0003c001f81f83f0fc7e7efc00000, 0x407ff0003c001f81f83f0fc7e7efc00000, 0x39c1f0003e018000f81f07c3e3e7df0000, 0x6601f0000f0007987b0f3c1e01e3cf7800, 0x2fc1d8009e040000f81f07c3e3e7df0000, 0x60e1f00000f1c01f83f003c1e1e3cf7800, 0x601ff0000f0180187b0f3c1e01e3cf7800, 0x603fd8001e04003f001f07c3e3e7df0000, 0x7801f00001f00f9f03e007c3e3e7df0000, 0x5c01d8001e040f8f001f07c3e3e7df0000, 0x803ff00001f00f9f03e007c3e3e7df0000, 0xc30178006700f80f800f03c1e1e3cf7800, 0x5e01f0000f018780780f3c1e01e3cf7800, 0xc0e178007800f80f800f03c1e1e3cf7800, 0xc01f3c0130067800780f3c1e01e3cf7800, 0x8781f0000c706399c33801c0e70e073b80, 0x7801f0003c001f81f83f0fc7e7efc00000, 0x807ff0003c001f81f83f0fc7e7efc00000, 0xb8018e010700079f83f003c1e1e3cf7800, 0xa00fb8011c001c01f83f0fc7e7efc00000, 0xa01f8e010706001f83f003c1e1e3cf7800, 0xa03f9c010e04003f001f07c3e3e7df0000, 0xa6018380f0067000f81f07c3e3e7df0000, 0x8f0181c1e000c78c780f03ce0e03cf7800, 0x91c19c010e040fb8001f07c3e3e7df0000, 0x98e18e010706079c038003c1e1e3cf7800, 0x8781f0003c001f81f83f0fc7e7efc00000, 0x6181bc0000760381c03831d8e70e073b80, 0x6061bc0000f1e00780f003c1e1e3cf7800, 0x606133c0c0f1e018030003c1e1e3cf7800, 0x50e19e0000f7078c00701c01e1e3cf7800, 0x33019e0080f3078380701c01e1e3cf7800, 0x330159c0e0f0078381806001e1e3cf7800, 0x278170e0cc700398030001c0e70e073b80, 0x1fc1f8001e00f000f81f07c3e3e7df0000, 0x1fc1c780e0070000f81f07c3e3e7df0000, 0x3c01e60047003800780f7c01e1e3cf7800, 0x2f01e60047003810780f1c01e1e3cf7800, 0x33c1c780e0030000f81f07c3e3e7df0000, 0x3e01dc008e007000f81f07c3e3e7df0000, 0x27c1c380f0060000f81f07c3e3e7df0000, 0x2fc1dc008e040000f81f07c3e3e7df0000, 0x603ff8001e00f000f81f07c3e3e7df0000, 0x7801bc0000f1f80780f003c1e1e3cf7800, 0x7301f8000700078079f07c01e1e3cf7800, 0x70e1f8001800078079f07c01e1e3cf7800, 0x581fbc010001f80780f003c1e1e3cf7800, 0x3e01bc0100f0780780f003c1e1e3cf7800, 0x7c01f8001e00f000f81f07c3e3e7df0000, 0xa0e13e01c0f1c003807003c1e1e3cf7800, 0x8c716701e0701c01c1c07000e0e1c73b80, 0x83c1f8001e00f000f81f07c3e3e7df0000, 0x183fc07cc006001f03e007c3e3e7df0000, 0x283fc07cc004001f03e007c3e3e7df0000, 0x603fc07cc006001f03e007c3e3e7df0000, 0x730167c067030030000f03c1e1e3cf7800, 0x2fc1c780e0040000f81f07c3e3e7df0000, 0x73017e0067003803800f03c1e1e3cf7800, 0x38e1b1c100f1c01c038003c1e1e3cf7800, 0x63c1c780e0070000f81f07c3e3e7df0000, 0x9c01c780e0070000f81f07c3e3e7df0000, 0xe1ffc0000f0078078f03c1e01e3cf7800, 0x7801cf0000701c063b3801c0e70e073b80, 0xe1fe03c7003803800f03c1e01e3cf7800, 0x701fe03c7003803800f03c1e01e3cf7800, 0x6701be0007060783807003c1e1e3cf7800, 0x3f01be0107000783807003c1e1e3cf7800, 0x7e01fc0000f0078078f03c1e01e3cf7800, 0x807f3f011c771c00380701c7070e000000, 0x143f980180010faf001f7803e3e7df0000, 0x307f60fdfc000000003f0fc7e7efc00000, 0x407f60fdfc000000003f0fc7e7efc00000, 0x443f980180010faf001f7803e3e7df0000, 0x161f9c01800187a7800f3c1e01e3cf7800, 0xc03f180180010faf001f7803e3e7df0000, 0x461f9c01800187a7800f3c1e01e3cf7800, 0x901f9c01800187a7800f3c1e01e3cf7800, 0xc01f1c01800187a7800f3c1e01e3cf7800, 0x17e191c18001f8207b8003c1e1e3cf7800, 0x18e191c18001f8007b8003c1e1e3cf7800, 0x161f903d800187a783003c1e01e3cf7800, 0x181f903d8001878783003c1e01e3cf7800, 0x47e191c18001f8207b8003c1e1e3cf7800, 0x461f903d800187a783003c1e01e3cf7800, 0xc70111c18001f8207b8003c1e1e3cf7800, 0x481f903d800187a783003c1e01e3cf7800, 0x183f9c0180020f9f00e007c3e3e7df0000, 0x483f9c0180020f9f00e007c3e3e7df0000, 0x131f9e018000c7b3800f03ce0e03cf7800, 0x903f9c0180020f9f00e007c3e3e7df0000, 0xc03f1c0180020f9f00e007c3e3e7df0000, 0x431f9e018000c7b3800f03ce0e03cf7800, 0xc01f1e018000c7b3800f03ce0e03cf7800, 0x183f938180020f9f030007c3e3e7df0000, 0x483f938180020f9f030007c3e3e7df0000, 0x903f938180020f9f030007c3e3e7df0000, 0xc03f138180020f9f030007c3e3e7df0000, 0x143f8f8180010faf021f0003e3e7df0000, 0x443f8f8180010faf021f0003e3e7df0000, 0x903f8f8180010faf021f0003e3e7df0000, 0xc03f0f8180010faf021f0003e3e7df0000, 0x307fe00003f3e03e003f0fc7e7efc00000, 0x807fe00003f3e03e003f0fc7e7efc00000, 0x1a1f1c01c000879780f003de01e3cf7800, 0x421f1c01c000879780f003de01e3cf7800, 0x5c1a6016000ec32c02701c4e0e1d83b80, 0xfe1a6016000f833800f03c1e1e3cf7800, 0xc01f1c01c000879780f003de01e3cf7800, 0x1f01a6016000f803800f03c1e1e3cf7800, 0x4431a18118023c2cc2077800e0e1c73b80, 0x5c1a1616000ec3c002701c4e0e1d83b80, 0xfe1a1c16000f83c000f03c1e1e3cf7800, 0x14e1a1c16000f82c000f03c1e1e3cf7800, 0x1ce1a1c16000f80c000f03c1e1e3cf7800, 0x2e01b0c13000781e000f03c1e1e3cf7800, 0x43e1a6016000f833800f03c1e1e3cf7800, 0x4701a46106038c33008701c0ef01c73b80, 0x4531a46106038c33008701d0ec01c73b80, 0x43e1a1c16000f83c000f03c1e1e3cf7800, 0x5431b06118023c0f02077800e0e1c73b80, 0x50e1a1c16000f83c000f03c1e1e3cf7800, 0x8f01a1c16000f83c000f03c1e1e3cf7800, 0xe1fa03d300207b800f03c1e01e3cf7800, 0x121fa03d300207b000f03c1e01e3cf7800, 0x161fa03d300207a000f03c1e01e3cf7800, 0xc0e126016000f833800f03c1e1e3cf7800, 0x481fa03d300207b800f03c1e01e3cf7800, 0x501fa03d300207b800f03c1e01e3cf7800, 0x1c1fa6016004078381f07c01e1e3cf7800, 0x5431a1e118023c2c02077800e0e1c73b80, 0x501fa6016004078381f07c01e1e3cf7800, 0x8c1fa6016004078381f07c01e1e3cf7800, 0xc01f26016004078381f07c01e1e3cf7800, 0x198f8f01c0006399c33801c0e70e073b80, 0x1c1fa1c16004078c01f07c01e1e3cf7800, 0x500783c1300219b980cc33198060cc61b0, 0x501fa1c16004078c01f07c01e1e3cf7800, 0x418f8f01c0006399c33801c0e70e073b80, 0x8c1fa1c16004078c01f07c01e1e3cf7800, 0xc01f21c16004078c01f07c01e1e3cf7800, 0x4cc1b18118013c1cc19801c0e0e1c73b80, 0xc00f0f01c0006399c33801c0e70e073b80, 0x5861a0f13002199818cc3319866cc001b0, 0x383ff00001f1f01f03e007c3e3e7df0000, 0x803ff00001f1f01f03e007c3e3e7df0000, 0x9c1380198022c0138077604e0e1d83b80, 0x11c1380198022c0038277604e0e1d83b80, 0x1be1380198023800780f7c01e1e3cf7800, 0xb8130c1b002460218031cc666630c61b0, 0x48e1380198023800780f7c01e1e3cf7800, 0x138130c1b002460018431cc666630c61b0, 0x83e1380198023800780f7c01e1e3cf7800, 0x1e713301b0021c00380731d8e70e073b80, 0xc0e1380198023800780f7c01e1e3cf7800, 0x3313061b0003c043b6021c0ec01c73b80, 0x2b130c1b00078007bc003c0e1e1cf3800, 0x48713301b0021c00380731d8e70e073b80, 0x2f13061b0006c013bc009c0e4e1c03b80, 0x731306198003c1039e01800e0e1c73b80, 0x12c133018181e0003b1809c0e4e1d83b80, 0x14c1306198003c0039e06600e0e1c73b80, 0x86713301b0021c00380731d8e70e073b80, 0x12c13301b0006c003b1809c0e4e1d83b80, 0x12b130c1b00078003bc003c0e1e1cf3800, 0xc0713301b0021c00380731d8e70e073b80, 0x17e130c1b00078007bc003c1e1e3cf7800, 0x1b013c0186018c00387821c0ef01c73b80, 0x186130c1b00078007bc003c1e1e3cf7800, 0x1711e0198022c1138271604e0e9c03b80, 0x1f11e0198021c1238470e08e0e0073b80, 0x42c133018181e0013b1809c0e4e1d83b80, 0x3c1198186028c1438874600e301c73b80, 0x4331306186018c043b6021c0ec01c73b80, 0x41e130c1b00078007bc003c1e1e3cf7800, 0x9c11e0198022c1138071604e0e1d83b80, 0x486130c1b00078007bc003c1e1e3cf7800, 0x4c31306198003c1039e07800e0e1c73b80, 0x1b01198186028c1038074600ef01c73b80, 0x19811e0198021c1038070e08e0ee073b80, 0x19c11e0198022c1038071604e0e1d83b80, 0x1be11e0198023810780f1c01e1e3cf7800, 0xc301306186018c043b6021c0ef01c73b80, 0xc20730c18c0198007bc003c181e3cf7800, 0xc20f306186018c043b6021d00f01c73b80, 0xc18130c1b00078007bc003c1e1e3cf7800, 0xc4c1306198003c1039e06600e0e1c73b80, 0x4b01198186028c1438074600ef01c73b80, 0x48e11e0198023810780f1c01e1e3cf7800, 0x13f1b8011c041c0039f87e00e0e1c73b80, 0xc301198186028c1438874600ef01c73b80, 0x3381b8011c001c0039f87e00e0e1c73b80, 0xc2071b018c029810780f4c0181e3cf7800, 0xc20f198186028c14388746100f01c73b80, 0xc131198186028c1438874610ec01c73b80, 0xc0e11e0198023810780f1c01e1e3cf7800, 0xc2711b018c021c1839070e1800e1c73b80, 0xcc1b1812180f01cc19801c0e0e1c73b80, 0x83f1b8011c041c0039f87e00e0e1c73b80, 0xb818cc108c6181a1a032301806f0319b0, 0xc07138011c041c0039f87e00e0e1c73b80, 0x531946126048c243a6001d0ec01c73b80, 0xbc18d81098630183a07260300e1c73b80, 0x1e718f010387800638c701c0e70e073b80, 0xf01946126048c24386001c0ef01c73b80, 0xce191c138043820798003c1e1e3cf7800, 0x1701946126048c203a6001c0ef01c73b80, 0x17e191c1380438207b8003c1e1e3cf7800, 0x2e0194c12c04182078c003c1e1e3cf7800, 0x4b818f01038660183a070e0700e1c73b80, 0x5e018f010387800638c701c0e70e073b80, 0x48e191c1380438207b8003c1e1e3cf7800, 0x53819b0103856020383841c700e1c73b80, 0x50e191c1380438207b8003c1e1e3cf7800, 0xa01f83c180c1e0219bcc0cc66060cc6000, 0x223f1c01c0017008f81f07dc03e7df0000, 0x423f1c01c0017008f81f07dc03e7df0000, 0xc03f1c01c0017008f81f07dc03e7df0000, 0x607fcf00c0060001f83f0fc7e7efc00000, 0x807fcf00c0060001f83f0fc7e7efc00000, 0x303fa1816000f03c001f07c3e3e7df0000, 0x503fa1816000f03c001f07c3e3e7df0000, 0x207f83c1c001e001f83f0fc7e1e3c00000, 0xc03f21816000f03c001f07c3e3e7df0000, 0x407f83c1c001e001f83f0fc7e1e3c00000, 0x283f938130047020fb0007c3e3e7df0000, 0x483f938130047020fb0007c3e3e7df0000, 0xa03f938130047020fb0007c3e3e7df0000, 0xc03f138130047020fb0007c3e3e7df0000, 0xa01f83c1c001e001f83f0fc7e1e3c00000, 0xc01f03c1c001e001f83f0fc7e1e3c00000, 0x607ff0003c01e001f83f0fc7e7efc00000, 0x807ff0003c01e001f83f0fc7e7efc00000, 0x341f380198023803800f7c01e1e3cf7800, 0x441f380198023803800f7c01e1e3cf7800, 0x381f30c1b000780603c003c1e1e3cf7800, 0x481f30c1b000780603c003c1e1e3cf7800, 0xa01f380198023803800f7c01e1e3cf7800, 0xc01f380198023803800f7c01e1e3cf7800, 0xc01f30c1b000780603c003c1e1e3cf7800, 0x71f380198010780798f1c0e0e03cf7800, 0x2e13301b00069809b130b0185830361b0, 0x78f3301b00063803b070e07070e073b80, 0x441f380198010780798f1c0e0e03cf7800, 0x831f380198010780798f1c0e0e03cf7800, 0xc01f380198010780798f1c0e0e03cf7800, 0x418f3301b00063803b070e07070e073b80, 0xe1f30c1b002078078c03c1e01e3cf7800, 0xc00f3301b00063803b070e07070e073b80, 0x481f30c1b002078078c03c1e01e3cf7800, 0xc3f7801e0000f80f9e07803e3e7df0000, 0xd1f2e01e000478079701c01ee03cf7800, 0x4f0167c187030030000f03c1e1e3cf7800, 0x503f78016000f00f001f07c3e3e7df0000, 0xc03f7801e0000f80f9e07803e3e7df0000, 0xe1810c1cf007800638c70e07070e073b80, 0x158186318303062061c340c6060f0319b0, 0x411f2e01e000478079701c01ee03cf7800, 0xc3f81e1e0000f80f9e07803e3e1c70000, 0xc01f2e01e000478079701c01ee03cf7800, 0x403f81e1e0000f80f9e07803e3e1c70000, 0x500780f03c0267a6633003c1e60c031800, 0x131fa1c07804c7b0000f03ce0e03cf7800, 0x501fa1c07804c7b0000f03ce0e03cf7800, 0xc00f01e1e0000f80f9e07803e3e1c70000, 0x831fa1c07804c7b0000f03ce0e03cf7800, 0xc01f21c07804c7b0000f03ce0e03cf7800, 0x1c3ff80001f00f8f01e07803e3e7df0000, 0x803ff80001f00f8f01e07803e3e7df0000, 0x2e1604d3c001626032c04c065830361b0, 0x23c16261360003a30307260300e1c73b80, 0x298f601d3c001c26033801c0e70e073b80, 0x33016261360003a30307260300e1c73b80, 0xc72f01cc0089809a2c04c585831061b0, 0xb92f01cc0089809a2c04c585881301b0, 0x1e12cc1c300a1821a8c10d180630c61b0, 0xb812cc1c300a1821a0c10c186630c61b0, 0xb8f2f01cc0083803a3801c7070e073b80, 0x10e12f01cc0089801a2c04c585830361b0, 0x11e12cc1c300a1801a8c10d180630c61b0, 0x231f3e0178043800780f03ce0e03cf7800, 0x27813b016c041c08390701c7070e073b80, 0x441f3e015804380078701c01e1e3cf7800, 0x431f3e0160043800780f03ce0e03cf7800, 0x1b812f01cc0083803a3801c7070e073b80, 0x1bc12d81c600cc00c2072600e0e1c73b80, 0xa01f3e0178043800780f03ce0e03cf7800, 0xc01f3e0178043800780f03ce0e03cf7800, 0xc031601c1e03c03c00781e00e0e1c73b80, 0x6181b0e000719c1e03c001c0e70e073b80, 0x433161e06603c03c000701cc0c01c73b80, 0xe1f7c01f000078078f03c1e01e3cf7800, 0x59811c1c30759c0038383018070e073b80, 0x670171c0c700079c038003c1e1e3cf7800, 0x3e017c01f000078078f03c1e01e3cf7800, 0x601f7c00f0007800780f3c1e01e3cf7800, 0x461f7c01c0007800780f3c1e01e3cf7800, 0x781c10c73049834604300c186630c61b0, 0x671c70063841c3039c03000e0e1c73b80, 0xc01f7c01f000078078f03c1e01e3cf7800, 0xb00f87006383e03e000701c7070e073b80, 0x138fc01c7c04e031c00701c7070e073b80, 0x2701c2607604303038980600e0e1c73b80, 0x243f38014604c000f81f7803e3e7df0000, 0xa03f38014604c000f81f7803e3e7df0000, 0x8f81c01c7c04e031c00701c7070e073b80, 0x243f29814604c000fa1f6003e3e7df0000, 0x443f29814604c000fa1f6003e3e7df0000, 0x9381c01c7c04e031c00701c7070e073b80, 0x607ff8001c00e001f83f0fc7e7efc00000, 0x807ff8001c00e001f83f0fc7e7efc00000, 0xe1f50c0b30187a078c0301801e3cf7800, 0x481f50c0b30187a078c0301801e3cf7800, 0x861f50c0b30187a078c0301801e3cf7800, 0xc01f50c0b30187a078c0301801e3cf7800, 0x303f63818e038038001f07c3e3e7df0000, 0x9981c01cf0078001c03831d8e70e073b80, 0x1c1f78017800078f80701c01e1e3cf7800, 0x503f63810e038038001f07c3e3e7df0000, 0x8c1fa6006707078381806001e1e3cf7800, 0xff0fc03f003f83f87f03c1e1e0000000, 0xc071601c7c031c31c00701c7e7efc00000, 0x4c71e01c1c031c31c00701c7e7efc00000, 0x7e10fc03f003f83f87f03c1e1e0000000, 0xc0310781e000c38c39f87e000001c73b80, 0xa181801cf0019c07c0f831d8e000073b80, 0x703fe38070038038001f07c3e3e7df0000, 0x803fe38070038038001f07c3e3e7df0000, 0x601f71c0c701c01c038003c1e1e3cf7800, 0x581f71c10701c01c038003c1e1e3cf7800, 0xc01f0fc03f003f83f87f03c1e1e0000000, 0xb00f80e07c00fc0fc03f0fc0e0e1c00000, 0xb814cc10bc0219b9a33230180630001b0, 0x2cc171812780039cc19801ccece0003b80, 0x28f171812780039cc38001ccece0003b80, 0x2cc17180c780cc103807660cece0003b80, 0x131f27c11f0407b0018f63c00003cf7800, 0x1cc131e14785038c0007660cece0003b80, 0x831f21c11f0407b0018f63c00003cf7800, 0x1c3f3f80e1f70f8000000003e3e7df0000, 0x20ffc00007f7c003f87f1fcfefe0000000, 0x80ffc00007f7c003f87f1fcfefe0000000, 0x40ffe00078003f83f87f1fcfefe0000000, 0x80ffe00078003f83f87f1fcfefe0000000, 0x40ff8e01c0003f83f87f1fcfefe0000000, 0x3fc18781e0000f80f81f07c3e3e7df0000, 0x3ff07fc1ff0ff8ff9ff7fc00000000000, 0x17813b006f84e381c10701c70000073b80, 0x1f0136605f85c38300071e000001c73b80, 0x20a944312036000e1a3c7006078a0319b0, 0x40a944312036000e1a3c7006078a0319b0, 0x150f42612606000bc2874610ec01c73b80, 0xc0a1440d20c6000e623370060668cc61b0, 0x250f42612606000bc2874610ec01c73b80, 0x510f42612606000bc2874610ec01c73b80, 0xd00f42612606000bc2874610ec01c73b80, 0xe00f02602606000bc2874610ec01c73b80, 0x60a1c40c20c6000e623370060668cc61b0, 0x610fc2602606000bc2874610ec01c73b80, 0x226142312136000c9a6c60098c04c361b0, 0x826142312136000c9a6c60098c04c361b0, 0x18a14cc13c06000c622303006668cc61b0, 0x21614a3130c6000b629318126804c361b0, 0x26a14cc13c06000e623303006668cc61b0, 0x25614b8126c6000b629340126184c361b0, 0x25614a4d2536000a9aac4015880b0361b0, 0xcc145c13c060006990c04c065830361b0, 0x2781f0000c701c1e03c001c0e70e073b80, 0x6781f00000701c1e03c001c0e70e073b80, 0x1a8145c13c0600049a2c04c065830361b0, 0x8b81c0c03436460398332f0780630001b0, 0x8781f0000c719c1e03c001c0e70e073b80, 0x200f45c13c0600069b2c04c06583036180, 0x9e01c0004334660198cc3c1e0060cc61b0, 0x208b45c13c0600069b2c04c065820361a0, 0x260ff0000c701c183b073018070e073b80, 0x4331d8008600c3b03998660c0c01c73b80, 0x228b45c13c0600069b2c04c045820361a0, 0x860ff0000c719c183b073018070e073b80, 0x9187cc0043346621830c30d8660c0c61b0, 0xe00f150038070009c08711c0e70e073b80, 0x1187c10c38070009808f03c1e6030f7800, 0x2187c10c3807000b808f03c1e6030f7800, 0x604fc0e03807000ac0a709c4eb09c03b80, 0x6029c10c3807000b808f03c1ee030f5800, 0xe00f00e03807000ac0a709c4eb09c03b80, 0xa00b05c14c058021601334d065830361a0, 0xd99480d4304603061034c19866ccc61b0, 0x1d81480d4304600061034c19866ccc61b0, 0x4599480d4304603061034c19866ccc61b0, 0x5581480d4304602061034c19866ccc61b0, 0x44a1470140340636013048c18668cc61b0, 0xc199480d4304603061034c19866ccc61b0, 0xc281480d40c418360103431601e3cf7800, 0xe019080c4304603061034c19866ccc61b0, 0xc481440d40c4183019c06306066ccc61b0, 0xc4a1440d40c4603019304b18078b0319b0, 0xd00744314304603061034cd8066ccc61b0, 0xd0a1440d40c4603019304f18078b0319b0, 0xe0f24614985802038603e1c00e1c73b80, 0x2a0f24614985002038603e1c00e1c73b80, 0x460f24614985802038603e1c00e1c73b80, 0x620f24604985002038603e1c00e1c73b80, 0x8c0f24614985802038603e1c00e1c73b80, 0xa80f24614985802038603e1c00e1c73b80, 0x2a0f25814385002038c03e1300e1c73b80, 0x620f25804385002038c03e1300e1c73b80, 0xa98128c178041822180c10ce66630c61b0, 0xa80f25814385802038c03e1300e1c73b80, 0x4a9583150c4603018304818678a0319b0, 0x14a158c153046020180c4318678b0319b0, 0x181f05614305800783c003c0e1e1cf3800, 0x281f05614305800783c003c0e1e1cf3800, 0x601f05604305800783c003c0e1e1cf3800, 0x405915814c058006c21809c0e4e1d03980, 0xd00f49814184c003c1e06600e0e1c73b80, 0xe00f09804184c003c1e06600e0e1c73b80, 0x216129816604062c001304ce68630c61b0, 0xa181283160c4182c004310c9e1ec0f7800, 0x1581e0c060c0e18818730cc787830001b0, 0x10f1f8001e000f8038781e03e3e1c70000, 0x1581e0c060c0e18819c340c606030c61b0, 0xcf1f8001e003c03c00701c3e3e1c70000, 0x1581e0c060c0c60861c340c6060f0319b0, 0x16078f01830207a060f00f0781e3c31800, 0x5431e60046000f80398761c30307df0000, 0x50f1f80018000f8038781e03e3e1c70000, 0x4c31f8001e003c03c00701c3e3e1c70000, 0x5607ec000f0207a060f00f0781e3c31800, 0x14b4ac11e04063c007310c260430861a0, 0x1a94ac11e04063c007310c260620c41b0, 0x10594ac11e04063c007310c260630061b0, 0x130f4a6119843030c18741cc0c01c73b80, 0x11494ac11e040638007310c260630861b0, 0x510f4a6111843030c18741cc0c01c73b80, 0x600f4a6019843030c18741cc0c01c73b80, 0x610f4a6011843030c18741cc0c01c73b80, 0x28074ac11e04063c007010c260630c61b0, 0x29094ac11e0401bc007813038100c319b0, 0x244f02e12584c022c2276004e0e9c03b80, 0x604f02e02584c022c2276004e0e9c03b80, 0xa40f02e12584c022c2276004e0e9c03b80, 0xe00f02e02584c022c2276004e0e9c03b80, 0xa41f270133046021820f3001e1e3cf7800, 0xa40f93012384c021c2076008e0ee073b80, 0xd00f098070050c26002701db04e1d83b80, 0xe00f098070050c26002701db04e1d83b80, 0xe00f13002384c021c2076008e0ee073b80, 0x461fa0c10c0187987bf0000001e3cf7800, 0x103f02b06185302c000701c3e267d30000, 0x500f02b06185302c000701c3e267d30000, 0xd00702b06185302c000701c3e267d30000, 0x4c0fa181180303b038180603e3e7df0000, 0xd0070ac06605062c001300ce68630c61b0, 0xe0070ac06605062c001300ce68630c61b0, 0x121f016053051826000f43d801e1cf3800, 0x124f01e051850c26002749d804e1c03b80, 0x221f016053051826000f43d801e1cf3800, 0x224f01e051850c26002749d804e1c03b80, 0x604f01e051850c26002749d804e1c03b80, 0x920f016053051826000f43d801e1cf3800, 0xa20f016053051826000f43d801e1cf3800, 0xe00f01e051850c26002749d804e1c03b80, 0x121f096053051826000f41d801e1cf3800, 0x920f1a0051850c23000741cc0f01c73b80, 0xa20f1a0051850c23000741cc0f01c73b80, 0x221f096053051826000f41d801e1cf3800, 0x121f540053051826000f43d801e3cf7800, 0x221f540053051826000f43d801e3cf7800, 0xd01f540053051826000f43d801e3cf7800, 0xe00b12c06606c003600c63026064c361a0, 0x81e1f0001430399460bc1cd780630001b0, 0xe00b14c05c07800298032b01826b0361a0, 0x83919805c0780029803230582631301b0, 0x87817000acc166081a3c00c7860c0319b0, 0xe1f1c3c70f3f83f8000000001e3cf7800, 0xc381181d8380e38e39f87e000000073b80, 0x206730cccf066018030003c1e1e3cc6000, 0x667c0ccf0078000780f301801e3cc6000, 0x2a810fc00f305999e23c00c061830001b0, 0x2a070f0c0cf0661f82f0030180000f7800, 0x28670ccc30f1861f83c0000001e3cc6000, 0x2a613f003c31618198030301860c0c61b0, 0x29873c0c30f18606600c3018060c0f7800, 0xe01919805c0780023807260700e6073980, 0xe03119805c0780023807260700e6073b80, 0xe03919805c0780029813230582631301b0, 0x29e1fc0003300186600c3c1e0060cc61b0, 0x320f0781898130230307260300e1c73b80, 0x6067c0ccf0078000780f3c1e01e3cc6000, 0x2e010c3cc334198660cc3c1e0060cc6000, 0x381930cc0cf0619e03c003c1e60c0c6000, 0x6199c0ccf0078000780f3c1e0060cc6000, 0x620f0780898130230307260300e1c73b80, 0x940f07818981b0230307260300e1c73b80, 0xaa01803c0f0078199a3333198060cc6000, 0xa81980cc3c01e00678c303c1e60c0c6000, 0xb00f07818981b0230307260300e1c73b80, 0xae01003cc334198660cc3c1e0060cc6000, 0xb81900cc0cf0619e03c003c1e60c0c6000, 0xab64319030782182cc4cd800608c41a0, 0x2a964319030782182cc4cd00060cc41b0, 0x5871b01c3c079c0600c001c0e70e073b80, 0x6031981c1e07c00338601800e0e6183b80, 0x12a164319030782102cc4cd00060cc61b0, 0xa9913310cc78001e03030d0660c0319b0, 0xb991c3130c66001e0303c060060c319b0, 0x48a164c190306626022c70c186080319b0, 0x1b811c3130c66001e0303c060060c319b0, 0x1b811c0d303660118030030181e3cf7800, 0x5e0110cd0337800780c003c1e1e3cc6000, 0xd60110cd0337800780c003c1e1e3cc6000, 0xc1e164319030782182cc4cd80060cc61b0, 0x61f1541033606181a033c1401e3cc6000, 0x88b15410c36061e02800cc466080c61a0, 0x22b55413300078798a330d041830c4000, 0x2067433103378000780f3c1e0060cc6000, 0x4199433103378000780f3c1e0060cc6000, 0xde01433103378000780f3c1e0060cc6000, 0x710155403300078398a330d061830c6000, 0x88f0550c0c2618198300fc5678a000000, 0x9870550c0c2618198300fc5678a000000, 0x41870550c0c2618198300fc5678a000000, 0xe10115403300078798a330d061830c6000, 0xf10115403300078398a330d061830c6000, 0xa392540c303860460c03c140060c319b0, 0xe192540c303860460c03c140060c319b0, 0x46192540c303860460c03c140060c319b0, 0x1e614cc0f0c606001803301801e3cf7800, 0xc4192540c303860460c03c140060c319b0, 0x2a6170c00f3061981a03331980000c61b0, 0x26614cc0f0c606001803301801e3cf7800, 0x8b8140f03f01e0199a3303018060c001b0, 0x8e614330fc078001e00c00c0660c0319b0, 0xf0f4660787403b30018060c0c01c73b80, 0x130f4660787403b30018060c0c01c73b80, 0x88710b078068c13000001c0ef01033980, 0x900f4660787403b30018060c0c01c73b80, 0x80f18c07806b010600800c26d84c36180, 0x180b24c078068612006004c06d84c361a0, 0x500b24c078068612006004c06d84c361a0, 0x1819268078068c12006001c0eb01c73980, 0x5019268078068c12006001c0eb01c73980, 0xa99153073059822188010c06e600c61b0, 0x5717807605b0203818260300e1c43a00, 0x247163070c58620986038080264d061b0, 0x25917807605b0203818260200e1c33980, 0x45917807605b0203818240300e1c33980, 0xc71166071858c203840300c00e1c73b80, 0x138116c073059820180c2301806f0319b0, 0xc10f19805604f020381861c30301c73b80, 0xe00f19805e04f020381861c30301c73b80, 0x420f17806605b0203818260300e1c73b80, 0xb818cc104364619823010c066630c61b0, 0x4261163060c58620986038080264c361b0, 0xb818cc10436461982302301806f0319b0, 0x438116c063059822180c2301806f0319b0, 0xe0fb30100719c19c038301800e1c73b80, 0x1e0f8f0100761c0600c00e0700e1c73b80, 0x5c0187810183038339e07800e0e6183b80, 0x4c3187818003038339e07800e0e6183b80, 0x8a718b0100761c1e02c001c0e70e073b80, 0x980f8f0100761c1e03c00e0700e1c73b80, 0x9e0183c140358606183c3c1e01830319b0, 0x960783c140358626003c3c1e01830319b0, 0x98718f0100761c1e03c00e0700e1c73b80, 0xa03187810077000c39e078030301c73b80, 0xa9954304f0478281a004cd00060cc61b0, 0x1f813f017c040381c0380e00e0e1c73b80, 0x23f13f017c040381c0380e00e0e1c73b80, 0x2f813f017c040381c0380e00e0e1c73b80, 0x89e1cc004f0478281a0c30c781830319b0, 0x8661e0001330e1b061c330c1860c0c61b0, 0x89e1c80c4f0478281a0c700781830319b0, 0x130fa060187703830198660c0c01c73b80, 0x6007c00c30c606198330301801e3cf7800, 0x150fa060187703830198460c0c01c73b80, 0x1c0fa060187703830198660c0c01c73b80, 0x8a61c00c3301e01e1ac30301860c0c61b0, 0x8999c00ccc078001e0303319860c0319b0, 0x5616180e0c3060c01e050026064c361b0, 0x61f80cc30c607998330301801e3cc6000, 0x66780cc30c607998330301801e3cc6000, 0x181f80cc30c607998330301801e3cc6000, 0x406780cc30c607998330301801e3cc6000, 0x4a078c0c0cc6079e02c00301860c0f7800, 0x580780cc30c607998330301801e3cc6000, 0x861980cc30c607998330301801e3cc6000, 0xa981803ccc058181e03c3319860c031800, 0x12b0bc09b03d830604300c860430c41a0, 0x138f67009c730381c1f87e000000073b80, 0x6390b3098c3c6301870080c0600c319b0, 0x82b0bc09b03d830604200c860630c41a0, 0x8390b3098c3c63018600c0e0600c319b0, 0x8670bc09b03d830604000c860630c61b0, 0x9290b0c9833c1b180480309810c0f5800, 0x9390b3098c3c63018600c0e0400c319b0, 0xa390b3098c3c63018600c0c0600c319b0, 0x2b91c308cc1e61818c30c0406080319b0, 0x11a10b3098c3c631004300c860680f7800, 0x22991cc08f01581860cc00c06060cc61b0, 0x22a11f00b3015006603c03018060c319b0, 0x21290b0c983381b1804c0309810c0f5800, 0x21190bc09b039830604300c860630c61b0, 0x21a10b3098c38631804300c860680f7800, 0x23190bc09b031830604300c860630c61b0, 0x26190bc09b025830604300c860630c61b0, 0x31a10b3098c38631004300c860680f7800, 0x48290bc09a03d830184803098180c319b0, 0x140718f18cc0998981c37001860c0001b0, 0x15811e31e3002780784300ce66600c6000, 0x26610cf0cf006618630c30180060c319b0, 0x6670cf0cf007e18630c30180060c001b0, 0x7f071c1c70e381f83f0fc7070e000000, 0xc00f1f018383e03e00380e00e0e1c73b80, 0x8c0f87018383e03e00380e00e0e1c73b80, 0x3c0f9f018380e00e00380e00e0e1c73b80, 0xc1814c00c0761c1e03c001c0e70e073b80, 0x8781c000c0761c1e03c001c0e70e073b80, 0xf00101e00673c03038781e0cece0003b80, 0xc181401d0387800638c73e1f0000073b80, 0x15811e319b03062060300c08606f0319b0, 0xf80100cc00f1860783c00cc661e3cc6000, 0x560118f10cc0998199c330c1860c0001b0, 0x2867f00000f1860783c00cc661e3cc6000, 0xd40111e119803383398761cc0c00003b80, 0xd60110f10cc0998199c330c1860c0001b0, 0xd03107816600c38c399866000001c73b80, 0xc331198186030c30c1806000e0e1c73b80, 0x2e16300fc038000982c04c065830361b0, 0x7801f00000f1860783c00cc661e3cc6000, 0x8067f00000f1860783c00cc661e3cc6000, 0xa677c0053301980780c3c1801e3cc6000, 0xff01fc07f1f81f83f003c1e1e0000000, 0x381f01fc07f1f81f83f003c1e1e0000000, 0x3e017c0053301980780c3c1801e3cc6000, 0x80677c0053301980780c3c1801e3cc6000, 0x807ff0000c719c01f83f31d8e70e000000, 0x807fb30100719c01f83f31d8e70e000000, 0x8671b30100719c01f83f31d8e70e000000, 0x66750cc30f1861f83c0000001e3cc6000, 0x2f070c7031a7a5984c2c06018c0c4000, 0x286750cc30f1861f83c0000001e3cc6000, 0x22f070c7031a7a5984c2c04018c0c4000, 0x5a722508704e03000d34b0265030341b0, 0x242722508704e03000d34b0265030341b0, 0x49f615188c081b0004f6c0988680f5800, 0x109f615188c081b0004f6c0988680f5800, 0x1207615188c081b0004f6c0988680f5800, 0x2499615188c081b0004f6c0988680f5800, 0x2c09615188c081b0004b6c0988680f5800, 0xe01322508704e03000d34b026503034130, 0xe40722508704e03000d34b0265030341b0, 0xec0122508704e03000d34b0265030341b0, 0x3099615188c081b0004f6c0988680f5800, 0x5a72114870489b000d34b1805820361a0, 0x9261191087048e30009848d80460cc19b0, 0x5a72214870489b000d34b1805030361a0, 0x25812114870489b000d34b1805820361a0, 0x10e12214870489b000d34b1805030361a0, 0x31812114870089b000d34b1805820361a0, 0x42072114870489b000d34b1805820361a0, 0x45072114870489b000d34b1805820361a0, 0x11a72214870489b000d34b1805030361a0, 0x120b2214870489b000d34b1805030361a0, 0x12272214870489b000d34b1805030361a0, 0x25812214870489b000d34b1805030361a0, 0x30c12214870089b000d34b1805030361a0, 0x31812214870089b000d34b1805030361a0, 0x410b2214870489b000d34b1805030361a0, 0x42072214870489b000d34b1805030361a0, 0x45072214870489b000d34b1805030361a0, 0xc2052114870489b000d34b1805820361a0, 0xc5052114870489b000d34b1805820361a0, 0xe5012114870489b000d34b1805820361a0, 0x49f255098c4a630004f6c0068680f5800, 0x65012214870489b000d34b1805030361a0, 0xa91255098c4a63000076c0068680f5800, 0xc91255098c4a63000076c0068680f5800, 0xe09255098c4a630004b2c0068680f5800, 0x1047255098c4a630004f6c0068680c5800, 0xc2052214870489b000d34b1805030361a0, 0xc4052214870489b000d34b1805030361a0, 0x240f255098c4a430004f6c0068680f5800, 0x2c09255098c4a430004b6c0068680f5800, 0x3007255098c0a630004f6c0068680f5800, 0x3043255098c0a630004f6c0068680e5800, 0x4d1215494c4a1b0007361060e600441a0, 0x4e7215494c4a1b0007363060e600c41a0, 0x10d1215494c4a1b0007363060e600441a0, 0x10e7215494c4a1b0007363060e600c41a0, 0x1125215494c4a1b0007363060c200c41a0, 0x1143215494c4a1b0007363060a400c41a0, 0x3061215494c0a1b0007363060e600c41a0, 0x2a9460d4434181a1b3023010e020c41b0, 0x42b460d4434181a1b3022018e030c41a0, 0x6e7460d4434181a1b3023018e030c61b0, 0x103946c14704061b030c20c06980c319b0, 0x2429463144c4019a63032806086c0f5800, 0x2427460d4434061a1b0c2806098c0f6000, 0x2687460d4434181a1b3023018e030c61b0, 0x4c925408b0436300073620468600061b0, 0x408b25408b0436300073630468600061a0, 0x448925408b0436300073620468600061b0, 0x22b60558230e03800532b05026b1041a0, 0x24b60558230e03800532b01026b1041a0, 0x108fe0602600e0380047260700e6073b80, 0x6a760558230e03800532b05826b1041a0, 0x700fe0602600e0380047260700e6073b80, 0x7019e0602600e0380047260700e6073980, 0x868fe0602600e0380047260700e6073b80, 0x109560558230e03800532b0582691040a0, 0x10a760558230e03800532b05826b1041a0, 0x22b60718230e03800532b05026b1001a0, 0x118360558230e03800532b05824b1041a0, 0x422960718230e03800532b05026b1001b0, 0x302760558230e03800532b05826b1041a0, 0x303560558230e03800532b05826b1000a0, 0x804760718230e03800532b05826b1001b0, 0x10a7e0300230e03800532b05826b1061b0, 0x3027e0300230e03800532b05826b1061b0, 0x3047e0300230e03800532b05826b1061b0, 0x46a1e0300230e03800532b05826b1061b0, 0x50a1e0300230e03800532b05826b1061b0, 0x7021e0300230e03800532b05826b1061b0, 0x8047e0300230e03800532b05826b1061b0, 0x86a7e0300230e03800532b05826b1061b0, 0xb027898181c0e0380053230582631301b0, 0xb039898181c0e0380053230582631301b0, 0x1079e00c13010626003c3c198060c319b0, 0x15902b180710c2c00787800e061c33980, 0x81f9e00c13010626003c3c198060c319b0, 0x8261e00c13010626003c3c198060c319b0, 0x105902b180710c2c00787800e061c33980, 0x10f102b180710c2c00787800e061c33980, 0x94479240063509a60103700585831061b0, 0x30c102b180710c2c00787800e061c33980, 0x43f102b180710c2c00787800e061c33980, 0xb08102b180710c2c00787800e061c33980, 0xb08302b180710c2c00787800e061833980, 0xb08702b180710c2c00787800e061033980, 0x574c6149840394c2071810ec07d40000, 0x794c3148c40994621318126c07c30000, 0x53f4c6149840394c2071810ec07df0000, 0x5614c3148c40994621310126807cf0000, 0x104f4d814e04039602070610e306183b80, 0x10594c614984039482071810ec07d30000, 0x801f22c0154407b8003c30d0618a031800, 0x25314c6149840394c2071810ec07df0000, 0x98753013c00079e630c00c0660c0f7800, 0x38091541c030781842083c1401830319b0, 0x41891541c08078181a033c140060cc61b0, 0x42891541c08078181a033c140060cc61b0, 0xc01f53013c00079e630c00c0660c0f7800, 0xc21953012c00079e630c00c0660c0f7800, 0xe6154c10f01018798c3331980000c61b0, 0x2a6154c10f01018798c3331980000c61b0, 0x61f4cc1f00007819833301801e3cc6000, 0x6674cc1f00007819833301801e3cc6000, 0xc01f4cc1f00007819833301801e3cc6000, 0x3875701cc0007981a033301860c0f7800, 0x6875701cc0007981a032301860c0f7800, 0x7875701cc0007981a030301860c0f7800, 0x481957018c0007981a033301860c0f7800, 0x66780cd3c0007867bc30301860c0c6000, 0xa78180cd3c0007867bc30301860c0c6000, 0x7e10298055181a982c003018122895000, 0x60705a0055181a982c0030081e0875000, 0x6a305a0055181a982c0030081e0875000, 0xa610298055181a982c003018122895000, 0xa1705a0055181a982c0030081e0875000, 0x21e90298055181a982c003018122895000, 0x28690298055181a982c003018122895000, 0x460505a0055181a982c0030081e0875000, 0x464505a0055181a982c0030081e0855000, 0x4a1505a0055181a982c0030081e0875000, 0x4a5105a0055181a982c0030081e0875000, 0x4a5505a0055181a982c0030081e0855000, 0x501505a0055181a982c0030081e0875000, 0x685105a0055181a982c0030081e0875000, 0x701105a0055181a982c0030081e0875000, 0x68b0684154186281ac00c00038a0219a0, 0x207915414c058001e02c0cc46668c001b0, 0x20b915414c058001e02c0cc46668c001b0, 0x407915414c058001e02c0cc46668c001b0, 0x423915414c058001e02c0cc46668c001b0, 0x278114c140c4181e02c00f018060c319b0, 0xf0010684154186281ac00c00038a0219b0, 0x43e114c140c4181e02c00f018060c319b0, 0x478114c140c4181e02c00f018060c319b0, 0x2819e1004a01c030c1401800eb01c73980, 0x8c19e1004a01c030c1401800eb01c73980, 0x7f0a6025418630183c080664eac00000, 0x43f0a6025418630183c080664eac00000, 0x47f0a6025418630183c000664eac00000, 0x799303cf0c1e60600c000c0660c0f7800, 0xc070a6025418630183c080664eac00000, 0x10790a6025418630183c080664eac00000, 0x1e19303cf0c1e60600c000c0660c0f7800, 0x20670a6025418630183c080664eac00000, 0x30610a6025418630183c080664eac00000, 0x61f01980553018e190c3c060182095000, 0x42b08a82151e032188c0001e60c055000, 0x59f08a82151e032188c0001e60c055000, 0xc8708a82151e032188c0001e60c055000, 0x228901980553018e190c3c060182095000, 0x238101980553018e190c3c060182095000, 0x111908a82151e032188c0001e60c055000, 0x201f08a82151e032188c0001e60c055000, 0x430501980553018e190c3c060182095000, 0x280708a82151e032188c0001e60c055000, 0x301908a82151e032188c0001e60c055000, 0x4c0501980553018e190c3c060182095000, 0xe30101980553018e190c3c060182095000, 0x181f303ccf079800000030d861830f7800, 0x1987303ccf079800000030d861830f7800, 0xc01f1501c0006198623030d061830f7800, 0x1aa18541c00078101a0c3c140060cc61b0, 0x22a18541c00050181b0c3c140060cc61b0, 0x2a818541c00058181a0c3c140060cc61b0, 0xb0190541830260181b0c3c140060cc61b0, 0x2661050d80326018633030d001830f7800, 0x45418541c00078181b0c14140060cc61b0, 0xc419050d80326018633030d001830f7800, 0xc819050d80326018633030d001830f7800, 0xc921050d80326019830c30d0040c0c61b0, 0xcc19050d80326018613030d001830f7800, 0xc0470541c00078181b0c3c140060cc61b0, 0xc1410541c00078181b0c3c140060cc61b0, 0x10a7055180c2181c00c30cc4678a0001b0, 0x22291541830260181a0c3c140060cc41b0, 0x26191541830260181a0c3c140060cc61b0, 0xcc01055180c2181e00c30cc4678a0001b0, 0xcd01055180c2181e00430cc4678a0001b0, 0x41f2940f0010780783320198668cc6000, 0xc01f1d00f0016606600f0c160060cf7800, 0x61f23303cc1879983f000000060cf7800, 0x119923303cc1879983f000000060cf7800, 0xc01f2940f0010780783320198668cc6000, 0xab014ce0311e01e130301986680001a0, 0x88b014ce0311e01e130301986680001a0, 0x860723303cc1879983f000000060cf7800, 0xc0b014ce0311e01e130301986680001a0, 0x82e1203c03f07999833c30d06183000000, 0x838720f00fc0679e03f003c18000031800, 0x7870d30b0c1780783c3000601800319b0, 0x1e7c330133481a7810f33d800000c6000, 0x21fc40c0cc3062c60436c08006c0f7800, 0x5581ab0140c4218980730cc9e1e00c6000, 0xab8f0103c0e1b661330cc186080001a0, 0x2a98f0103c0e1b661330cc106080001b0, 0x6a18c310f0087b1e1c320c40183031800, 0x34818cc10cc099a1e1c320c1860c0001b0, 0xc0788f01c367818790c30060183031800, 0xb818e3007379806780f10c066000c6000, 0xb818e30c4379804600c10c0660c0f7800, 0x207f83e0c077e001c0380fc7e0e1c00000, 0x2e0188f01c347818780f30060183031800, 0x607183e0c077e001c0380fc7e0e1c00000, 0x7f263118c421a1804f0fc8666c000000, 0x2fc0500c31818a7ab31316018c0c4000, 0x8057c0500c31818a7ab31316018c044000, 0x5f061c60714fab389858030c06100000, 0xc0f2e615e010fa338181800e0e6180000, 0x781390d68c0b98de1300c0000630001b0, 0xc381381d6380e38fc1c070000000073b80, 0x2a7e02840521826030014d5826b0360a0, 0x2a7302980521806030014d5826b0360a0, 0x8a7302980521806030014d5826b0360a0, 0x180b302980521806030014d5826b0360a0, 0x1815302980521806030014d5826b0360a0, 0x1827302980521806030014d5826b0360a0, 0x1227e02840521826030014d5826b0360a0, 0x300be02840521826030014d5826b0360a0, 0x3207e02840521826030014d5826b0360a0, 0x7015e02840521826030014d5826b0360a0, 0x7205e02840521826030014d5826b0360a0, 0x34070a6022c21624c3001010ec01c33980, 0x61070a6022c21624c3001010ec01c33980, 0x60313060c2561186030014d5826b1021a0, 0xf0070a6022c21624c3001010ec01c33980, 0x84b610423121624c3001210ec01823180, 0x80473060c2561186030014d5826b1021a0, 0xc90d610423121624c3001210ec01823180, 0xa00b3060c2561106030014d5826b1021a0, 0xc91d610423121624c3001210ec01823080, 0x600bb8001507800198cc3c140060cc61a0, 0xa00bb8001507800198cc3c140060cc61a0, 0x8587c0c02c34660198f30f1f80000001b0, 0x9581c0c02c34660198f30f1f80000001b0, 0x601fca40160610061b0c10d061830f7800, 0x6521ca40160610061b0c10d061830f7800, 0x801fca40160610061b0c10d061830f7800, 0x1d218a40d4061800180c08c6658f0001b0, 0x1f818a40d4061800180c08c6658f0001b0, 0x406b8a40d40618041a0c08c6658f0001a0, 0x7f15c00f319e01f80f30d06183000000, 0x600b8a40d40618041a0c08c6658f0001a0, 0xae115c00f319e01f80f30d06183000000, 0xa00b8a40d40618041a0c08c6658f0001a0, 0xd6115c00f319e01f80f10d06183000000, 0x7f8ac100f618061b0c10d6618f000000, 0x7f0ac017001f879b3c10d06183000000, 0xc01f0ac017001f879b3c10d06183000000, 0x5f015c02f0c3b0389858030c02100000, 0x683128414522a207b000f10438a021800, 0x53f015c02f0c3b0389858030c02100000, 0x987128414522a207b000f10438a021800, 0x2e149044150ca0b83c0048065030341a0, 0x3a149044150ca0b83c0048065030341a0, 0x65949044150ca0b83c0048065030341a0, 0x70949044150ca0b83c0048065030341a0, 0x19a1128414522a007b000f10418a021800, 0x8e149044150ca0b8380048065030341a0, 0x2253128414522a207b000f10438a021800, 0x150b49044150ca0b83c0048065030341a0, 0x2603128414522a207b000f10438a021800, 0x4871128414522a207b000f10438a021800, 0x4961128414522a207b000f10418a021800, 0x5961128414522a007b000f10418a021800, 0x28e149044150c20b8380048065030341a0, 0x465149044150ca0b83c0048065030341a0, 0x46c149044150ca0b83c0048065030341a0, 0x46d149044150ca0b83c0048065010341a0, 0x64c149044150ca0b83c0048065030341a0, 0x64d149044150ca0b83c0048065010341a0, 0x66d1490441504a0b83c0048065010341a0, 0xa750c12050853051054c18026b0360a0, 0x22750c12050853051054c18026b0360a0, 0x4a750c12050853051054818026b0360a0, 0xca750c12050853051044818026b0360a0, 0x2ca750c12050843051044818026b0360a0, 0x2d8150c12050853051054c18026b0360a0, 0x318150c12050853051054c18026b0360a0, 0xd18150c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def T18 : List ℕ := [0x5f81207fc00003f7e001f83f0fc7e7efc00000, 0x1ff01ff03fc0ff07f87f8ff3fdfe000000000, 0xf0017f811f0003f01f81f83f0fc7e7efc00000, 0x87817f81f00003f01f81f83f0fc7e7efc00000, 0x8f817f81e00003f01f81f83f0fc7e7efc00000, 0x807f607fc000fc07e001f83f0fc7e7efc00000, 0x80ff40ff8001f8003f83f87f1fcfefe0000000, 0xf001307f00fc03f3e03e003f0fc7e7efc00000, 0xf801383f007c01f1f01f03e007c3e3e7df0000, 0xf00180ff1e0007f03f83f87f1fcfefe0000000, 0xf801c07f0f003c001f81f83f0fc7e7efc00000, 0xfc011c3f007c01f00f8f01e07803e3e7df0000, 0x9f81207fc00003f7e001f83f0fc7e7efc00000, 0x8f0180ffe00007f03f83f87f1fcfefe0000000, 0x9f0180ffc00007f03f83f87f1fcfefe0000000, 0x7f0140ff81fc00003f83f87f1fcfefe0000000, 0xfe0101ff03fc0ff07f87f8ff3fdfe000000000, 0xff0180ff000007f03f83f87f1fcfefe0000000, 0x41c18e016381f0000f80f81f07c3e3e7df0000, 0x66019e01838001f67000f81f07c3e3e7df0000, 0x9f81807fc00003f7e001f83f0fc7e7efc00000, 0x3e01a1c19c0081f00f87001f07c3e3e7df0000, 0x1f80007810f0203f01f81f83f0fc7e7efc00000, 0x1e000007f00fefc07e001f83f0fc7e7efc00000, 0x1f0000f811f0203f01f81f83f0fc7e7efc00000, 0x1c0003f0001fe07f83f83f87f1fcfefe0000000, 0x407f3f81e0007c001f81f83f0fc7e7efc00000, 0x807f3f81e0007c001f81f83f0fc7e7efc00000, 0x8f81407fe0007c001f81f83f0fc7e7efc00000, 0x8f81807fe0007c001f81f83f0fc7e7efc00000, 0x6073181d80080f0078981f03c0181e3cf7800, 0x67c1183ff00001f00f9f03e007c3e3e7df0000, 0x87c1183ff00001f00f9f03e007c3e3e7df0000, 0x407f3f81f0003c001f81f83f0fc7e7efc00000, 0x807f3f81f0003c001f81f83f0fc7e7efc00000, 0x8781407ff0003c001f81f83f0fc7e7efc00000, 0x87c1803ff00001f00f9f03e007c3e3e7df0000, 0xe007e0613c003c06060780f003c1e1e3cf7800, 0x30c1903fd8001e000fbc001f07c3e3e7df0000, 0x801f81e13c0133366601983333198060cc6000, 0xa819e0610f00b0c580261b3000c0678f0319b0, 0xae01f80103c01330199660cc0cd98060cc61b0, 0x4e01780183c00030e191e03c30c781830319b0, 0x603f1fc1f8001e00f000f81f07c3e3e7df0000, 0x83c1603ff8001e00f000f81f07c3e3e7df0000, 0x4f013b01b60107000793807003c1e1e3cf7800, 0x1c314cc159e11984038f01806000e0e1c73b80, 0x1f01730176604781038038071e0c0c01c73b80, 0x17814d817b0183808380390701c7070e073b80, 0x3e0159813f0033807c01c03801c0e0e1c73b80, 0x2e17801cf00013016069b2c04c065830361b0, 0x71e10e1ffc0000f0078078f03c1e01e3cf7800, 0x701e701fe03e7003803800f03c1e01e3cf7800, 0x5f013f01be0107000783807003c1e1e3cf7800, 0x1e01861f33c153356600180c0c180060cc6000, 0x7e007e01fc0200f0078078f03c1e01e3cf7800, 0x121c0d800407c3e078000fc1f87c3e3e7df0000, 0x13000007e60ff83fbe03e003f0fc7e7efc00000, 0x807f307fe00003f3e03e003f0fc7e7efc00000, 0x1f000007e00fe03fbe03e003f0fc7e7efc00000, 0x59815701b6010302c601e2030f08606f0319b0, 0x516154c1a78100c2f020621363026064c361b0, 0x52615419a0f10c021e2603033c198060c319b0, 0x4a815181803d030261a19a0c3cd661830c6000, 0x140e0bc00803d980007c07df07c01e1e3cf7800, 0x51314c31b0610601cc1b01e001c0e0e1c73b80, 0x13800003e707fc1f9f01f03e007c3e3e7df0000, 0x803f383ff00001f1f01f03e007c3e3e7df0000, 0x42875807ac0d03026187830c3c1601830c61b0, 0x1f800003e007e01f9f01f03e007c3e3e7df0000, 0x20590f01946126048824386001c0ef01c33980, 0x55814b818f01038660083a070e0700e1c73b80, 0x3e00e600238041f00f80f8e007e3f3e7df0000, 0x70c0bc00078078000fc0fc1f07c3e3e7df0000, 0x121c09e00838101f78000fc1f87c3e3e7df0000, 0x61e0f8000f0000f807c1f83f0fc7e1e3c00000, 0x7800607fc0fe3c01e001f83f0fc7e7efc00000, 0x807f607ff0003c01e001f83f0fc7e7efc00000, 0x1f800007f00fe3c01e001f83f0fc7e7efc00000, 0x28b02e13301b00069809b130b0105820361a0, 0x30b02e13301b00069809b130b0105030361a0, 0x50b02e13301b00069809b130a0185030361a0, 0x7c00cf00203c00f0c783800f83ee0e03cf7800, 0x861f0e1f30c1b002078078c03c1e01e3cf7800, 0xc01f0e1f30c1b002078078c03c1e01e3cf7800, 0x2e1c0273301b00069809b130b0185830361b0, 0x7980de00031c007183803c078e07070e073b80, 0xc01f481f30c1b002078078c03c1e01e3cf7800, 0x58079861430d0f01861e03c00cc661830c61b0, 0x3e01e60110cc8cc0660198cc3c1e0060cc61b0, 0x5f00f300083c00f23803800f1c01f1f3cf7800, 0x6a015601803c0f0119a198cc33198060cc6000, 0xaa015601803c0f0119a198cc33198060cc6000, 0x1581c08706318303062061c340c6060f0319b0, 0x140e03f00863de00007c07c0f03ce0e03cf7800, 0xc0f0fc00001e00780f80f9e07803e3e1c70000, 0x7c001c3f387e01f00f8f01e07803e3e7df0000, 0x803f1c3ff80001f00f8f01e07803e3e7df0000, 0x1fc00003f007e01f00f8f01e07803e3e7df0000, 0x50b02e1604d3c001626032c048065030361a0, 0xb900c72f01cc0089809a2c04c585801001b0, 0x2f01872c0dc030a60262b01316018c0f4000, 0xf00ec3c00062018bc03c00781e00e0e1c73b80, 0x82b0781c10c73049834604200c186630c41a0, 0x28290781c13073049034184803006780c319b0, 0x1c3800c70601f807be03e000701c7070e073b80, 0x443f243f38014604c000f81f7803e3e7df0000, 0xc03f243f38014604c000f81f7803e3e7df0000, 0x7c00a0c09e0001f00f8f001f87e3e3e7df0000, 0xc03fa03f38014604c000f81f7803e3e7df0000, 0x50c0a0c09e0001f40fbc001f87e3e3e7df0000, 0x443f243f29814604c000fa1f6003e3e7df0000, 0xc03f243f29814604c000fa1f6003e3e7df0000, 0x50c0acc0860001f40fbc001f87e3e3e7df0000, 0xa03f443f29814604c000fa1f6003e3e7df0000, 0x7c00607fc0fe1c00e001f83f0fc7e7efc00000, 0xa06046600c3d00f660187f0fb01801e3cf7800, 0x861f0e1f50c0b30187a078c0301801e3cf7800, 0xb86046600c3d00f060187f0fb01801e3cf7800, 0x233183c13860e787300039806000e0e1c73b80, 0x2cc198c10e60f984cc00380701cc0c01c73b80, 0x173000ce0983c070307f07d806001e1e3cf7800, 0x7e100ff0fc03f003f83f87f03c1e1e0000000, 0x180fc00f1f018383e01e003801c0e70e073b80, 0xf00ecf8000e2038b1c31c00701c7e7efc00000, 0x1300ec38018e2638b1c31c00701c7e7efc00000, 0xc01f07e10fc03f003f83f87f03c1e1e0000000, 0xc3c0fc0000620188c38c39f87e000001c73b80, 0x71c0703fe07e70038038001f07c3e3e7df0000, 0x31312c3170613980039b01e001c0e0e7df0000, 0x32612c6170c0c3c0661019033319866cc001b0, 0x11991c19363158c5218180436c08606c0f7800, 0x1800000fefe0007f83fc3f87f1fcfefe0000000, 0x80ff20ffc00007f7c003f87f1fcfefe0000000, 0x1e00000fe3e0007f83fc3f87f1fcfefe0000000, 0x13000cf0001fe07f83f83f87f1fcfefe0000000, 0x80ff40ffe00078003f83f87f1fcfefe0000000, 0x1f0000f0001fe07f83f83f87f1fcfefe0000000, 0x10700f80001fe07f83f83f87f1fcfefe0000000, 0x80ff40ff8e01c0003f83f87f1fcfefe0000000, 0x3ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0x103c03c007f83fe080f80f81f07c3e3e7df0000, 0x19c116c139806674fc0039182600e0e0003b80, 0x11e11c6136c05bc539806043630860630001b0, 0x214320a944312036000e1a3c7006038a0219b0, 0x814320a944312036000e1a3c7006038a0219b0, 0x814340a944312036000e1a3c7006038a0219b0, 0x274126a14cc13c06000e623303006268cc61b0, 0x258925614b812636000b1a9c401380660c19b0, 0x250b25614a4d2536000a9aac4015880b0361a0, 0x200f0cc145c13c060006990c04c06583036180, 0x200f0cc145c13c060006e10307018460cc1980, 0x208b0cc145c13c060006990c04c065820361a0, 0x82e19861c0004c3586061b0c30d061830f7800, 0x2215208b45c13c0600069b2c04c025820360a0, 0x19e0020668331c30186061cc3b0d8660c0c61b0, 0x2b801d80e3004381038838070e0700f1e73b80, 0x1f01cc0e1805181438438874610e001e7bb80, 0xd141d0a1440d40c4603019304f18038b0319b0, 0x4b30a430b6010070f013c26001c0f0f1c73b80, 0xaa21a98128317804062380031c0d8780c319b0, 0x4bc0a130b1810071b01cc21801c0e0e1e7bb80, 0x405304a958315044603018304818678a021930, 0xac021b0b0603c078001380709c0e4e1d83fc0, 0xe00f601f05604305800783c003c0e1e1cf3800, 0x4063405915814c058006c21809c0e4e1c03180, 0x1cc02c309e000780f00cc00781e0e0e1c73b80, 0xa221a181280d6034062c00701c0c66630c61b0, 0x10780c060403dc0c078181f038f0781e3c31800, 0x2b81178183c180c101a0183c0f0781e3c31800, 0x280701a94ac11e04063c007010c260620c41b0, 0x290301a94ac11e04063c007210c260420c41b0, 0xa40f244f02e12584c022c2276004e0e9c03b80, 0x4f8098608f010304079e000f03e1f1e3cf7800, 0x1278090709b01038403b6010701c700f1e73b80, 0x13c038c0a061360043803b1821c0e301e7bb80, 0xe00fd00f098070050c26002701db04e1d83b80, 0x13c038c0a1e1300043803b1821c0e301e7bb80, 0xd007e0070ac06605062c001300ce68630c61b0, 0x601f121f016053051826000f43d801e1cf3800, 0xe00f121f016053051826000f43d801e1cf3800, 0x224f124f01e051850c26002749d804e1c03b80, 0x604f124f01e051850c26002749d804e1c03b80, 0xe00f124f01e051850c26002749d804e1c03b80, 0x501f221f016053051826000f43d801e1cf3800, 0xd00f221f016053051826000f43d801e1cf3800, 0x504f224f01e051850c26002749d804e1c03b80, 0x604f224f01e051850c26002749d804e1c03b80, 0xd00f224f01e051850c26002749d804e1c03b80, 0xe00f224f01e051850c26002749d804e1c03b80, 0x33028f0a1e1300043a43b0021c0ec01e7bb80, 0xa20f604f01e051850c26002749d804e1c03b80, 0xe00f604f01e051850c26002749d804e1c03b80, 0x2f02980a301318013a13b1809c0e4e1c03fc0, 0xa20f920f016053051826000f43d801e1cf3800, 0x2f02980a361300013a13b1809c0e4e1c03fc0, 0xe00f920f016053051826000f43d801e1cf3800, 0xd00fa20f016053051826000f43d801e1cf3800, 0x3f028f0a1e1300043a43b0021c0e001e7bb80, 0x221f121f096053051826000f41d801e1cf3800, 0x501f121f096053051826000f41d801e1cf3800, 0x601f121f096053051826000f41d801e1cf3800, 0x37002830a0611e0003a039e01e00f0f1c73b80, 0xa20f920f1a0051850c23000741cc0f01c73b80, 0xe00f920f1a0051850c23000741cc0f01c73b80, 0xd00f121f096053051826000f41d801e1cf3800, 0xe00f121f096053051826000f41d801e1cf3800, 0x37002830a661060003a039e01e00f0f1c73b80, 0xd00fa20f1a0051850c23000741cc0f01c73b80, 0x12c02980a361300013a03b1809c0e4e1d83fc0, 0xd00f221f096053051826000f41d801e1cf3800, 0xae002e60a0c13c0007a078c003e1f1e3cf7800, 0x802f8187f00014c0279580b313d6618c0c4000, 0x1e1800a0604cca0c11e099a3c30d9861c2001b0, 0xe015e00b12c06606c003600c63026064c360a0, 0x80b986197000acc1660982c30c1866080319b0, 0x29862e06f00c14c0061580301316018c0c5833, 0xe015e00b14c05c07800298032b01826b0360a0, 0xfe10e1f1c3c70f3f83f8000000001e3cf7800, 0x300fc00f26616600cc33001f07ccece6180000, 0xcc0ef07007021c08e38e39f87e000000073b80, 0x606606670ccef0078000780f301801e3cc6000, 0x186619e0f300033819d8030003c1e1e3cc6000, 0x2a1926190f300fc0781e1ac30c0600000319b0, 0x60670667c0ccf0078000780f301801e3cc6000, 0x2f2a810f0c0cf047999a330301860c0c4000, 0x1e6006660bccc3c47e0018c3031980102001b0, 0x34812a810fc00f305989e23c00c061830001b0, 0x55012a810fc007305989e23c00c061830001b0, 0x802b2a810f800f305999e23c00c061830001a0, 0x1986019e0f30cf05f800630c00e070000f7800, 0x34072a070f0c0cf0660f82f0030180000f7800, 0x66728670ccc30f1861f83c0000001e3cc6000, 0x666061e3c303f07e0019c33800001e3cc6000, 0x798019862f0c03318180630c0c26160c0c61b0, 0x1e0729873c0c30f18606600c3018060c0f7800, 0x4c612a613f001c31618198030301860c0c61b0, 0x6606061e3c300cc606061cc3b018060c0f7800, 0x380729873c0c30f18606600c3018060c0f7800, 0xe023e01919805c0780023807260700e6073180, 0x839e03919805c0780029803230582631301b0, 0x1e6000066300c0cc6060784f0bc1e0060cc61b0, 0x7e0129e1fc0003300186600c3c1e0060cc61b0, 0x2067186730cccf066018030003c1e1e3cc6000, 0x2a8107e10fc00f305999e23c00c061830001b0, 0x2a0707870f0c0cf0661f82f0030180000f7800, 0x2a611f813f003c31618198030301860c0c61b0, 0x61e6066b0cc0cc666180700bc1e0060cc6000, 0x56012e010c3c4334198660cc3c1e0060cc6000, 0xaa012e01083cc334198660cc3c1e0060cc6000, 0xd2012e01083c4334198660cc3c1e0060cc6000, 0x60666067c0cef0078000780f3c1e01e3cc6000, 0x2e01061f0c3cc334198660cc3c1e0060cc6000, 0x1866019ec30cc0ce065e03c003c1e60c0c6000, 0x3819186730cc0cf0619e03c003c1e60c0c6000, 0x61996067c0ccf0078000780f3c1e0060cc6000, 0x6e013e010c3c8330198660cc3c1e0060cc6000, 0xa819381920cc0cf0619e03c003c1e60c0c6000, 0xaa01601f803c0f0078199a3333198060cc6000, 0xa819606780cc3c01e00678c303c1e60c0c6000, 0x60666199c332f0078000780f3c1e0060cc6000, 0xae01061f003cc334198660cc3c1e0060cc6000, 0xb819186700cc0cf0619e03c003c1e60c0c6000, 0x1061e01e00fc0c335998663cc00201060cc6000, 0xb401aa01803c0f0078099a3333198060cc6000, 0xfc0c43037811e060390c01801c0f0f1c73b80, 0x1186607803f000cf66180640c83c1e60c0c6000, 0x6066019ec30cc0ce065e03c003c1e60c0c6000, 0x181e6066b0cc0cc666180700bc1e0060cc6000, 0xd601ae01003c4334198660cc3c1e0060cc6000, 0x15500ab64319030782182cc4cd800208440a0, 0x35100ab64319030782182cc4cc800608441a0, 0x134100ab64319030782082cc4cc800608c41a0, 0x114302a964319030782082cc4cd00040cc41b0, 0x485100ab64319030782182c44cd800608441a0, 0x485102a964319030782182c44cd00060c441b0, 0x1180e67803ce0c38e1c4600c001c0e70e073b80, 0xd190a9913310cc78001e03010d0660c0319b0, 0x1b810b991c3130c66001e0303c060060c319b0, 0x5e010a9913310cc78001e03030d0660c0319b0, 0x59810b991c3130c66001e0303c060060c319b0, 0x38189818c30033c19807833030381060c319b0, 0x840b48a164c190306626022c708186080319a0, 0x38069806c300b3019800630c303811e3cf7800, 0x59811b811c3130c66001e0303c060060c319b0, 0x59811b811c0d303660118030030181e3cf7800, 0x20669866cc00cf066018070083c1e1e3cc6000, 0x895088b15410c36061e02800cc466080c60a0, 0x2067de01433103378000780f3c1e0060cc6000, 0x6199de01433003378000780f3c1e0060cc6000, 0xe198e0663c00f00f8040780f3c1e0060cc6000, 0x987088f0550c0c2618198300fc5678a000000, 0x4187088f0550c0c2618198300fc5678a000000, 0xaa060604c0c0c30660798a33f1580000001f8, 0x418709870550c0c2618198300fc5678a000000, 0x890741870550c0c2618198300fc5678a000000, 0x319e10115403300078798a330c060030c6000, 0x2ae019e000fc1f3141981a030f018183008400, 0x86601e183030f30f98401803301801e3cf7800, 0x2a6119e170c00f3061981a03331980000c61b0, 0x29871f8173003cc18600780c00c0660c0f7800, 0x26611e614cc0f0c606001803301801e3cf7800, 0x8b8101f940f03f01e0199a3303018060c001b0, 0x8e6107994330fc078001e00c00c0660c0319b0, 0x86601e18f030330998401803301801e3cf7800, 0x83300f0e801c6603c3fc3c18060c0c01c73b80, 0x1815500b24c078068612006004c06d84c360a0, 0x1815180b24c078068612006004c06d84c360a0, 0x5015500b24c078068612006004c06d84c360a0, 0x8815500b24c078068612006004c06d84c360a0, 0x18231819268078068c12006001c0eb01c73180, 0x50231819268078068c12006001c0eb01c73180, 0xc0231819268078068c12006001c0eb01c73180, 0x2a183860b0c11031600818c34cd801932c61b0, 0x50235019268078068c12006001c0eb01c73180, 0x88235019268078068c12006001c0eb01c73180, 0x4309005717806605b020381826030061c43a00, 0x51210247163070c58620186038080064d061b0, 0x57420f17806605b0203818260300e1c43a00, 0x79422717806605b020980c23018264c301b0, 0x58210b818c3106064198620c20c06603cf7800, 0x52214381163060c58623000320c06603cf7800, 0x133c0800ef80018700c40c5e078030301c73b80, 0xa81826608cc1403460219ac000d861932c61b0, 0x2f811f813f017c040381c0380e00e0e1c73b80, 0x91e189e1cc004f0478281a0c30c781830319b0, 0x88998619e0001cc0f83019b03c006060cc61b0, 0x180066618f030003801d98330301801e3cf7800, 0x4a0707878c0c0cc6079e02c00301860c0f7800, 0x5807066780cc30c607998330301801e3cc6000, 0x100666618303c033819d98330301801e3cc6000, 0x4a0746078c0c0cc6079e02c00301860c0f7800, 0x5807406780cc30c607998330301801e3cc6000, 0x4067181f80cc30c607998330301801e3cc6000, 0x8619406780cc30c607998330301801e3cc6000, 0x118060798c03ccc05e000630c00e0760c0f7800, 0x54074a078c0c0cc6078e02c00301860c0f7800, 0x58074a078c0c0cc6079e02c00301860c0f7800, 0x100666618303cc03e01d98330301801e3cc6000, 0x865012b0bc09b03d830604100c860430c41a0, 0x2119082b0bc09b039830604200c860630c41a0, 0x118908270b0c9833c1b040600c0e06020c61b0, 0x210708390b3098c3863018600c0e0600c319b0, 0x218908270b0c983381b060600c0e06020c61b0, 0x118909270b0c9833c1b040600c0e04020c61b0, 0x212909270b0c983381b060600c0e04030c41b0, 0x55902b91c308cc1e61818c3040402080319b0, 0x16184c1878318b00818019030cd601efc08400, 0x480b11a10b309883c631004200c860680f7800, 0x314121a10b3098c38630804300c860680f7800, 0x80f31a10b0c983381b10048030981880f7800, 0x216131a10b3098c38631004300c860680f7800, 0x16184c1870f18b00818019030cd601efc08400, 0xab140718f18cc0998981c3700186080001a0, 0x2a9140718f18cc0998981c3700106080001b0, 0x82b15811e31e3002780784200ce66600c4000, 0x67819e0c33033099858630c30180060c319b0, 0x386126610cf0cf006618630c30180060c319b0, 0x67819e003f0333999d8630c30180060c001b0, 0x186706670cf0cf007e18630c30180060c001b0, 0x1f81007f071c1c70e381f83f0fc7070e000000, 0xb801f00100f04331e01818cc0f07866cc001b0, 0x30f030ce7e01e070004004781e0cece0003b80, 0x162115811e0d98c301a0180c030c0603cf7800, 0x2a2115811e0d98c101a0180c030c0603cf7800, 0x402b15811e319a03062060300c08606f0311a0, 0x40a915811e319a03062060300c08606a0319b0, 0x3078879810cc3332619e1b0c0020160c0001b0, 0x1866181e3c30cf07e00004008cc661e3cc6000, 0x2cf08f30019c6670c3bc3800802c0c00003b80, 0x1681d60113310f00878079330cd00060cc6000, 0x2678879810cc3332619e1b0c0020160c0001b0, 0xdc01d60100f10cc0998199c330c1860c0001b0, 0x33c0bcc0061d98700c40c59866000001c73b80, 0x50b02e16300fc038000982c048065030361a0, 0xd601fc0100f00cc0998199c330c1860c0001b0, 0xccc0f0c00662198b0c30c1806000e0e1c73b80, 0x1e000181e3c30cf07e00004008cc661e3cc6000, 0xf800286600cc00f1860783c00ce671e3cc6000, 0x78018067f00000f1860783c00cc661e3cc6000, 0x1f800001e0c300f01e0019c338cc661e3cc6000, 0x3e010a677c0053301980780c3c1801e3cc6000, 0xff00ff01fc07f1f81f83f003c1e1e0000000, 0x381f00ff01fc07f1f81f83f003c1e1e0000000, 0xf80028660ccc30f1861f83c0002011e3cc6000, 0x80673e017c0053301980780c3c1801e3cc6000, 0x1f800018e0ce003f81fc1f83f31d8e70e000000, 0xa066061e0c303f01e0199f33800001e3cc6000, 0x2867066750cc30f1861f83c0000001e3cc6000, 0x57002f070c7031a7a5984c2c06018c044000, 0xa066061e3c303f07e0019c33800001e3cc6000, 0x57022f070c7031a7a5984c2c04018c044000, 0x1229022f070c7031a7a5184c2c04018c0c4000, 0xe01305a722508704e03000d34b026503034130, 0x30070a91255098c0a63000076c0068680f5800, 0x1047240f255098c4a430004f6c0068680c5800, 0x4c0304d1215494c4a1b0007261060e600441a0, 0x412510d1215494c4a1b0007363060c200441a0, 0x4c0310d1215494c4a1b0007263060e600441a0, 0x106302a9460d4434181a133023010e020c41b0, 0x1065042b460d4434181a0b3022018e030c41a0, 0x2449102746c14704019b0303220188630861b0, 0x409304c925408b043630007362046860006130, 0x4095408b25408b0436300073630468600060a0, 0x4491408b25408b0436300073610468600061a0, 0x8055408b25408b0436300073630468600060a0, 0x8451408b25408b0436300073610468600061a0, 0x7019868fe0602600e0380047260700e6073980, 0x8047022b60718230e03800532b05026b1001a0, 0x8047422960718230e03800532b05026b1001b0, 0xb08343f102b180710c2c00787800e061833980, 0x9818a418810ca0c4218982434c09e7ec008400, 0x97104f4d814e04039602070610e304183a00, 0x519104f4d814e04039602070410e206183980, 0x2059104f4d814e04019602070610e306103980, 0x2099104f4d814e04019602070610e304183980, 0x418338091541c020781842083c1401830319b0, 0x2a61c60750c10f01018798c3331980000c61b0, 0x2987c01f53013c00061e630c00c0660c0f7800, 0xa7809780003cccc606001b030321960c0f7800, 0xb9809f80003c3cc186007c0f80c0660c0f7800, 0xc219c01f53012c00079e630c00c0660c0f7800, 0xa86081e02c0c0f31e18663cc0c2610000c61b0, 0xc4072a6154c10f01018798c3331980000c61b0, 0x1e1906674cc1f00007819833301801e3cc6000, 0x68703875701cc0007981a032301860c0f7800, 0xe660fe00003c00f807c19833301801e3cc6000, 0xae00e600003cc034019660cc0c1e0070ef7800, 0xa980e180003cc0340198630c30f8760c0f7800, 0x100668780003c0cf1e1999f338301860c0c6000, 0x667a78180cd3c0007867bc30301860c0c6000, 0x118668780303c0cf1e19e07c08301860c0c6000, 0x286907e10298055181a982c003018122895000, 0x7011060705a0055181a982c0030081e0875000, 0xa1706a305a0055181a982c0030081e0875000, 0x460506a305a0055181a982c0030081e0875000, 0x464506a305a0055181a982c0030081e0855000, 0x4a1506a305a0055181a982c0030081e0875000, 0x4a5106a305a0055181a982c0030081e0875000, 0x501506a305a0055181a982c0030081e0875000, 0x685106a305a0055181a982c0030081e0875000, 0x701106a305a0055181a982c0030081e0875000, 0x15810a610298055181a982c003018122895000, 0x47050a1705a0055181a982c0030081a0875000, 0x94070a1705a0055181a982c0030081e0875000, 0xd4050a1705a0055181a982c0030081e0875000, 0xd5010a1705a0055181a982c0030081e0875000, 0x474521e90298055181a982c003018122895000, 0x4a4521e90298055181a982c003018122895000, 0x158128690298055181a982c003018122895000, 0x4a4528690298055181a982c003018122895000, 0xd4054a1505a0055181a982c0030081e0875000, 0xd5014a1505a0055181a982c0030081e0875000, 0xd5014a5105a0055181a982c0030081e0875000, 0xf1014a5105a0055181a982c0030081e0875000, 0x6a34a5505a0055181a982c0030081e0855000, 0x94074a5505a0055181a982c0030081e0855000, 0x607685105a0055181a982c0030081e0875000, 0xd4054a5505a0055181a982c0030081e0855000, 0xf101685105a0055181a982c0030081e0875000, 0xc41920b915414c058001e02c0cc46668c001b0, 0xa119423915414c058001e02c0cc46668c001b0, 0xa19943e114c140c4181e02c00f018060c319b0, 0xa58143e114c140c4181e02c00f018060c319b0, 0x28232819e1004a01c030c1401800eb01c73180, 0x44232819e1004a01c030c1401800eb01c73180, 0x28238c19e1004a01c030c1401800eb01c73180, 0x3061007f0a6025418630183c080664eac00000, 0x8c238c19e1004a01c030c1401800eb01c73180, 0xe047007f0a6025418630183c080664eac00000, 0xe807007f0a6025418630183c080664eac00000, 0xf041007f0a6025418630183c080664eac00000, 0x3061043f0a6025418630183c080664eac00000, 0x3061047f0a6025418630183c000664eac00000, 0xe807043f0a6025418630183c080664eac00000, 0xf041043f0a6025418630183c080664eac00000, 0x181e1e180f303cc9e64600c000c0660c0f7800, 0xe047047f0a6025418630183c000664eac00000, 0xe807047f0a6025418630183c000664eac00000, 0xf041047f0a6025418630183c000664eac00000, 0x181f0799303cf0c1e60600c000c0660c0f7800, 0x1e190799303cf0c1e60600c000c0660c0f7800, 0x30610c070a6025418630183c080664eac00000, 0xc4710790a6025418630181c000664eac00000, 0x181e1e180f30f0cf864600c000c0660c0f7800, 0xf04110790a6025418630183c080664eac00000, 0xe0320670a6025418630183c080644eac00000, 0x421320670a6025418630183c080644eac00000, 0x505120670a6025418630183c080664eac00000, 0x2381061f01980553018e190c3c060182095000, 0x3079061f01980553018e190c3c060182011000, 0x4885042b08a82151e032188c0001e60c055000, 0x5111042b08a82151e032188c0001e60c055000, 0x115010a83c0190c11800183c30d8628a0319b3, 0xe301061f01980553018e190c3c060182095000, 0x2807059f08a82151e032188c0001e60c055000, 0x3019059f08a82151e032188c0001e60c055000, 0x11190c8708a82151e032188c0001e60c055000, 0x15190c8708a82151e022188c0001e60c055000, 0x30190c8708a82151e032188c0001e60c055000, 0x1c81228901980553018c190c2c060182095000, 0x4c05228901980553018e190c3c060182095000, 0x1c81238101980553018c190c2c060182095000, 0x4c05238101980553018e190c3c060182095000, 0x781201f08a82151e032188c0001e60c055000, 0x2807111908a82151e032188c0001e60c055000, 0x4885280708a82151e032188c0001e60c055000, 0x5111280708a82151e032188c0001e60c055000, 0x181e19e03cc0c0fe07c0000030d861830f7800, 0x1987181f303ccf079800000030d861830f7800, 0x2289e30101980553018e190c3c060182095000, 0x2381e30101980553018e190c3c060182095000, 0x181e19e03cc0cc3e61c0000030d861830f7800, 0x1e191987303ccf079800000030d861830f7800, 0xc10322291541830260181a0c3c140040cc41b0, 0x419807980c3c3301f8187f0f80000060cf7800, 0x1199061f23303cc1879983f000000060cf7800, 0x3b8079802c3030c00781823000c061f3ef7800, 0x8607061f23303cc1879983f000000060cf7800, 0x82e101e7203c03f07999833c30d06183000000, 0x8387019f20f00fc0679e03f003c18000031800, 0x419807980c3cf301f80664cc80000060cf7800, 0x8607119923303cc1879983f000000060cf7800, 0x41fc01f2940f0010780783320198668cc6000, 0xb500ab014ce0311e01e130301986680000a0, 0xc1500ab014ce0311e01e130301986680000a0, 0x599807980c3c3301f8181f0380000060cf7800, 0x82e181e1203c03f07999833c30d06183000000, 0x467801f8033ccc0678007b0c30f87000031800, 0x419e007e0cccc3061e181ac30319861c200000, 0x856182e1203c03f07999833c10d06183000000, 0x1a1858182cc03307818600f033180070e319b0, 0x181980866900d0f02078678c03cfe70000c6000, 0x15600a198840c4f009987990f33d800102c6000, 0x15302a98f0103c0e1b661330cc10208000130, 0x15500ab8f0103c0e1b661330cc182080000a0, 0x65100ab8f0103c0e1b6613304c086080001a0, 0x811302a98d0103c0e1b661330cc10608000130, 0xab0c0788f01c367818790c30060182031000, 0x2a90c0788f01c367818790c30040182031800, 0x42b0b818e3007379806780f108066000c4000, 0x14290b818ec0c4c78185003012018060c319b0, 0x202b0b818e30c4379004600c10c0660c0f5000, 0x20a90b818e30c4379004600c10c066080f5800, 0x1107809868fc0c0f1879e033000201183031800, 0x4c188c18840d03008781f9030cc607ffe00000, 0x2f8057c0500c31818a7ab31316018c044000, 0xc0e300e299d5871302c0060600c0b00183fc0, 0xaf005f061c60714fab389858030c02100000, 0x180b80606300c5335618982c00c1803880c01f8, 0x14f0c0f29e1598133ac3860600c0800003b80, 0x1590c0f2e615e010fa338181800e066100000, 0x5330a3c0207d06730c33000781e0e0e6180000, 0xc00f0c0f2e615e010fa338181800e0e6180000, 0x82b0781390d68c0b98de1200c0000630001a0, 0x781c261390d68c0b98de1300c0000630001b0, 0x7c0ebc70071c1f80e04e05c070000000073b80, 0x55902a7e02840521826030014d5826b0360a0, 0x55902a7302980521806030014d5826b0360a0, 0x145902a7e02840521826030014d5826b0360a0, 0x95902a7302980521806030014d5826b0360a0, 0x145908a7302980521806030014d5826b0360a0, 0x251908a7302980521806030014d5826b0360a0, 0xa50908a7302980521806030014d5826b0360a0, 0x14591227e02840521826030014d5826b0360a0, 0x25191227e02840521826030014d5826b0360a0, 0xa5091827302980521806030014d5826b0360a0, 0x65111227e02840521826030014d5826b0360a0, 0x54513207e02840521826030014d5826b0360a0, 0x1c050202e430d3036000a62b01316018c074183, 0x76017015e02840521826030014d5826b0360a0, 0x74117205e02840521826030014d5826b0360a0, 0x923084b610423121624c3001210ec01823180, 0x8521084b610423121624c3001210ec01823180, 0x84bc90d610423121624c3001210ec01823180, 0x84bc91d610423121624c3001210ec01823080, 0x6015600bb8001507800198cc3c140060cc60a0, 0x8215600bb8001507800198cc3c140060cc60a0, 0xa015600bb8001507800198cc3c140060cc60a0, 0xa015a00bb8001507800198cc3c140060cc60a0, 0x186601186833003307999e0fc30f870000001b0, 0x91998587c0c02c34660198f30f1f80000001b0, 0x95818587c0c02c34660198f30f1f80000001b0, 0x186601186833033307999e0fc303810000001b0, 0x194800b60c2c0303606099a030f0181efc08400, 0x801f6521ca40160610061b0c10d061830f7800, 0x6521601fca40160610061b0c10d061830f7800, 0x4075406b8a40d40618041a0c08c6658f0000a0, 0xae1007f15c00f319e01f80f30d06183000000, 0x6015406b8a40d40618041a0c08c6658f0000a0, 0xd61007f15c00f319e01f80f10d06183000000, 0xa00b406b8a40d40618041a0c08c6658f0001a0, 0xa015406b8a40d40618041a0c08c6658f0000a0, 0x6015600b8a40d40618041a0c08c6658f0000a0, 0x804b600b8a40d40618041a0c08c6658f0001a0, 0x8055600b8a40d40618041a0c08c6658f0000a0, 0xa015600b8a40d40618041a0c08c6658f0000a0, 0x2a60066630f003f067981ac30319861c200000, 0xd610ae115c00f319e01f80f10d06183000000, 0xa015a00b8a40d40618041a0c08c6658f0000a0, 0x2a60066630f003f0678e1a033301861c200000, 0x11460801ec0c0303606081a33030787ffe00000, 0x14600a6000fc33361e081a03030187ffe00000, 0x7fc01f0ac017001f879b3c10d06183000000, 0x40a9005f015c02b0c3b0389858030c02100000, 0x15e00be000fc33361e081a03030181f3e00000, 0x28e014e181d8071302cc06066040806183fc0, 0xacf053f015c02f0c3b0389858030c02100000, 0x4c210683128414522a2079000b10438a021800, 0x801d0683128414522a207b000f10438a021800, 0x22530987128414522a207b000f10438a021800, 0x141902e149044150ca0b83c0048065030341a0, 0x381102e149044150ca0b83c0048065030341a0, 0x51610987128414522a207b000f10418a021800, 0x92a10987128414522a207b000f10438a021800, 0x141903a149044150ca0b83c0048065030341a0, 0x286103a149044150c20b83c0048065030341a0, 0x381103a149044150ca0b83c0048065030341a0, 0xe5065949044150ca0b83c0048065030141a0, 0x8e1070949044150ca0b8380048065030341a0, 0x1419070949044150ca0b83c0048065030341a0, 0x2861070949044150c20b83c0048065030341a0, 0x150b065949044150ca0b83c0048065030341a0, 0xc301070949044150ca0b83c0048065030341a0, 0xd011070949044150ca0b83c0048065030341a0, 0x60c5065949044150ca0b83c0048065030141a0, 0x6832253128414522a207b000f10438a021800, 0x26032253128414522a207b000f10438a021800, 0xc045065949044150ca0b83c0048065030141a0, 0xc301065949044150ca0b83c0048065030341a0, 0x48712253128414522a207b000f10438a021800, 0x49612253128414522a207b000f10418a021800, 0xd105065949044150ca0b83c0048065030341a0, 0x51612253128414522a207b000f10418a021800, 0x71412253128414522a207b000f10438a021800, 0x801d2253128414522a207b000f10438a021800, 0x808d2253128414522a207b000f10438a021800, 0x2e1150b49044150ca0b83c0048065030341a0, 0xe0152253128414522a207b000f10438a021800, 0x8e1150b49044150ca0b8380048065030341a0, 0x4c212603128414522a2079000b10438a021800, 0x801d2603128414522a207b000f10438a021800, 0x4651150b49044150ca0b83c0048065030341a0, 0x46c1150b49044150ca0b83c0048065030341a0, 0x64c1150b49044150ca0b83c0048065030341a0, 0x6834871128414522a207b000f10438a021800, 0xc301150b49044150ca0b83c0048065030341a0, 0x26034871128414522a207b000f10438a021800, 0xd105150b49044150ca0b83c0048065030341a0, 0x9875961128414522a007b000f10418a021800, 0x3a128e149044150c20b8380048065030341a0, 0x3a1465149044150ca0b83c0048065030341a0, 0x46c128e149044150c20b8380048065030341a0, 0x8259465149044150ca0b83c0048065030341a0, 0x8269465149044150ca0b83c0048065030341a0, 0x8e146c149044150ca0b8380048065030341a0, 0x8869465149044150ca0b83c0048065030341a0, 0x141946c149044150ca0b83c0048065030341a0, 0x286146c149044150c20b83c0048065030341a0, 0x381146c149044150ca0b83c0048065030341a0, 0x826946c149044150ca0b83c0048065030341a0, 0x885946c149044150ca0b83c0048065030341a0, 0x886946c149044150ca0b83c0048065030341a0, 0x3a146d149044150ca0b83c0048065010341a0, 0x70946d149044150ca0b83c0048065010341a0, 0x141946d149044150ca0b83c0048065010341a0, 0x3a164c149044150ca0b83c0048065030341a0, 0x70964c149044150ca0b83c0048065030341a0, 0x286146d149044150c20b83c0048065010341a0, 0x381146d149044150ca0b83c0048065010341a0, 0x825946d149044150ca0b83c0048065010341a0, 0x826946d149044150ca0b83c0048065010341a0, 0x885946d149044150ca0b83c0048065010341a0, 0x8a5946d149044150ca0b82c0048065010341a0, 0x8a6946d149044150ca0b82c0048065010341a0, 0x886964c149044150ca0b83c0048065030341a0, 0x3a164d149044150ca0b83c0048065010341a0, 0x70964d149044150ca0b83c0048065010341a0, 0x141964d149044150ca0b83c0048065010341a0, 0x3a166d1490441504a0b83c0048065010341a0, 0x286164d149044150c20b83c0048065010341a0, 0x381164d149044150ca0b83c0048065010341a0, 0x70966d1490441504a0b83c0048065010341a0, 0x825964d149044150ca0b83c0048065010341a0, 0x826964d149044150ca0b83c0048065010341a0, 0x885964d149044150ca0b83c0048065010341a0, 0x8a6964d149044150ca0b82c0048065010341a0, 0x825966d1490441504a0b83c0048065010341a0, 0x826966d1490441504a0b83c0048065010341a0, 0x15900a750c12050853051054c18026b0360a0, 0x25900a750c12050853051054c18026b0360a0, 0xd1100a750c12050853051054c18026b0360a0, 0x318100a750c12050853051054c18026b0360a0, 0x514100a750c12050853051054c18026b0360a0, 0x3181022750c12050853051054c18026b0360a0, 0xd1104a750c12050853051054818026b0360a0, 0x126304a750c12050853051054818026b0260a0, 0xd110ca750c12050853051044818026b0360a0, 0x294104a750c12050853051054818026b0360a0, 0x25090ca750c12050853051044818026b0360a0, 0x25190ca750c12050813051044818026b0360a0, 0x300b04a750c12050853051054818026b0360a0, 0x304b04a750c12050853051054818026b0260a0, 0x306104a750c12050853051054818026b0360a0, 0x306304a750c12050853051054818026b0260a0, 0x2ca30ca750c12050853051044818026b0360a0, 0x318104a750c12050853051054818026b0360a0, 0x2d110ca750c12050813051044818026b0360a0, 0x320b04a750c12050053051054818026b0360a0, 0x31810ca750c12050853051044818026b0360a0, 0x50a104a750c12050853051054818026b0360a0, 0x42250ca750c12050853051044818026b0360a0, 0x42650ca750c12050853051044818026b0160a0, 0x526104a750c12050853051054818026b0360a0, 0x48610ca750c12050853051044818026b0360a0, 0x48650ca750c12050853051044818026b0160a0, 0x49810ca750c12050853051044818026b0360a0, 0x851904a750c12050853051054818026b0360a0, 0x858104a750c12050853051054818026b0360a0, 0xc0850ca750c12050853051044818026b0360a0, 0xd1810ca750c12050853051044818026b0360a0, 0xd18104a750c12050853051054818026b0360a0, 0x2272d8150c12050853051054c18026b0360a0, 0xd112ca750c12050843051044818026b0360a0, 0x12232d8150c12050853051054c18026b0360a0, 0xa1809028108d828209a41b001316618cc441b3, 0x31812ca750c12050843051044818026b0360a0, 0xd1812ca750c12050843051044818026b0360a0, 0x2215318150c12050003051054c18026b0360a0, 0x50a12d8150c12050853051054c18026b0360a0, 0x52612d8150c12050853051054c18026b0360a0, 0xc085318150c12050853051054c18026b0360a0, 0xa7d18150c12050853051054c18026b0360a0, 0x227d18150c12050853051054c18026b0360a0, 0xd1812d8150c12050853051054c18026b0360a0, 0xd2012d8150c12050853051054c18026b0360a0, 0x3181d18150c12050853051054c18026b0360a0, 0xa186902e10a182b20a26030013d6618c044003]

set_option maxRecDepth 9999 in
private def d16_0 : Ds := [
(0x3fc0ff07f87f8ff3fdfe000000000,0x41ee6b16a4a0e6290620800320fe0183d8b5250731483105cd000600fc0f07b58b5250731483105c000b81f80e0f72d4941cc520c416b0001601f03c1cd62d4941cc520c4178002a03e0383dcd4a0e6290620b16a0005003c1f06b16a4a0e6290620bdc000980781e0e6b16a4a0e6290620bc001200f01c128399ee694831058b50002000e0f829283b58b31483105ee0003c01c0f05a9287358731483105e000680380e0a4a0e67b8a41882d62c000a00307c16a4a0ef718a41882d600010006078358b5250f71cc520c410001c005ff062d4941dee698a4188200030009fe06290620bdcd62d4941c00050011fc0c520c417b9ac5a9283800060021f818a41882f5a9283b9ac000080041f07b9ac5a928398a4188200000007fde900f4a10087e0c0e80d80c80b80a809807806805804803802801800dac52c62785c901061120ea32405131302),
(0xc00003f7e001f83f0fc7e7efc00000,0x107b5c6290620b16a4a0e0002027e060f6b96520c4152507330000e047c1c1ed72d4941cc520c416000180878383dae5a928398a41882c0002c1070707b9a8398ac590620a92000882061e0f6b9283996a290620b00009040c1c1ee6a9283998b2906208001c080bf83dcd290620b16a4a0e6000301013f07b9a520c4162d4941cc000582023e0f734a41882c4a0e65a8000904043c1ee6b16a4a0e6290620800080807f83dae314831058b52507000040bf0307b9ac5a928398a4188200008081fda11c70cd00640c7e0de11ae00f5e718f00780880980a80b805804803802801800c620bda6414e0225077b9825840a0d1602),
(0xe0007c001f81f83f0fc7e7efc00000,0x83dcd62d4941cc520c41000bc11f0307b96a6a5073148310580017021e0e0f7316a4a0e6290620b4002b041c1c1ee6b0e62ad44188294000540818783dcc5a0e6524a41882d000a41030707b96a4a0e66b0a4188200140202fe0f73168398ad5248310400270404fc1ee62c83105aa4a0e628004c0808f83dcc5a0e62b48310549000941010f07b9ac5a928398a4188200120201fe0f7358a4a0e65948310400230281fc1ee6b0a41882b525073000440501f83dcd614831056a4a0e6000840a01f07b9ac290620a50732d4001001401e0f7358b5250731483104001f0203fc1ee6b16a4a0e62906208003c03f8183dcd62d28398a41882a0007402f0707b9ac52507314831056000e004e0e0f7358839949290620ac001b008c1c1ee6b107315641882a4800340108769c03570403953033801902df8378403d73079c5bc02a02602201e03201601200e00a00600341c0f6ac4a0b12208c0629dcc790620bdc6414e02250702d42685ec141904),
(0xf0003c001f81f83f0fc7e7efc00000,0x20f7358b52507314831040057043c0c1ee5250d398a41882c5800ac0838783dcb525a8398a41882c001541070707b8e62b58b510620a50002a02061e0f720e662d49290620b40053040c1c1ee5a928399ac290620800a4080bf83dca4a0e62b58b20c41001441013f07b98b52507698a41882002802023e0f72928398ad20c4162c004f04043c1ee6b16a4a0e62906208009c0807f83dcd62d4941cc520c41001340f00307b9ac5a0e6290620a92002481601e0f7356a4a0e6290620b0004602c01c1ee5a9a941ccc290620800880483f83dcc5b5073154920c410010c0903f07b98b690620a928398a002101203e0f7316d41cc520c41524004002403c1ee6b16a4a0e62906208007c0407f83dcd62d4941cc520c41000f407f0307b9aa4b107314831056001d006e0e0f7356a4a0e6290620b0003800cc1c1ee6ad47315841882940006e0188783dcd52507330a41882b000d40310707b9496b107314831056001a002e0e0f72d4d4a0e6290620b0002d004c1c1ee5a9a731584188294000580088769c52c03570401902903933803d784f8372c79c53c01e02202602e03201601200e00a00600310460314ee5bc883816a489a17b0620b9e66156020c417b8c829c041a1904),
(0xf00001f00f9f03e007c3e3e7df0000,0x41ec5b9a520c415250730008e087c183d4962da418828398ae0012c1078707ad4d6250731483105c002502070e0f7358b3148a48c4141c004c04063c1eb535873152820c41700090080c383d8b52507315cd20c410012c100bf07b58b510620b928398a002502013e0f6b16a20c4171cc54a0004804023c1ee6b16a4a0e62906208008e0803f83dcd62d4941cc520c41001140f00307ad4e6b128398a41882002081af060f62dcd5250731483104003f034e0c1ec5b9a83994929062080078068c183d6a735283998520c41000ec0d08307b16e694831054941cc001b019f060f7356a290620b128398004101c0fc1ee6b16520c415250730007e0380f83dcd62ca41882839949000f00700f07b9ab51483105283998001d80e00e0f7358b41cc5510620a4003901421c1ee6a92b20c4141cc5600064023c383dcd5a928398a41882c000c40438707b9ab51cc54a0831058001800830e0f7356a20c4161cc54a0003301023c1ee6b16a4a0e62906208006c0183f83d6a734e62a5041882c000cc0118707a92e6a0e62b1641882001900217e0f5a9cd20c4162507314003100427c1eb539a41882c398a9400060008472ac71853401502960403103903d2bcf8378479872c63402e02602201e01a03601200e00a0060031040f614e432c67301ee509216a04102ca4331af1a0e673c0b534291882c781a559887301aa485cb7a0c041d491342f70c4101487619eb1d1a08),
(0xf8001e00f000f81f07c3e3e7df0000,0x41ee6b16a4a0e6290620800e0083c183dac4a0ee314831056a001bc1038f07b16a4a1c731483105a003702070e0f7358b5250731483104006d03e00c1ec5b94941cc520c416800d806c0383d8b525c8398ad20c41001ac0c83f07b58b5388310528398a003501903e0f6b16a7106209cc54a0006903203c1ec5a92e41cc520c416800d00640383dcd62d4941cc520c410019c0c07f07b9ab52588398a41882003300f7060f735073316a49483104006501e60c1ee6ad4941ccc290620800c803c4183dcd62507315641882a001880588707b9a9430e62ac831054003080910e0f7358b5250731483104005f00fe0c1eb53928398ad20c416000b800c4383d6a4a1cd398a41882c0016c00b8707b16a4b90731483105a002c80130e0f62d49718a468c4141c005800223a5415a01e80a812b8201895e01cfc1bc23cc39431a01501701100f00d01b009007005003001882069486729e33980a4a04c0bd6b501873392d0a1073018b0a9ed48c4173c0a2b4c43980a4a02c6bd620b80522dea68d8b5012871db030041190a7699ee141909),
(0xc780e0070000f81f07c3e3e7df0000,0x107b9ac5a928398a41882003c8270060f7358b52507314831040078031e0c1ec5a92871cc520c416800ee061c383dac398ab525041882e001d80c18707b9ac5a928398a41882003a80bf060f7356a62507314831040063013e0c1ee6b16a4a0e6290620800c001fc183d8b72926291a310507001780188f07ad4e4a0e62b4831058002e80310e0f62d49720e6290620b4005a0026195a018bc215e01281cb827c1bd438c01501725a01100f00d01b0090070050030019cc04ad4e634283992a735815a00941ccc5b94d8010732540731a15980d5250162dc741cc9531b0701621840e6a88f314c940187729b05882e01487799a30a1609),
(0xc07cc006001f03e007c3e3e7df0000,0x41ed62d441882e398a94000e80604783dcd62d4941cc520c41001cc0c07f07b9ac5a928398a41882003900a0fe0f7358b5250731483104007100c1fa9a018a9e01c80ab843d600d00f01101301715a01b00900700500300180221b5cb2b0c410c850056e831a0184442b58672c43290017320d59c0e32921789a8041305),
(0xfc0000f0078078f03c1e01e3cf7800,0x107b16a4a0ee3148d188200408203be0f7358b5250731483104008003f00c1ea4a1cc59cc5690620800fe0762183d494316e398ad20c41001f80e44307ad497358418828398a003d01c7860f7316a4a083104e62b4007f01f01c1ec5b9494106209cc56800fc01e0383d49720ed3148c1882b001ec0244707b9ac5a928398a41882003d00387d631c700440850f1e11e500f40e5c900b56c00980a80c80d807806805803802801800d807156a384cd4b58070527598aa635c041d664c0aa5a4032384c8040a4ac4168dcc2018d718ab42927091706),
(0xe03c7003803800f03c1e01e3cf7800,0x20f7358b5250731483104007d0380fc1ee6b16a4a0e6290620800f800e1f5bc02d70803901101601a01e02602a23003203600e00a00600320c225a9b0601221848d62a09038831052072dac5018e6882821ca3021104),
(0x60fdfc000000003f0fc7e7efc00000,0x83dcd62d4941cc520c4100210080ff07b9ac5a928398a41882004180c1fdcf1ee0065a81a100d56c3e0c0780880980a8cc00c805804803802801800cc51b9822060d0082d0106c71cc5021402),
(0x980180010faf001f7803e3e7df0000,0x41ee6b16a4a0e62906208010e0c03f839eb5358941cc520c41002141207f07b9ac5a928398a4188200428110fe0f7358b5250731483104008200a1f814818b5600afc1b8c31a38225c3cc2d43c215e00d00f01100900700500300194801046c829ee20caa1018183dc3111ee0b0c550083508012be0e6180773502485eb041505),
(0x9c01800187a7800f3c1e01e3cf7800,0x20f7358b5250731483104008a0600fc1ee6b16a4a0e6290620801120901f83dcd62d4941cc520c410022008c3f07b9ac5a928398a41882004300587c0c40a54c1e51ab0047e0c0e5c118d1c510e1691e108f005806807809803802801800c20139842a92f1906a608297c1c01888e785454b0021b141011d07a423209407a60c7082073085519e3041706),
(0x91c18001f8207b8003c1e1e3cf7800,0x20f7358b5250731483104009106380c1ee6b16a4a0e62906208011e047e183dcd62d4941cc520c4100230031c307b9ac5a928398a418820045805f840a48f0074ec00e5c818d3e0dc108e1651e80eb005806808809803802801800d4961900838ef2a500638af3a82631407425ae5b145338e952d900210a49c0c815cf3040273488595e34a1403982c7b8aa4b1063bdd0014c72a80e8218b498a07314b484e804150a),
(0x903d800187a783003c1e01e3cf7800,0x83dcd62d4941cc520c41002480903f07b9ac5a928398a41882004801187e0f7358b5250731483104008e00c0fc1ee6b16a4a0e62906208011a0161f71402943c0396340117244385847a422c01601a01e02600e00a0060031888c7060952c01025c41a965608834b80152e0c10c4462c2a6a5c07002910caa32c821a8800a570638430912a5b20e0040e1292b61483041308),
(0x9c0180020f9f00e007c3e3e7df0000,0x83dcd62d4941cc520c410025c1807f07b9ac5a928398a41882004b0240fe0f7358b525073148310400940241fc1ee6b16a4a0e6290620801260183f72402d0315340152bc79852cf837046b07182b801a01e02601200e00a0060031888f580ac83823111ee0b0c5580832ac406060f7002b1148e7a46c041504),
(0x9e018000c7b3800f03ce0e03cf7800,0x83dcd62d4941cc520c41002641803f07b9ac5a928398a41882004c010c7e0f7358b525073148310400950098fb94012808ada3ca11e01cb827c1b5838a11c00b00d2d0011015007005003001b9004882b228a35a9d031d0d480a31118e43d3008062239e14950c01068608297c1c009043481ee83102081e92198570c6120049621f07212e00c8a62c22031509),
(0x938180020f9f030007c3e3e7df0000,0x41ee6b16a4a0e62906208013a0c03f83dcd62d4941cc520c41002701207f07b9ac5a928398a41882004d8120fe0f7358b5250731483104009a00c1f816b9201881ea1a35e00abd221638435815c00d00f0130090070050030018c85638305bc401888f705892ac0419562030307b862239812ae0f000415bc8e2986c041405),
(0x87c18000c7b3818f63c00003cf7800,0x1ea00456f00e4ed1251881c13e0dac1ca08e0e800580680880a803802801800ce60154b4412e68868600897c1c11002e20d495bd07315cd5a54880083089207a20c7012e4088561823001506),
(0x8f8180010faf021f0003e3e7df0000,0x41ee6b16a4a0e6290620801420c03f83dcd62d4941cc520c41002801207f07b9ac5a928398a41882004f8110fe0f7358b5250731483104009e00a1f814818ade25a39631400ab8435815c00d00f01100900700500300194436394f040241888f7058b2a803215811281073c62239812aa0f0044053cae2186c041205),
(0xe00003f3e03e003f0fc7e7efc00000,0x83dcd62d4941cc520c410028c100ff07b9ac5a928398a41882005100c1ffe0dae00d5cc0cf1e10065e716f00780880980a80c805804803802801800ca3218406be0c08c220198f69c85021402),
(0x1c01c000879780f003de01e3cf7800,0x41ee6b16a4a0e6290620801500c01f839ea4adac41cc520c41002941203f07b9ac5a928398a41882005281087e0f7358b525073148310400a400d0fbdc016818a14012b8a31a35429c292008b822963c211c11e00b00d00f0070050030018c447a4100b96c1898f4848e82c0220d2f02dd060464089207b20e5882072d2f21583041705),
(0xa6016000f833800f03c1e1e3cf7800,0x83dcd62d4941cc520c41002e8181c3073d8d4a16a398a4188200580233860e7b1a73250b290620a800aa04031c1ee6b16a4a0e629062080160043e183dcd6250732ca41882a002a8080c7073d8d4a16a398a41882005480bc060f7358b525073148310400a900f80c1ee6b16a4a0e62906208014e00fe183dcd62d4941487188260029800a4605a04a03a072950d60471f06e08d50b68e28f08c40f2877803402c04405401c01400c00662810a5852e79c09520e6639ab298ea480ab741e83140e525e80ace6281494056f71ce64956073e0850022734851a1ec398ab701e95050732165025f07282013d832b4ce21ccb2a50f7414009180b),
(0xa1c16000f83c000f03c1e1e3cf7800,0x41ee6b16a4a0e62906208016c08f0183dcd62d4941cc520c41002d40a1c307b9ac4a0e6594831054005a01418e0f7358b525073148310400b3021f0c1ee6b0e65a92520c414001640416383dcd61ccb5148918828002c40824707b9ac52507315641882005780b0860f7358b525073148310400ae00e70c1ee6b16a4a0e62906208015a014e183dcd62d4941cc520c41002b001fc307b9ac5a928290e3104c005580148c0b40c4095e100740e48f18d3e0dc11c81aa12e1e81850ec00680580880a803802801800cc538109629d059cc872ca9641403140e5a428628e94016e2bcea09801139a440caf618053ad4c439a9394cb7020953107315ca4c10c58128580e67b9502840c10c85799cd0b180a)]

set_option maxRecDepth 9999 in
private def d16_1 : Ds := [
(0xa03d300207b800f03c1e01e3cf7800,0x41ee6b16940c4151cc520017c0502783dcd62d4941cc520c41002f00a03f07b9ac5a928398a41882005d81207e0f7358b525073148310400b900b0fc1ee6b16a4a0e6290620801700121f83dcd62d4941cc520c41002dc01c3e05206205a072022878e29f06b70d48c68f58c0846002c03403c04c01c01400c006410dc95c02c5000222d8e4954308c44538305a5801040e52ca462463209600b9506242072c432a4cc20c4102c8c515c920c2258189839410094e2356960c4458c01532097040e10c855198b06160b),
(0xa6016004078381f07c01e1e3cf7800,0x83dcd62d4941cc520c41003041803f07b9ac5a928398a41882006002307e0f7358b525073148310400bf0280fc1ee6b16a4a0e62906208017a01c1f03102d0114b4f8303d23c7944b07046a823801601a02202a00e00a0060030814c20d6e43c440886a039f062c2013d842ad4e18c4b2058f741401888f70565530041ad81029d0788441b1e172e005004c0916e7a06a041408),
(0x8f01c0006399c33801c0e70e073b80,0x41ee6b16a4a0e6290620801940c00f83dcd4a18b398620948a003240870707b9ac5a928398a41882006301063e0f7354941cc520d8b10400c40200bc1ee6b16a4a0e6290620801840198f0317846a400d42c0211bc338710f836ac42403979070463451c01e02602e01601200a0060030148e6982a3bd2a481c431e08694620b1c07a1643882072d0f391830890060dcf49d620818e3bd0b20d07700624b1500846c120ef74160525c03150d3c085201cd309217a862620015ba0f39c08730291296305190c),
(0xa1c16004078c01f07c01e1e3cf7800,0x83dcd62d4941cc520c41003201803f07b9ac5a928398a41882006382307e0f7358b525073148310400c50280fc1ee6b16a4a0e62906208018601c1f03102d23c03d3b47200117a03b07046a823801601a02202a00e00a0060030804f6110b5386322d82029d078420530835b8af10c8b1302f741401888f705685300410d600b15073c620914073e0c5844c02c8e7946a041408),
(0x83e1c0006399c33831d8e000073b80,0x107b9aa4a0e62906c1056006581064c0c54f00340654e18700850b3e0de91ab10400e5c118d0c700780980b805804802801800c86039493c10d2948032547821cd089633a1ee8300008c483ac8f638c570144434f04882072c6a425e7189880056e83ce8384031158472ca6239aa424f0020e0730641196101180a),
(0xf00001f1f01f03e007c3e3e7df0000,0x20f7358b525073148310400cd0401fc1ee6b16a4a0e6290620801980383f03553801578472c2bc01a01e02202602e03201200e00a0060031040b290cd63c632b4800b1f058844195817ae0068061134af6188b021104),
(0x380198023800780f7c01e1e3cf7800,0x41ee6b16a4a0e6290620801ac0c0e183dcd62d4941cc520c4100350107c307b9ac5a928398a4188200690123860f7358b525073148310400d000df0c1ee6b16a4a0a438c4130019e0112383dcd62d4941487188260033801246f08f70062f30468b7004a05a03a968d50a59f06d40e28a60f4077077802c03404401c01400c00672acc8041ee6240943d6669c2c29cc95bcac74100281ee4982b120e7315ec4b910580e643d654ba0c018a07b12e38568061a07),
(0x3301b0021c00380731d8e70e073b80,0x107b9ac5a928398a4188200708301c60f7358b525073148310400de04338c1ee6b16a4a0e6290620801b20487183dcd62d4941cc520c410035403ce307b9ac5a92629068104e006980484e0f7358b524c520d0209c00d100509bc201881480c816a1a7c1a163c835830e39e38835219c00f01300b009005003001948663c0b4c1ca011ee5182b124a502c8a49dee618c552de463a090012a7acad2058620169298ef639462a5eb229d0600c523d8a7260b000a47b14e48566061609),
(0x30c1b00078007bc003c1e1e3cf7800,0x20f7358b4a0e6290620a800f6060c1c1ee6b16a4a0e6290620801ea0c18183dcd62ce6524a440c41003d01811f07b9ac5a0ea498a41882007983021e0f7358b39949290620a000f206041c1cf5b1a521cc940c415001da0a603839eb634c541d4920c41003b014c03073d6c698a83a92418820075021e060e7ad8d29149398620a000e904341c1cf5b1a83a92520c413001ce0828383dcd62d28398a41882a003b4090c707b9ac5a928398a4188200760121860f7358b525073148310400ea020f0c1ee6b1673292520c414001d2040e383dcd62ca452507188260039c08147073d6c698a83a9241882007200d8060e7ad8d524a4398620a000e301901c1ee6b16a4a0e6290620801c80186183dcd62ce629149188280038c0304707b9ac5a928398a418820071005f860f7358b525073146209000e000951c1cf5b1a83a92520c413001b80128383dcd62d4929107188260037c0244707b9ac5a507314831054006e80460e0f7358b2914941c6209800dc00851c1cf5b1a5220ea48c413001b4006a383dcd62d28398a41882a0036c00cc7073d6c69487329231050006b80188e0f7358b525072906209800da00171c1ee6b16a4a0e628c412001b0002a383dcd62d49398a4188280035c004c6062032c3886047805206af08042e28e0805a07207ad60c59f06f38e78f68d48e38670b28f48a7802c03c04c01c01400c006a480283b4cf614020b9a428ceb780417ac6921dae1002b78ca4639a1101ae1a56c791070152a7302f320ea800c973d853a006525d02bd82081cd198855bc2013d6448d4d708207356723d8341c093142a7b9883814533e097300113d633910e688206b96923ca31f210f),
(0x1e0198023810780f1c01e1e3cf7800,0x20f7358b520e6290620a4010006071c1ee6b16a4a0e6290620801fe0c0e183dcd62d47324a418828003f8180c707b9ac5a8e6291281882007e8300be0f7358b520e62a48310400fc06013c1ee6b16a398a448c414001f40c023839ea5b1a941cc520c41003e0121c3073d4b634e6291231050007b82408e0f7358b525073148310400f802470c1ee6b16a398a448c414001ee0482383dcd62d4941cc520c41003c4037c307b9ac5a928290e3104c007800648e0f7358b525062906209c00ef00c81c1ee6b16a398a448c414001dc01823839ea5b1a94148718826003ac0224707b9ac5a928290e3104c007580248e0f7358b51cc5224620a000e800191c1ee6b16a4a0c520c413801cc001e383dcd62d4941ca41882600394002c6e0805a02206292846804a07a03ab50072f08e58f60d79f06d40c68e28a70a40f2877802c03404401c01400c0067314105bd2e620c501d287b1c1584027a8856b1c30044e690aa5bc662816c3b9217a041035ca611eb180a661d6f485c81040e6a8a47a06531d8b03d30720e532d807260f400227a866695c4131e0b),
(0xb8011c041c0039f87e00e0e1c73b80,0x41ee6b16a4a0e6290620802080c07183dcd62d4941cc520c4100408107e307b9ac5a928398a41882007d80ce060f7358b525073148310400f9009f880c81e8128dc2583c87c1bc23140de34e38825a00f01101500b009005003001a50f29c10619a4381e8291ac484c8381ec234c9514a66010973c903a0e9018ad629e479c044a0460b4a6291ec0410971ca43012873c2c3a0e9030cd2be042158049dcf519053118f4393001d277a0856b20031d007b0cd2852404150d),
(0x8f010387800638c701c0e70e073b80,0x41ee6a928398ac20d620802240a03783dcd62d4941cc520c41004380bc0307b9ac5a0ea498a418820086813a060f7358b5250731483104010700f38c1ee6b167329252206208020c00e9183dcd62cc552483408270040c0112707b9a941ccc5948a18820080801a440d40e40a40c5c20065eb00f46e18f1441a73e0dcb1a40cd1e114710900780980b805804802801800d490118b418ee2ad2023147305c541c0e189504b426291e96416d500a663d405b609210a07a9613352c290c062de96c14403d66289416b086281496adf0608207346c42de762d40299cf4c0883b803129a9804a62014c7a5b0580853292d5bcec071b0e),
(0x91c1380438207b8003c1e1e3cf7800,0x20e7ad8d398aa4a083104010f05380c1cf5b1a7315494106208022209701839eb63548398a418829004401260707b9ac5a928398a4188200888143860f7358b3148a41c620a4011002831c1ee6b16a4a0e62906208021e048e183dcd62d07518a920c410043005243073d6c69cc54a14418820084809c860e7ad8d29127328620a0010801091c1ee6b16a4a0e629062080216017e183dcd62ce65148918828004280224707b9ac5a50a398a4188200848027860f7358b39945224620a0010800491c1cf5b1a9290e650c4140020a0032383dcd62ce6524a41882800414002c607a06207203a052e08c78471f06d58f08b28758e60d40a6802c03404404c01c01400c0069401462bd8d09cc5021875a82e498a03b10e52c294a005629a70bcc1035641a1c578909500e66b1f02a500530af3b4261040e68d842bd65300e952d8e6a0e62818a721704a408514ed33d6c1040d72d04794673140a4ad8e8212a40187799b02802d11068725eb0f180f),
(0x1c01c0017008f81f07dc03e7df0000,0x107b9ac5a928398a41882008a8300fe0e7a54b635073148310401140501fc1ee6b16a4a0e6290620802280423f83dcd62d4941cc520c410044c0447ee7804a02ad58548c7806af30870f6087803403c02401c01400c006220ca0734307a462025c16916f294837b44e0c120089a02a5ee61062081c32a48a6bc43290014ba0d78402724af219a3041207),
(0xcf00c0060001f83f0fc7e7efc00000,0x20f7358b525073148310401170403fc1ee6b16a4a0e62906208022c0607f03933c02e0197ac03d7b053402602201e03601601200e00a00600329843705ed800820806d23dcb314c570c0123e0d1082e0106d79ca6021204),
(0xa1816000f03c001f07c3e3e7df0000,0x20f7358b5250731483104011b0601fc1cf634e64a16a290620802320a03f83dcd62d4941cc520c41004640a07f07b9ac5a928398a41882008c00c0fdc800c40d4af00540f58d1aa12e1e80ec00880680a804803802801800ca3230406860f70c447b82d4158021462005ac83dc20b40c1bdca21462239a12b20f0082063cae1988d041306),
(0x83c1c001e001f83f0fc7e1e3c00000,0x41ee6b16a4a0e6290620802440c01f83dcd62d4941cc520c41004841403f07b9ac5a928398a41882008e0101fe0f7358b5250731483104011a0103fb4a01a80c81c80891e38219a3d27c1b9235629c20a00b00f01301700700500300188833040d2c1ee3a00e624d02ad4e280c20a08748c623100d73e0508c4473c26495a0190cd100af83820105ae33cab19022190a67820d71406734471a024041609),
(0x938130047020fb0007c3e3e7df0000,0x20f7358b525073148310401200601fc1ee6b16a4a0e62906208023e0a03f83dcd62d4941cc520c41004780907f07b9ac5a928398a41882008e80a0fc0d52d00b56d0054af1ec10b007806809804803802801800c851ac2068a0f70c447b82d6156028c82081eb835c2005ae2bd6919044594011be0e680225bc6e69885041006),
(0xf0003c01e001f83f0fc7e7efc00000,0x20f7358b525073148310401240403fc1ee6b16a4a0e6290620802460607f03933c01979c63402e02602201e03601601200e00a00600319045699e0805c01844573cc7234c51904073e0d084406bc6e22cc5021004),
(0x380198023803800f7c01e1e3cf7800,0x41ee6b16a4a0e6290620802540c01f83dcd62d4941cc520c41004a41403f07b9ac5a928398a41882009301107e0f7358b5250731483104012501a0f81881481aa563ca008a5a2d43dc7c1b103c22d83d011e00b00d01100700500300190437314f0c1a01888c705aa83c0208dec6b90450043239a15020c788207314f215a3041605),
(0x30c1b000780603c003c1e1e3cf7800,0x20f7358b5250731483104012b0600fc1cf5b1a62a0ea490620802500a01f83dcd62d4941cc520c41004a00903f07b9ac5a928398a41882009380e07c0b5cb1e71cf00c5ed00448f00d54c08c1e11c13e0dc51a90ce1651e914f005807809803802801800c4323d807060b680416b88c1a56f1046e62de5234031118e0b570780821ada17020f608207316f21da3041b06),
(0x380198010780798f1c0e0e03cf7800,0x83dcd62d4941cc520c41004c41803f07b9ac5a928398a418820098020c7e0f7358b5250731483104012f0220fc1ee6b16a4a0e6290620802580071f7b423c0110295a80257b87144bc6205307a03bc01601a02200e00a00600320dee4002a824400a92e1a1ec208432392153e080002a1212e7ac641904a78520821c00bd2e1a14d11062225417a20e000227910e49543041408),
(0x3301b00063803b070e07070e073b80,0x107b9ac5a928398a41882009a03003e0e7ad8d41d4931483104013204307c1ee6b16a4a0e6290620802640418f83dcd62d4941cc520c41004b800f1f07b9ac5a92839066104a0096800a4c6f0035cb1890085ee00a54f10c3e0dc71c41a91e410e167007809805804802801800c6113ce072a0848c497a00a740e108c474a9c883c01024683a9cf6080173d032a4871240a43c2c19da20886a41de9838031290f09dd04800113d037288748028728677ad2205170a),
(0x30c1b002078078c03c1e01e3cf7800,0x82dcc6bd493150720c41004d41803f05b98d7a9262a0e41882009982187e0f7358b525073148310401350240fc1ee6b16a4a0e62906208026600e1f02922c5a401143802d534f8359479c6bc6a401601e02600e00a00600311163481cf8054410dc95bc105042202c8970caf508834b80a0c1eb009e1525cb3906118889039707a8205a9c34bd822040f538895b462041308)]

set_option maxRecDepth 9999 in
private def d16_2 : Ds := [
(0x2e01e000478079701c01ee03cf7800,0x83dcd62d4941cc520c41004fc1803f073d2c429ab398a41882009e82207e0f7358b5250731483104013d0208fc1ee6b16a4a0e62906208026e00d1f02d0116a84380294a002123c7b44a842462062c01601a00e00a00600310c8b7054f8200208dca43d24580020ac687a9ae20c827280f0c168188887854e82c011106803d5072c0142dc353d84108207290f21563041308),
(0x7801e0000f80f9e07803e3e7df0000,0x41cd62d493148f188283802760c04783dcd62d4941cc520c41004e81807f07b96a6b128398a41882009c8110fe0d63dcb5106209cc54a0013800e03c1ee6b16a4a0e62906208026c00c3f4b803d02d7840157986a82b802a03202201e01a03a01200e00a00600320ca05a9c27c022081eb2986e51023100855bd8a710411bcab8280e105c0290cb3bc601046a5b88f61462290205be0a70c450bdcb32880051308),
(0x81e1e0000f80f9e07803e3e1c70000,0x107b9ac5a928398a4188200a203003e0e79cc52250d62d43104014004607c1cf314836b14941d620802820810783dca4a0ed618a41ac41005040820f07b9ac5a928398a4188200a00100fe0f7358b5250731483104013e0061fc1ee315ac5a8834a0413802780051302d0157a000d3b04bc1b803903d704590f835b03907207842986a801a02202a03201200a006003088045a90373ca2081ca2bc8858c01508657b98b2148e00c4651e01501eb105a4620620900b539e628d6a78062615b008c415b80f2a9041040e50d2543c8219561011f0728a40396130cea1016a7944c0b483071a0c),
(0xa1c07804c7b0000f03ce0e03cf7800,0x107b9ac5a928398a4188200a303007e0f7358b525073148310401450418fc1ee6b16a4a0e6290620802860501f83dcd62d4941cc520c41005080263e04a062470022478c41f06f68c2876002c034b4004405401c01400c0069401ec0a86b288644b04143a0f00c447b8296a18020c22021c9831e3224400bdd0430406050473ca34a0097b06a22c22041307),
(0xf80001f00f8f01e07803e3e7df0000,0x107b9ac5a928398a4188200a40200fe0f7358b5250731483104014700e1f81895e00a80d00f01139401501701b009007005003001ad406082d238c328d841056f828011880b23d862a8a32098a786005ad805106d2b822020f05),
(0x601d3c001c26033801c0e70e073b80,0x41ee6b16a49cc3104a44002980320383dcd62d4941cc520c410052c0531f07b9ac5a92730c41291000a5008e0e0f7358b5250720cc209401490014981081699c01aa0229a2dc00681c818bd63827c1b023123583ce39e28e21200f01300b00900500300190a063cc2485ca69d001894b4c024029ec321c7494221ada071e0c4292f018a861e0441c091b5e252c2110dab030f07212051cc56bd0c2240a7b087321a5041b09),
(0x266178003c33000701cc0c01c73b80,0x6f0035c418e00d5241c116d00940f56f00b5681ea12a0068a800880a804802801800c231300d7220f4a964040e97a0a64a00c684a32284a580a941a0769023135807a20e484620250e6be0c4a00c591b01a8a9401a55b2032296a020e66952f225006b02b1a88200170a),
(0x2f01cc0083803a3801c7070e073b80,0x41ee6b16a49cc3104a44002b201b8383dcd62d4941cc520c41005600370307b9ac5a92629068104e00a980464e0f7358b5250720cc2094015200849c1ee6b16a4a0e6290620802a200b8f83dcd62d493148340827005400142707b9ac5a92629068104e00a780064e0f7358b5250731062094014e00059c1ee6b16a4a0e4198a208029a000974b002500d02d33c0216104b840469c7acf8319c5244285b07b453851c01e01601200a0060031040758ca923d07021620b52c20ce0605682888d480234bc4821d6e4a0e36020b12821188083b92f82d61024622218f3a0e05a9828052d1046b025e8838e83802b49464608075a5ac0a864420e04b5828056a3ad0010da16412d031662a1e7511075a5ac1a830020e060c2a1352b6014d49ccb291021852b038f07a1070256160d4d120e05a42d1b142091914),
(0x3e0178043800780f03ce0e03cf7800,0x20f7358b5250731483104015b0600fc1ee6b16a4a0e6290620802b40a01f83dcd62d4941cc520c410055c0863f07b9ac4a16a398a4188200ab01047e0f7358b520e6290620a4015501381c1ee6b16a4a0e6290620802a80231f03503903d7040250114842386bc7307946204b05b401601a02202a00e00a0060030880d20ca87b92d424032282b808821bd0d805c90104343c106a5c11040f4b4a4720600bda419905708441b4017a20e4a5006882b2298308c44681c883d201904f0a0a96b883688014ba087882d00c897290f06160c),
(0x7c01f000078078f03c1e01e3cf7800,0x8358b525073148f70c41005a01805f07b9ac5a928398a4188200b383007e0f7316d525073148310401640230fc1ee62d496a0e6290620802c60421f83dcd62d4941cc520c410058807c03062dee5250418827315a00b080780e0a4bdcd41cc5230620ac016000b11c1ee6b16a4a0e6290620802be00e1f8358b53d28398a41882e0057800cc7062d497a0e6291c3105a00ae80188e0d62d4943c620b8e6290015c0011381aa1c016bc201e808b4a2c27c1bca11c35200b00d00f01301501901d007005003001a9205882d230a35240169d66130a20912f72caa18020538834bd8b104021b9ea2a486524016b06612ca31048903d6e2a94902dc160da51082049066595ca52560191a2640241880b0bd4e824831056a7a5d0004440254e63c6b0b170d),
(0xc01c7c04e031c00701c7070e073b80,0x107b9ac5a928398a4188200b8024e060f7358b5250731483104016d047c0c1ee6b16a39923104a44002d40248383dcd62d4941cc520c41005a40271f07b9ac5a8c520c4141d200b3001e0e0f7358b518a920d0209c01650024981881e81c812806a4231c38819e3c8016fc1b543d83420da2ce25400f01101500b009005003001a0e90ad4c209e0080ed60d4e220493a00313c2b83041031ae414e323c0b2250661547088604b1c76c10941c2c02c6a789070358358949084620250d63a075a9e03152d3c08849c0c1bc4b805283a8627856c0296f010a86a4e6061a0d),
(0x38014604c000f81f7803e3e7df0000,0x20f6b96c51cc941483104016c0601fc1ee6b16a4a0e6290620802d80a03f83dae5b1473250520c41005ac0887f07b9ac5a928398a4188200b58090fcaa0055a61cc00d5ab00a5ca12e1e80ef006808804803802801800c20128a36916f7146f10404541ae005ca7944d60c8203c242b9481b4a4508201be0e680227a86d218ae041206),
(0x29814604c000fa1f6003e3e7df0000,0x20d53d8b71cc941483104016e0601fc1cf52d8d4a0e6290620802de0a03f83dcd62d4941cc520c41005bc0887f07b9ac5a928398a4188200b70090fcaf00a40e40558a1cc1af0ed14612f006808804803802801800c400b9a3515847948a104037c1cd0880f239a35a8a1009a41a8a673c622900a7860e688207148f1a1aa041106),
(0xf8001c00e001f83f0fc7e7efc00000,0x20f7358b525073148310401720403fc1ee6b16a4a0e6290620802e20607f03933c01979c63402a02e02201e03601601200e00a00600310ca6711e1801a3081ee208c7694c51904073e0d084406bc6e32885021004),
(0x7000b301878078f0301801e3cf7800,0x71c22c43c01102d6b802951403d73c530f837a45b479c33c32401601e02600e00a00600319049585e083946281883a60a7b4415814373da44a5407ac261158410d640814f825c013c2a4b96720c640892072e0f501497ac8519822001808),
(0x6060e603038039806003e3e7df0000,0x5907a00157342b800d2b00397207a86905bc3a801a02202a01200a006003399895020f6ad03105cb2bc905016a2806263c900802572c647b5423980c4257053da1115cb011f050d6a03ca3308e4090ab00c4c72a011040f2adc3411400894520d8f72c6112c057920e5040b7906a718a200140c),
(0x50c0b30187a078c0301801e3cf7800,0x107b9ac5a928398a4188200bb03007e0f7358b525073148310401750430fc1ee6b16a4a0e6290620802e80481f83dcd62d4941cc520c41005cc01c3e052022072c4847007af48b68f3865864802c03c04c01c01400c006418960538307a44102de4725a3508017288f59d234a80b784c22b08310489039505bc434900153a0f5a40a5bc6511824041207),
(0x38018702c00c000f7c01e1e3cf7800,0x1e80eb0045851ee00f56a3e0de516c1e10ed08f005806808803802801800cc5382096ad8f410221814f641cd394cb7818883521009ec1b88853462239a05060c788237b1ae29140001406),
(0x330183838018000731d8e70e073b80,0x392010ad80d80069960dc01abdc39e7c1b483c22ce0de19a00f01300b00900500300194803292d831eb0804d1a1ec238e6291eb03530628203b5c363c8810c47734287c180218ab7818983542081cc43ce968c231398879e0d0002d79c6571182001709),
(0x3c01a3026006000f03de01e3cf7800,0xe40948e0044cc16e3e0d4916c1ed12b1e50cd0cf005807803802801800c400a5e36116d714c051d0d831eb1102c70c106bd231118e0b5307808313d817360900c440b40e4c1ec0880e611e93b46413461025d063c016a5e263944188237b1ae2912000140a),
(0x2e018702c020020f1c01e1e3cf7800,0x1ca0045aa1af08e0ef1e512c3e0d811a51c80ed18808c005806808803802801800cc7015286c1ec59cc562c0d4c1e81002c711ab53c63111cd0283063ca732d807a20d488237b1ae29140001606),
(0x78017800078f80701c01e1e3cf7800,0x20f7358b5250731483104017900e0f818ac21da31c00881cb8a3d03583c211e25400b00d011015007005003001a50069ccb829e5081cc208aa33c6103843219657b0432300172a0f5a50d01ccb7aa0510483601ea83962180246156f72843610205be0a704021ad4f63904011409),
(0x63818e038038001f07c3e3e7df0000,0x20c5b9aa4bcc520c4141c017806103c1ac7b90732d49290620802ee0c03f83dcd62d4941cc520c41005e80a07f07358b3148a4bc620a0e00bc00c11e0f7358b525073148310401770181fadc01ebd201ab4c00a95c21801301501900f00d01d00900700500300190a30358f13a01188a16b1e671002005cd2a48f60ca21902063a0d780221b58e23cc5009e120d2c538a11340521dc660ca3208017b60e60c4503dcc4b481051309),
(0xa6006707078381806001e1e3cf7800,0x20f7358b5250731483104017b0460f816b142ca00881891c3c239a7c1b5e3102d81d400b00d0110150070050030019cc5041ab4a9e8398b00356953d07281e932a0b434c72820f4ad0d50c8a6002b741e21888f7056d530020b00a239e81ac441854b73e0c02c0a7b06521c22011509),
(0xe38070038038001f07c3e3e7df0000,0x107b9ac5a928398a4188200c18200fe0f7358b525073148310401820381f81c95e3d200a810a1800d00f01301501901b009007005003001b5807082621d2319045681ee8058110c0e23da92b0a468c2073e0c101cc68c8612025021105),
(0xfc03f003f83f87f03c1e1e0000000,0x106b16a7a5073148e188200c383203e0f7358b525073148310401860600fc1ee52507315ac5906208030a0407f83dca4a0e62b16d20c41006100807f062d49798a4720e3105a00c080218e0d62d4f18829438e6290018000413c1ee6b16a4a0e6290620802fe007e18358941deb518a41882e005f8007c706b1283ad4f31483105c00be80078e0f7358b5250731483104017c0007fbc2014b5c00ea961d001e8089c211c3d628a00b00d01101301701901d00700500300198a038829221631040520d875b8c6280ee0a06958862081ee330a45840371ccf4088518824281e772cc8029673342c49441215ee3acc301ca6010680a602314076282912d04188070bcce81483104e6795d001cc50082a225030a170d)]

set_option maxRecDepth 9999 in
private def d16_3 : Ds := [
(0x66011f0007b3818f63c00003cf7800,0xb68c70908022e50f28d60f0847874002c03404405401c01400c006531daf029305a0e60154b4412d788646002e4c1e818881601e9839072b40b325e882843610204be08704024b885621e3001207),
(0x4f013380039e3bc70000070e073b80,0x41ee6a5073316a29062080314026b183dcd4a0e662ca450c410062404d2307b9ac598aa49068104e00c400224dc700840640358d10e1e43e0c0d40a5a71e106f1411cb1440c900780980b805804802801800cc50118b5412d78c4101d0f4ba0a011ab298ef4a985301ac5a60a7902300927741e850c41725103bd40188ee4850f82806291af62a0902c23101497a1d03a9200a0e5191a218440429e7741252340c329e982c43039470c1e94082053864425e703190e),
(0x4cc03f0660187b0f000001e3cf7800,0x41ee6a5073148c58c415003160262301102963873472c50451cf8378422479c69443c42401601e02602e00e00a00600303429189642b9453014c4260d59d070198b4c14f2a0e60418a7a4ab1040371130535e53014c3b6095a0a6402096356750c820254f0ba0d005a21912f2a9c11106e029696bc432342072a0f4a92068826214e301160c),
(0x27c11f0407b0018f63c00003cf7800,0x41ee6b16a4a0e62906208031c0831f83dcd625073148b1882a006340264707b9ac5a928398a4188200c6004c7c0c40740448f00956e1ca1213e0ded1851a812d0880ec00580680880a803802801800c08624c50b48a3a588008662160109062601e88392803125309a409d2803041310ad19cad0192b62a081904c005c883d232080943c2e830e62b5895a150025804082619ca403170a),
(0x38005f01c78c780f1c000003cf7800,0x35e11031c24a2983d02561de1d000b00d01100700500300198e55bd0c4b4100054970d0f5904531d6f031306a04408d007260a7a1207a88511c23001005),
(0x2c006f0387a07800001e01e3cf7800,0x5a47b8730724238021504594f837844b079422842c43c01601a01e00e00a0060030808f489a3729621852b038907a8c74356063e0a2ac0151066495e2001604),
(0xb0003f03879878f0000001e3cf7800,0x43073423801151478462c5a452cf8323c42401601a01e02600e00a0060034180569d3053d85380c95360c7a0232080972a0b7812f5088559823001404),
(0x3f80e1f70f8000000003e3e7df0000,0x20f7358b5250731483104018f00e1fbda15e01895600a812a5400d00f01101501701b00900700500300194821b16f540203250061dca6c1630044b53d8d290a35902263e0a0280c5904629c23011205),
(0xc00007f7c003f87f1fcfefe0000000,0x83dcd62d4941cc520c4100644101ff07b9ac5a928398a4188200c80083fdae00f58f0ef1e300740880980a80b806805804803802801800ca619c412020f68443010af6a0e6021102),
(0x8781e0000f80f81f07c3e3e7df0000,0x41ee6b16a4a0e62906208032a03fc10252b8035f837187a86bc01a01e02202a02e03201200e00a00600362da8502074bccb5018733d2d0a1274194d72e00620c70356e6052a3980a4244d0b98941da60416c7298d52cc879e004b16a0250f385a6011208),
(0xe00078003f83f87f1fcfefe0000000,0x41ee6b16a4a0e629062080326080ff83dcd62d4941cc520c4100648081feb7807a03a04404c05406403402c02401c01400c0062185cf280ec3106621c2028a0e78041195cf32087020e03),
(0x8e01c0003f83f87f1fcfefe0000000,0x41cf5250d62ce629062080328080ff83dcd62d4941cc520c4100650081fed7807a03a05c06404c04403402c02401c01400c00621840f238e8314e61944023a0f08820191cf3acc5020e03),
(0x7fc1ff0ff8ff9ff7fc00000000000,0x107b9ac5a928398a4188200cb000ffc0940e80d80c80b80a808807806805804803802801800c04088e61a5482a127280461c024010f02),
(0x3c0070f5f80078f0000001e3cf7800,0x6b87346ac0115047944245b0f8378443c51401601a01e22402600e00a00600331ca0621ca7c1272990063d507246412c206a60f50402534855a5e3001504),
(0x3e007f07078380000001e1e3cf7800,0x41ee6b1075a8c520c4148032e01d037847346b8011f8379423c5843a802d4b059401601a02222802a00e00a006003394c04a1eb6c1431102c03d70728e6435404be0b294e032d4d83d0931cab6820953d0b501820a48828c441b00172a0f5844c0106b7a14e011508),
(0x39c07f07078c00000001e1e3cf7800,0x83dcd625073148b1882a0066003846e68d70022e60063f06b40b0805ac2897895002c03404445005401c01400c0067329002adb0624831302072a0f5b00a090457196339526581ac8214113004195eb5382410c0c7aa0e5814b624c139105011507),
(0x707dfe000000000007c3e3e7df0000,0xf70e78d3802a053f0603403c04404cd50a58d0806a55805c06402401c01400c00674292c6bd703002428d6c73600135805a541394c8001603),
(0x43013006000a3ab811d700ee073b80,0x31c39e3dc0dc2d838e29e3d231600cb423883822547c1b480da01ebc21d03c819a19c19e00b00900500300198a45380d6410f1892b004ee835e1188ef035d04acc54300453e0d700a47a0c1539ac001d05),
(0xc2603006000bc2871e10ec01c73b80,0x39a29a20839635c01c80695231c38234c0de25a3427c1b9825438c0da3cc1500dc00d0090050030018c4a6342f7400839969711ed800a31218d029f00b8073392b095af21ccb010a96be0e0804d628c873c630894e43db0600430b9406220f6808e6acc8484a7001b09),
(0xc21c3006000a3ab811d7080e073b80,0x1a70ed1ae1cb18b0cf1c712d1a41013e0d2a1cc1e70cd0680ce005804802801800cc5620045360f7010d710c1609452900d618e873d46228a803dd0634623840d5a2097010e6b0c150885001606),
(0x2a013806000b820f1c01e1e3cf7800,0x1881eb1ed1a800454912a18b10d1a50ed1c51a11e93e0d0c1e10ee08d08f005806803802801800c82182017b14d71cc9580a8741af3992a595ae43c073156d4b8107a0821a9e16360e03c056ace1309c9001a06),
(0x32013806000b820f1c01e1e3cf7800,0x3163142d834e21a3dc38a7c1b1029201abca1dc3421de11a00b00d0070050030018483735ec14140298e87816d839231118f028306b8a63bd007360b48823735ec29140001605),
(0x38013806000f800f1c01e1e3cf7800,0x8d12b0ed1a508a00d56e1c112f3e0de11c51480ee1e808f005806808803802801800c61131a072a0f214e05bd0c4b9a6394cb6a5c083d05399207ad1073443231e053a0d0bc0569cc1409c9001706),
(0x46012606000bc2874600ef01c73b80,0x72000d4342bc7987a84246905b0f836847901b47043bc7105184b87841bc01a01200a0060032900b31dd07b52522d27301ae7c043031aa785c64086143d8d0414e214cf480ee83563129800a1d06bc2013948231ed1948b49c0e6c1e6001908),
(0x440d2c06000f820f4c0181e3cf7800,0x41ee6b16a49068398a20803380c029839ed5b12a20cc541c41006681015307b9ac5a9220a0e6290600cd0100ae0e7b56c4a88331507104019901054c1ee6b16a48828398a41803320202b79c73c70c5b02347a84b872453c794704f8351c33862c69433468c7147b848478c23c01600e01e006003181cd209ea2b02501d2f5b5c1418a63a5e043a0b690600a98e835e22990f480ee835632094e635f008060239422b1ed098a84bd6d740e020d8a081ed83843209ca005f06b0a65a4e07360f414067a5035b9a7051c0c),
(0x42612606000bc2874610ec01c73b80,0x20f7358b525073148310401a007007c1ee6b16a4a0e62906208033e0d00f839ed62d095148730c41006781281f07b9ac5a928398a4188200cf01443e0f7358b5250731483104019d01287c1ee6b16a4a0e6290620803360150f0294b80314b462c62002172400d4bc0397b873c7a46a4f837047847105182b87983bc4105b06841b401a01200a0060030058810dcd23d43105ca4418f68001628487b4ce18c4c538086c02f18988005cd83d431214e635f00042253d001ba0d608237350f231400804e5212c7b4621b14143db0700021bdaa619c80844343d8d0414e06200c),
(0x43813806000ec2271604e0e1d83b80,0x5bc00d1bc7183b842c2bc7a8710524f8368431c7904185b04286901b401200a00600310cca6060f6b80429d6d025f0438a4582087b5c93886179810639aa00946485871bda3089ca019906bc430a9c06be06610ab480ef6c1c80804e5188c7b4642ace04b9b07a0625300133a0d7802a33c6d7204c00170c),
(0x4b013806000dc2470e08e0ee073b80,0x1b45b87b85a04285304bc78471cf8369052462c6847101bc33433801601200a0060032192502dae821e4481e828562698433b02053e0d704671018d7c14e31165025cd83d062a564021d06bc2260ce07b60e510a07a0c14b9ab001708)]

set_option maxRecDepth 9999 in
private def d16_4 : Ds := [
(0xc40c2c06000f820f4c0181e3cf7800,0x107b9ac5a9241a0e6288200d08180a5211aa00e44c1ae1a516e1c510d0cf00d58b1a31cd3e0da70cd1cb1e30491470ce005803807801800c64600227b55070c0e6904f51581105c46820a6246901dab305ca414a63a5e043a0b690600a98e835e22980d5a06973ce5301af3ba095a0830358a289cf0844e6b089540033150b681ee81d241a98d13dd0004c54ac0773e0d4002d7288961443011b0e),
(0xc2602606000bc2874610ec01c73b80,0x107b9ac5a928398a4188200d003803e0f7358b525073148310401a203087a5c0108de006bd239635c01aa9a35238231c3427c1b9228c1d42d834c1500da00d009005003001948d040ce5a1271054c6a1ee80068035c119185508435200163a0f6880172869435ec1844d6014883dc5201c74b60832c61139406220f6a00e6b06451422021a09),
(0x2c0133060007820f3001e1e3cf7800,0xf58c58d48968d38022f68650849f06e38a2806ad0807a870f28960f0846847802c03c01c01400c006208d8f029d0690e8580a6735f0498a77a9ab03928299a97a14b800e0105ae1a88563c62231a072a0f084026b08f51dc3001b07),
(0x340133060007820f3001e1e3cf7800,0x1ea1e700458a16c00f4cb12d1ee1a700a5c700d5a11453e0d8910e1e508d10f005807803802801800cc53a5ed5aa08018ad49c0a5c1e80094f611ae28c2629de9041485b443239a163e0a001af520a148ce6001b06),
(0x43012386000dc2476008e0ee073b80,0xa68e58f5001a370e78d08e48a21f06d48b6007af08740f2036865067802c02401400c006309d4e135f0030854980d82968798a97b48b541001894c080ee835e2005ca1a58f69c411bdaa71187000a45b4cc4bd482992d7810a82c8113060539b079ca433d0952e0d000a47a12a305ab00180b),
(0x42612076000c3a78600f0c01c73b80,0x41ee6b16a4a0e620c412803480824383dcd62d4941cc4188250068c04486a68f50e58f08820570052d48b60379f06768540e48d30f30e78a0835003402401400c00663954e635f020061135695220f00c225b5f04a1400812d7890a22c621a5af02150584221b5e04192b50c497b42b541003014479dae28587315ca011f06b02313d0952e0d008206ad2a191e802180b),
(0x43812586000ec2276004e0e1d83b80,0x18614710e0034064af1e900a4eb12f1ea1a93e0da116c0c81e40e61c91440ea06d004802801800c62604067b60e5086c5040f6c1c610c2f3020c7354208dcd3310f50020628c37b48e1086a60026741af290075a5506bd03089e6029906b8854c00d5a9e838402728c963da310d86501cd83c2208ded5388c30022199e06b20a704065398d79c43001a0e),
(0x470123860007c307300700e1c73b80,0x35e100a5491c906e1441c73e0cca1e41270cf16c06d1a1007805804802801800ca6010e87c14b6802a60c4473da92180541d507b5631312a0b9b0780c5235605220f381417a465611a2080695b94c6bc42185ca025906bcc522da07a20a384027a46a611ae00160a),
(0x4e013186000bc2871800ef01c73b80,0x1a616910e3e0d4c18b1a10ed1441c60aa1e41281e106f006804802801800c23629e04360e114806ace14a9e63980f69170724a732c092b9af81043604087b60e508281b00d7c14e01ccf4902b734a5224075a9ed81841031aa7a1c41886c4040e6c1ea00140a),
(0x4c0d3306000f820f300181e3cf7800,0x20f7358b5248341c4131401a701311c1ee6b16a490683882628034a018230351387945a4704530328f8368c62c69c43451471c43848478c23c01600e01e0060032812753563418262a407429ed82ca04ad0753c2d320eb014cf6ba090814c20d2e2b4403a12f584ad7186460041735f0518a902d0a7b6072980d59c6853d22081ae22a0960c020b5843a92e194c06bd09829671808e508ec7b4241b00a13dae804e8580c9735f02882a0308973603021710),
(0x4a613186000bc2871810ec01c73b80,0x41ee6b16a4a0e620c4128034c0214300d7844100352ac6287a41bcf835247182a03b86985b06841b401a01200a00600310c287b9b05018d4014e09464308e64ada0838857900d4a147618a11844c6a9e874001021ac1994470885680e952d103040e43067519e20886e502087b5811a040635f0538e6581257b5d020c2c1010f6c1ca0804e520cc7b46732c042b9af824624302053e0d704480306d7914e011610),
(0x32012f06000b820f4001e1e3cf7800,0x1d621411c28a21a3423922907c19d411a1de00b00d0070050030019ccd4012a5c1e5035ea31c28224a629d2a6ac1043c2410d4073e0c6b40a7a0e1490a6001205),
(0x4a612786000bc2874010ec01c73b80,0x83dcd62d494106730825006a004a2601a04205206a558e40f09f06970a30d48c50f30778820b60d0836803402401400c00600a183129e46b90a680622b090084086b069511c2399202916a7c1a04354e1118508c063b5690914f29404524ec6a1662140d5a550418e73240d2bd4b8102218148791cc68c2c1200f6c1ca08d02031af829c73016a2260f694400a9c3321af60c4c4002e6c1ea01170f),
(0x4a1d2476000a3ab84017080e073b80,0x107b9ac5a92839066104a00d480944c0a40840d46b0cf14712e3e0d8a1a91e710116c1a40680cd005804802801800c206a44742c8a19008614ca785ae299882020d73d41035071b94448862385aa5a13000c226ad283aa00310ac6a9e874002184e852da9800c523948801ed6044d19c085c149221402984e0b5853308043db07282238c0d5a209514860290e0bd8d01150e),
(0x45c13c0600069b2c04c065830361b0,0x83dcd62d4941cc520c41006d40451707b9ab620ea494c2090600d900882e0f7358b525073148310401b201045c1ee6ad883a925308241803600201b83dcd62d4941cc520c41006c00401f07b9ac5a928398a4188200d6806a060f7356c41d492984120c01aa00990c1ee6b16a4a0e62906208035400cc159c78c13c13471842462c0353387a031c3ac2a44a053cf8362471451c42843c68c5b023468400e006003499a43820c195483b4020a969815203b1aa58ca83200b2882c6a5e75018620d6d3bd2901dac51488598410356821c6f2b4090a0e410d45325a020cec2c147280296ae023202012da77a1c3281a54192150867400ed5892f5142a4b403221878180558927734264280c4906869de629da0104cb4c10501dab125c64040d51907194814b4e041922804aa20d86029cd83d220ad0503db071ce06a0a14ad461240d3286761504081c18),
(0xf0000c719c1e03c001c0e70e073b80,0x20f7354941cc520d820ac01b104c09c1ee6b16a4a0e62906208035e0878183dcd3158b5248340827006b81052707b9ac5a928398a4188200d6019e060f6b98b41d491882629001ab023c0c1ee6b16a4a0e6290620803560278160401961051c02100d43403d42432cf837241ac7846b879033c01e02602e01601200a0060033140e525905bc83089af01d704302059da32212c104436bd0b0320703164189c1335e1031ed1150458c857014663d704a0ef8044a6a4034a9e0314ee440820b403431eb81cc5239ea62570014807b8c24856a315c45258f5c00100c483b12b6bc626850763d70014062254b3b1cf061910),
(0xf0000c719c183b073018070e073b80,0x83dcd525073148362c41006dc10c2f07b9ac5a928398a4188200db02183e0f7356a4a0e61882c29001b402303c1ee6b16a4a0e6290620803660260f7a402900d61061c03d1b4504f8342c7247906b879c33c01e02602e01601200a0060031882f681484b8e0525ee204a31186113da0828e8498a07292c82de42018f719093aca42b80a331eb8254903da128c8e13d2051c2619482525e03144e0c08110c074256a7b4a403dc6428eb4a0ed00c4c7ae013148e7a9895c0062b88a4b1eb800620bda851d30014062292c0adcf041710),
(0x9803807000ac0a701c4eb01d83b80,0x1b07a44bc5b06900396a00356b83347907b039803d43c7b4f8363871c6a43287ac2b42b82bc01200a00600310468731a683c042a5e702dd053420730437a16d304066a06e79d82215677814d825c21858d019d043c016206f3354e1002d7186f61102001d08),
(0x150038070009c08711c0e70e073b80,0x83dcd62d4941cc520c41006e01c01ef7033801aa78e2006203ad38868740072e68c78f20d49f06850e5866867067802c02401400c0065301c95be0d510c403d6a6c1c9298806a92e83d6531009715505bda00b4ef121891b82240de03ba0c6802f7304d39103011a07),
(0xc10c3807000b808f03c1ee030f7800,0x41ee6b16a4a0e6290620803780602983dae4254b61cc520c41006e80a10f07b9ac5a928398a4188200dd00861e0f7358b525073148310401b9008c381a81c808b140049c20982d834a2501d431c38a19e7c1a1a35221439619a3c608e19c00700b003001906c120106b9e140184385ed1a84531c10535ee4adc068c22330a7214c93bc0b7414d00d012312e6bc43039a413d0560464605e01360e40440721872354318088709217b58208dc8010f063401435843b922184027208b19d8d20d020320e6bc21101ac23a071a083431a27ba00090606b105139e1298e9581af83942081c8236071b0c53ad2073e0d5002e6b08741443041b15),
(0xc0e03807000ac0a709c4eb09c03b80,0x83dcd62d4941cc520c41006f41c01f07b9ac5a928398a4188200dd81813c064cc00340840c5c700f50a06f18a1283e0d8e1a916c1cb10d0ee1e70a6004802801800c204184c4b9af19480724e68354b699c008c882c045201aa4ba0659c62618014360f700ce688644158100588719ed50c44281ca3b6064ac620a1c67820c6882373d8d599001882e4018683da01050e6bccc38c43320016be0e600cd720646142202180e),
(0x5c14c058021601334d065830361b0,0x107b5cb620ea494c2090600df03002e0f7358b525073148310401be05005bd829e01ebd63da25818a1cc3dc7c1a4e34634a31438c1522d011a38215c0070030018c065b9477b524081ae395ec1a0441ad4603dd06a42243ca06ba076280e7986c58524400ec6852f59443219cb041e96a82043ca26b867608016b0af40dc708905780ee83580095ac119e7720835a5e033a0d5002f6b043291c81916f481ae81941130a8039b079c202b1a84bdc710c0672c857a5aa021711),
(0x15014c058021c00731d0e70e073b80,0x39e3d80da2583da2962d03147c1bd001eb8234819a1d20dc3c829e00b00900500300198a44bc105b9aa10d0c0bcee834040392650961794624040c6ba07798aa5bc096c1c42808e599e90b5462916e534107a423131a07220f3802f6344e3a868001709),
(0x17014c058021c00731c0e70e073b80,0x69c4ac4b8430790f8362449c6bc6286903341b870401e01601200a0060033154b7812d8388009d821a1e96b8430a1cc69e0f010a67a5cd02e0a189887860d3b803131e70c1ae400221b1a071e0f410c54bc0b541ae010ab729a93bcc21858d3be0e020c523d2a6ba0b0008f714c2485aa00140c),
(0x35014c058001c00731d0e70e073b80,0xd78e48d58c08c70360f40f50939f06878c50d20b40e0866837002c02401400c0064315cb03d306a82069d032b08f118a44bc105b9aa214064a9b07adc3121ec035d0384c553d6473609004087b06d710e21890c780ee834262916e534107a4620b1a871e0f0044079d0e6918300160b)]

set_option maxRecDepth 9999 in
private def d16_5 : Ds := [
(0x480d4304603061034c19866ccc61b0,0x41ee6b16a4a0e62906208038c0e01983dcd62d493148341c41007141841307b9ac5a928398a4188200e20306660e7b58a5a5071048331401c204cc0c1cf6b14b4a0e2090662803820899983dcd62d4941cc520c41007080ab0307b9ac5a928398a4188200e08116660f7358b525073148310401c000ec0c1ee6b16a4a0e62906208037e00d9902d0117a442802173c7b872403903d7ac61c70c33c78cf837045944b413868c4305047944bc01600e01e006003381e858d8a714841a8ed021f05b9206b8a27b06608c8053d0d3856e00c8b71da82a9e83bc807414b60d077100f82d4c19d0072c8c505e320c0f52d28734e03bd041b14572c645200b83dcd38c8b4281073da700d4b71daf20507439ea2317000c6452dc86be00380ee7a88c5a503091e10),
(0x44314304603061034cd8066ccc61b0,0x41ed72d89518a83882418038c0e00783dcd62d4941c83104c5007281a10707b9ac5a928398a4188200e483401e0f7358b5250720c4131401c806241c1ee6b16a498a41882838038e0c40383dcd62d4920c4141cc50070c0881601206207a278f28f70d08e18268072b28d50c38e48471f06f08f50918b78e0865886002c01c03c00c006e01d2f610434042013d25519cd620e07114c83d63104a9780ce831af0398d0a0a75090773c6a82d8401c0e791015b06a104c97b1ae814001302629dae7a50703c8a741835882c498ae6c1e000526709af28d82095e9019d06b107039647c18a1b00f718474a0a1061c0f),
(0x5c14135802160c034d065830361b0,0x6a960d18f58730b48670938f69f06d30d38c50e40548b28e7825846801c00c006052d23231c5798835a9a04ba067906a33c096c1cb10505780eb831a41a9e6039b04ac0d2ad0133c67100256344979d6800cce590ef4b544199cb041e96a8412b1a083ceb40c8b4bc06741aa580cd50caf0a4820a1e56b170380835bd2a6ba0600c0b7a48d704ca00160f),
(0x16014985802038603e0f00e1c73b80,0x52c3a03b803553c63c7b4590f8361003d7182ac6286844b07904247841bc01a01200a006003010ad61c465bd0208d2f02d506b8e62b1a023a087940443d8b3354731d8503e0d4388110d6e4b54f800400bd2a6b8cb19ccc7a08e6c0052910d61d6f800c21a96f0a5b0700430bd206ba0b5180c7a0ae6a8e400190c),
(0x14614985802038603e1c00e1c73b80,0xd58d20a5801a072d78c48560f0854807ae30921f06770b40c50c78d0836803402401400c0067321e4635d0280c7030a4741ed408614bc105b9aa399857820d23901100695360f5b80153d63734c9118e06348f839051844b701aa83d2100dcd124ca5bc4352de04b60e09ccc791106b8a0081ee10ce93354110de9535d05800661ca4735e9400225b94d491e300190f),
(0x17014435802460301cc666630c61b0,0x4f1a800c40d40f52c1ea1610e81871ed16a3e0ce91e310e08f18a1c504b1a310d003805801800c8302dca6c10f494c0634497b8e11900a42df0735241a1cb041e96a883039687c14d4940f3342e3b062300af388617358011c25325eb6348352dc08352f404406b0cb78ce5105a63820c7aca533c40640ed704c02b58f404ee10827334107b165088077b1656a8c62b0407c1a770405604cf4b4ee13ca06b0c410dc120c08539b05bd262bd8d138f0004413b5855be003040d3bccb62045001a16),
(0x1e016184c020386001cf0f01c73b80,0x7b462801501d63c3b46a83b8035620590f832ac6107904b07186845345207841bc01a02201200a006003104034a1b07adc42a80762ded818a0235875982a79cc07a88e6858510c014a1f06b9663b0a07c1aa710a433d4d7018b380cf6348e51c2531d8f515cd80085229ac3adf001861139607a60d4004172c664bda8001c0c),
(0x26014985802038603e0f00e1c73b80,0x348f20858560f7077807ac50d08b21f06f50e30558940f3036857803402401400c006110dcb7c0096a8a433d003ae0c6846a13c096c1cb035eb394281188521d0f6b170300411adca6a60f0040f5b94d49043001707),
(0x24614985802038603e1c00e1c73b80,0x82d2d63d4e4148730c41007301c01f05a5ac7a9c8290e6188200e583103e0f7358b525073148310401d005407c1ee6b16a4a0e62906208039e08c0f83dcd62d4941cc520c41007380c41f07b9ac5a928398a4188200e681183e0f7358b525073148310401cc01507c1ee6b16a4a0e62906208039600e0f7b85a00295a82ac5bc00d1a402d03d4303bc684628f8359071842c1b449079843c01a01200a0060031046b729a983c000a9621a5a473c2053c62734c958c225b92d53e001894b0bd2d838021a9eb0b9b0480411a5ab7114f0002b6a8457912308d427812d8396113c0a1992d72c62785406a60b7002f5b94d4a043081b0c),
(0x25814385802038c03e1300e1c73b80,0x41696b1ea718e8290620803a20e00f83dcd62d4941cc520c41007501501f07b9ac5a928398a4188200e901883e0f7358b525073148310401d101507a9601e8068169d238e21c1583dc2562c83427c1a4c3d034e3141560da15e009005003001aded008655120110d4f0adcd82400105e9534685b8435a8207ba0d494806b10b83cc7188297ae007354208d2d5b8ca7804352de04b60e088205b92d53ce31882f481aa82dc5234c802d9079c235080b736097802f5b84d4906a04180d),
(0x2e016184c020386001cf0f01c73b80,0x107b9ac5a8c520d28104e00e982a04c0f58e14d0055a60074ac00d4035e412b16a1a100b5481cf16406d0ee006808804802801800c2058d096b9ea1148653dac5c0e0291a03996c0bd42080694360f5b8205bd23239a8110ad51c0b641e6214cf500eb831a20056e1912d7a0221b9607a60d4340f59ca150cc401190a),
(0x580d5034603060304c19866ccc61b0,0x82d4c6bdc9104c541c83007580c05305a98d7b92209068398a00ea8100ae0f7358b5250720c4131401d600a41c1ee6b16a4a0e6288241803aa004a360459c4bc13042cf8369478c72850412868c61c2345a471433801600e01e006003180ee5a8a87848a581a82060238ce0728882ad8f1ac0a6b02448ce27b80c21cb030d07039482316178c20135865b9492b4055244e58cc1701e768d8a41483028ed5b92820441034c55416c498a9634107044f381c363d49220a7438041bd6c82883500e85bdb07040d2a44a60d6629980089cd7c12503029339a778907029ee0916c1906072d4543da720d40721af5c0e83b80a2316f80c41681265b1502a80b38c81709a8701e33a0ca2b0862b00913dae80422680c553170490605bd0a835c704161c),
(0x5814c058006c31809c0e4e1d83b80,0x330c50d20d30c48b60e78f41f06b38858e20568648670f20a7802401400c00652014d43a0979c43099ec6820b7148a3bc096c1c810d8b004cd839e403daa284e27208553ce0736094002c78c4e6a8cb001507),
(0x5614305800783c003c0e1e1cf3800,0x811cd62d2a3a0a678c41007641c01f0235cb614c74254f188200ec03403e047358b4a8e8299e310401d805407c08e6b16951d0533c620803ae0980f83dcd62d4941cc520c41007640c03f07b5cb618a83a924188200ec01407e0f7358b525073148310401d80140fc1ee6b16a4a0e6290620803ae0181f0317a802d6a000d1b821c03d23403572033c710598f8371c7b42142ac69c7a02247b853053c00a00600318981581cd811e2185e402d906b86262c202360e78041790685b9ac0056f609ae31062191ac005f072c437ac206120e680236b84f3ad8400564609ae2bc63105e45b81063420239a363d2b1002c7916e6a862081c0c),
(0x15814c058006c21809c0e4e1d83b80,0x107b9ac5a928398a4104600ed01014c6f0c710f12e12b18f00e40f5c618b1a618a3e0d2c1a40c91ed1681c40ae0e6004802801800c20698622b08f58c4133c0b641ae10d8f581cd818231316f099b0700807b54509c4e4040c7ac4e6a8c3291477812d83901189ac33c1072c013098e5bda9184066b84b79d8301190a),
(0x34017004601180f003c1e1e3cf7800,0x1ab10e1c50c91a116a10f3e0ded1871e112c1e708f005807803802801800c61009846c1eb708207346c21d6f1106b78181839a53212f01db072843235817820e584026b08f595c3001406),
(0x30c14305800603c003c1e1e3cf7800,0xd58d7802207a870072f48c08a79f06c48d08e60470d38e3866802c03c04c01c01400c006410dec035d0584021b5c159c8c7a540398ae83d880880c68d2b73c83209cd0b0105bc821b5c05be0c080415bc6c215cd001807),
(0x35014c058005823003c1e1e3cf7800,0x65a21e10cf12e16914c1ee14f08b1c90ed1e810f1681871a518a0cd0ce005803802801800c430b1e45820d718a0439478352f2086d62de183800299a963ce8728a6425e03ba0d50c826b82b7c1801002d611e3439662a1e9035d03a843239a06060b780af720c2485aa00190a),
(0x49814184c003c1e06600e0e1c73b80,0x107b9ac5a928398a4188200ee03803e0f7358b525073148310401db06807818bd6006b4e3163103940da3823c27c1b8c2c81dc3c828c15e25800d011009005003001886a584107b5cc601cf1050b4a86313141039b07ac401b9aa619eb0844b7a803741ac4240e299f0610e8481e72ba0c310411a9ec6820b7018e7a8685a422021809),
(0xa6119870003c18741cc0c01c73b80,0x4901b40355bc00d0310397ac7a403d1b862062cf836985307b44287983bc2a401a01200a0060032140d51d3042cc00a5e2635c640c237b1a272200484491818d7410f3980b291f0735421a5817a1d068085035674412a3002c7a06e6ac494810d08c8f2b041009e81992e6b0411a1e06260e681286b06479422001a0c),
(0x28616184c023000701c3e3e7df0000,0x107b9ac5a8c54a083104e00ef02810e0f7358b5106941cc209401dd01029b8c25e3dc3d631034229a7c1a8c35e0da2c801a81ebc231415634c25800d01100900500300198075b9ed4a8280196f4248e6a8e4281ac12e0a08c61008a47c1cd608616b00f241c501d664248e6a9e032de93b5c152022031a37110f2948d0086b62a01301ed49c2a139630898d03890794e6429e04b60e5ac0a6a4e47950602190d),
(0xf8001e003c03c01f07c3e3e1c70000,0x41ee525ac41cc520d620803d00740783dcd62d4941cc520c410079c0986307b96a6b128398a4188200f30113c60f7250d61ccb5148310401e502238c1ee525076b0c520d620803c80310783dcd618ab51069408270078c0222707b9ac5a928398a4188200f10033c60f718ad62d441a50209c01e100289c1ee5a9ac4a0e6290620803c0004f183dc62b5841ad49408270077c008a675003a07a53002a01a072d0896006ae20570f09f06d40720360f40e5097803404405406402401400c0064285ea008e371900504e66bd89225003b56683d8a011e5088ee320610308e1a0a6689e40158138cc81082e0146d7b20452c096b0d03b90b501c7334ac411ac039e158d4810c2273c056c08c08043535ee2a180089ee1a48869509502076bd8b32d48041877192d4a00b399906bd400b8821a9ec695ac0392b0c0485100f28c4671d810806e795a66088208ded61504700c703d68240aa48c4e0948d7b2001882e781a562083105cf2b48c800a4780623b8d0088230148c335cf0a1c1b),
(0x4b0118c4183061c340c6060f0319b0,0x4305b421401913c03903d2207a468413470478c520614538f836206ac71c3a878423c33048c00e016006003281ee22c2a60cc62bdc35c14c201c029dec58946095607a8c2205c3581e33142a6b8862ad4f71183800a01a9e64388c5940a3106c7b90b02c6f5152e090c84b40110d8481c8302166495af5300979c4470d011900d32d3043d4943407111838044161d207360f404406352f3b86820d402990f6c161131203bdb0720a60388a7c1835808353ca85b526001d14)]

set_option maxRecDepth 9999 in
private def d16_6 : Ds := [
(0x4ac11e04063c007310c260630c61b0,0x41ee6b16a4a0e6288241803e40290383dcd62d4941cc520c41007c40500f07b9ac5a928398a4188200f68045260f7358b525073148310401eb0082cc1ee6b16a4a0e6290620803d4001a983dcd62d4941cc520c41007a40029606a01203a93003206202a570540a28278818440c30268d09f06f38550828740f48d58c18460a30a7001c00c0060088ee6186d2bd480348b340a34a900599a3810a93010c69c811a4a7030a208da8798830392b641e8518ad01c4a6220120d6973d0c54005334020a98881c604a9e43390c5906b7a8096410e3980d2893043023201c853e0c4ada029d480a44b328035990e690a920d608392c429e5019ac121ca3852041d646bcca1a50a801a438d663010d6152251c27019ac121e9284c0395280a84c68c0a4b8867a18b004457b0c369dc73340112588814091acc87b487501a63a901588a9698a7520490c006034a70a9884884161c057b60e3180d3942962142061e1f),
(0x4a6119843030c18741cc0c01c73b80,0x2086b92a5b1e521cc310401f007007c10d7254b63ca4398620803dc0a20f821ae4a96c7948730c41007b01241f07b9ac5a928398a4188200f801843e0f7358b525073148310401ef03007c1ee6b16a4a0e6290620803dc0510f83dcd62d4941cc520c41007b00261e06204a04206a01ad08720c30d58369f06e08370f58a40978e5092054876003402401400c006732d4f7118580020621e3524ce1148a5a1a649e00081e960d6823845201a75a209328c75820e2b08a7b9807a027199426a408784a322c4522810699275a18f70043324f009cc07156f8308a4a1a01888c2c02110d8d4380f82401131a9791c340c4c4840f6c1c81046f4260c73401031221bda6721006a4412b08a1886960028741af781cc104e932c6312420635d043c43604097360f4040c10d266b9e8071917),
(0x3812584c022c2276004e0e1d83b80,0xde006bc82882dc3d61cc31239e31428e7c1bd23562181903da15415e00900500300188666002a7c1ae215677810a825a0105e65386b63462099ea7020c690a74b4107a14b081ec6a9c64886522de702550434617880c69a0a7040f5386d3104c001709),
(0x2e12584c022c2276004e0e9c03b80,0x20f7358b525073148310401f607007c1ee6b16a4a0e6290620803ea0a40f83dcd62d4941cc520c41007d00c09f07b9ac5a928398a4188200f980913d4406e00d40a5ee1eb0034ef0cd1c618a3e0d4718f00f5e91ab10c0c81ed0a60aa004802801800c433280163e0e6802f5398d31c622900d4acd0520e0105e61b58b53862619417360f004627280f641a60818f50dcd498400998d139e81a861119ec6820a7040a33c4d7106c041a0a),
(0x23812584c020c2276004e0e1d83b80,0x670d08370640f50d58960668731f06768e58f48760a38e7855002401400c006521d2d041e852c01339425b10d194803bda88256a10d4c784ce83400089ac33ce37288559de042a09684626340e541e61046e6bd8b3280522de702550434411b5867aa0e0002a7b06d710c200150b),
(0x270133046021820f3001e1e3cf7800,0x20f7358b525073148310401f70520fa9e01491801eadc008b4201aada3147c1a5a3dc28a3123d619419e00b00f00700500300198ab4bda7522001002f60da45a9c4189ec035d0504411b1aa7248f018a95a9a879e001106e6bd80828220058d1b9477902220c0a73e0c6802a7b04d71483011809),
(0x2c0133046021820f3001e1e3cf7800,0xd50f70b48022f6887806aa28650968f08960f2847802c03c01c01400c0066281283b60a7ac43229e06360e084026b08f515c30804d611ea5b863111ac0bd5070083139a163e0a008207346c21d4f001407),
(0x28c133046028020f3001e1e3cf7800,0x3543dc3c2254008adc29235601eb023da34a21e3427c1b0e3d211e3ce19819a00b00f00700500300198a90410d629672044a7818d8386410dec035d0504821a9c06b20f084026b08f525c31002f60da45a9c62810d4b20752c821b1a072a0f088015386d215ec001b09),
(0x2a012704c023820f4001e1e3cf7800,0x22f68a60a40e78b68a28471f06c48e5807af28778f0875047802c03401c01400c0065301e83b60b52423131e053a0d2140762dea4a1a6394cf401a9829631118d03950784c53a1eb5260d000ad52ce2405e6001707),
(0x2e012704c023820f0001e1e3cf7800,0x1cc1ab0044e914d12b0ef1e51cf3e0d451c814116e14808a005806808803802801800c81009437c1cd614c05b12d43d473980b525f0695031118d0b950780a732d407a60d400226b08f195ca001706),
(0x540123846021c207301f00e1c73b80,0x30e006a9e25c0148da3c201eb967c1a881942d22183c80de00f00b009005003001802c5244f691c318989505cd83c04300a83aa0d7ac411bdaa71189018a45bc0d4414708c4f4814c835c00a9e91118568c430b9404b20d7818e7a44752023001609),
(0x940123846021c207301f00e1c73b80,0xcb00358f06e1e118718a00f5441ab12d3e0d0c1691e70ca06f007805804802801800c620bd2062a0e694c021d0d829eb501af1048c2a46208d2f53810634c522de069e0a4014d7a44461423001706),
(0x93012384c021c2076008e0ee073b80,0x83dcd62d4941cc520c41007ec1c01f07b9ac5a928398a4188200fc02903c0a56e1e100340e5cb00c4074e81ec1441880ea12f3e0da718916d18f14c0ca005804802801800ca40350b7c14930c416b0e083dca1046d71deb530042816f6a2095184161dea73600198a07a12d829642180b5353043ca053da1190e5608221bce062a0e6814d79c4461823021a0a),
(0x98070050c26002701db04e1d83b80,0x107b9ac5a928398a4188200fd03803e0f7358b525073148310401f906807bc83d23d00068da01281eb1e35019c39a29834c01abdc7c1b0834e3901943d615815c15e00900500300190a07a96e830e81882c6812683dc073d8d09065408a4039487c18b3840933dac728621882d63cc983801038cf6352710c627b52171a0c0002f7086c3112d021c09),
(0xa0c10c0187987bf0000001e3cf7800,0x20e7b1ab524c541c8310401fc0430fc1ee6b16a4a0e6290620803f80461f73022c01151c32403953c0297247b4f835147a471443c01642401e02600e00a0060034a80f7050239485300ea4b20d72023111495820e7a92073c26214e2021704),
(0x2b06185302c000701c3e267d30000,0x20f731aa59cc94148310401ff07003c1ee6b16a4a0e6290620803fe0d007839ec699075256321441007f81404f073dac4192b3a864288200ff02409e0f731aa59cc94148310401fe03007c1ee6b16a4a0e6290620803fc0500f83dcc6a9673250520c41007f40407f07b9ac5a928398a4188200fe8040fc0246800340540d48c0045ee1eb1c61a81870c31a416d3e0dea1860c40ab1cc1c81451ae18a1af12d001800c22638a01b6047940c78c4a69c81088ad6006e811e100dac121e471441611e01b60e28405635e470d62104af181ae81180695e312dc9204012b1a25388f184027106f334ac088af1b58e8100110dc5035f023020638827b4e51840d7104f624a3081d0e),
(0xac06605062c001300ce68630c61b0,0x20f7358b5250731483104020207003c1ee6b16a4a0e6290620804020d00700913c41801501d01963859860c4340356a47ac2a06b83b4f8379c6185146ac51c6286bc23000e0060031058e3960d79801034e62ad8f40841695e033207704477940c740cd20c0e525f062d0009d8d129c533c22615e033607710607a92e8310b088ed600ce815e073d8d08ca4488416b8c57b2070002c7184f68ce5021c0c),
(0xa181180303b038180603e3e7df0000,0x20e7b1ab51cc941483104020004607c1ee6b16a4a0e62906208040004c0f1b801d5a000d015730690f835982b80397287b47187a84bc01a02202a01200a00600310c2f7008a8156110dcf011702a9283820a6bd8658c417b8ab22a004a00b61df0534cb501ee0a468308221bdc05960a2296073c2619d02021708),
(0x16053051826000f43d801e1cf3800,0x20f625cb534c541c83104020807007c1ed7254b620e6290620804120d00f83dcd62d4941cc520c41008241441f07b9ac5a928398a41882010402483e0f625cb534c541c8310402030300fc1ed7254b620e62906208040a0501f83dcd62d4941cc520c41008140443f07b9ac5a928398a41882010180487dea1e800352b00958506f00d5860ed3e0dee1261c81af18a1ec00f4871eb0a40a90ac002801800c411b1a97120f004626348f041c90812d609ee58c8110c8f025b0638017a462610ce6802468d2e79d82081cd60de940883105c96341023c207b9226114368029634647144f081a0a),
(0x1e051850c26002749d804e1c03b80,0x20f7358b5250731483104020a07007c1cd79947621692906208040e0d00f839ed61d4642d2520c410081c1441f06bdc93acc8530a41882010302483e0f7358b5250731483104020703027c1ed7254b620e62906208040c0504f83dcd62d4941cc520c41008180449f07b9ac5a928398a41882010200493dec1c81e80034c406f1a600f40d4ee00e5cf1e90ce12d3e0da81241ca0c71eb0a60a90ac004802801800c6113ccd6020970861634067c1c9005ae48dec408c209860635f07242073c62625466992c00c4469601081cd608c938de00bd2c134cb70c4173cc01a60c680264b44c791c3081c0a),
(0x96053051826000f41d801e1cf3800,0x209231a63bcaa5a1c3104020b07007c08d7254b61d0533c6208041c0d00f831e97150432d4768c410082c1441f04b5e431d8b4154e1882010582483e0f625cb534c541c83104020b0300fc1a47250579d4b330620804160501f83dcd62d4941cc520c41008380443f07b9ac5a928398a41882010580487c6c10f12d00e4ac00340f40d5251c71ab1a41861cf0ed18e1a83e0dec1850871e81261ca16916d16f002801800c620b92c68204788234b9ac241e0081cd78c893b0420a46c035d023c20735837a5022002f48c4c219cd0818478d2d289c313029039b0790012306973d4d104096b04f72c64081e0a),
(0x1a0051850c23000741cc0f01c73b80,0x83d8972d4d4148730c41008301c01f07b5c952d88398a41882010683403e0f7358b5250731483104020d05107c1ee6b16a4a0e6290620804180920f6bc1b479053800d0357b003d0396a47207b8718490f836286983b82b042c7982bc01a01200a006003185ee4804883582039a81bd26604a403d676412a3086943c0c7402d0810d70d2f5b0400a18d4b9ea10c221b9204360c780297886c7110d041b08),
(0x540053051826000f43d801e3cf7800,0x20f7358b525073148310402110680fc1ec4b96a698a83906208041e0601f83dcd62d4941cc520c41008400443f07b9ac5a928398a41882010780487c0c54b08d0cc00458a00e50d0cf00f50f1851a73e0de114c1251c714e08f005807803802801800c62238016be0960c82638097c1a11046d7b9272300208d2f634a47004120c0c6ba097840c7244f6a883041a06),
(0xc30083819c183bf8000000e1c73b80,0xcf0065e41eb1ac1410085e110d00a5093e0d4e1c71e918f147007869009805804802801800cc52312879e0a0046273c0d4c16a20109298ef73142181c90ae0d7a8a64114063e074900a79cc960505001906),
(0x12c06606060f010063026064c361b0,0x1a71e31aa1af1ae1c31a608b1611a51c80ae3e0ca61e71a804d08c08e04b08f003801800c4153585839eb004457280c7c16d701ec68465224432012b3ba0f418093bd04539a6184456b00a7c16e0814f2b0ee6ac441a4e043d7071822531a05ba057840c728a36bd6200180a)]

set_option maxRecDepth 9999 in
private def d16_7 : Ds := [
(0x12c06606c003600c63026064c361b0,0x107b9ac5a928398a41882010903802d2c08f00f40e5671460ad1611a51070a800d5a61ea0ed1ae3e0cef1c912b1c514710e18918f003801800c603bd096b8262006f6a482305c720c0969d10719e01b5c72152133c206b9451b1e610c893b8066c10f0894d600ae82ded03d44184c271dc07b581214691082a6340b740af1912e3810d819e3010e943d6d718012b94263d0b68c0971c886b0cf011c0e),
(0xc6000783303f00180600e0e1c73b80,0xd0257b002df8303d7a84b41bc7904b801a4a802202a01200a00600331c09215505bd03089ee031506ac084916a69cae31cc042964815e9088035a9906b9e3105cf035706294b039e140d261040e1a96d7b102001308),
(0x29806186c000c0606000e0e1c73b80,0x12b8201c8d601681ebc23dc28c2822587c1b4834c2d01da2883143d015e00d011009005003001840f5b468511c21840c7b9505b4421816e0aa0c6bc221820c6adee5040e63468519e21040d60df072d421814f6b20b704411bd8b6a1ca025002b8eb83d864a007595d033c83101ec5b60e504e6025a5641ca2040d53c66591c2001a0d),
(0x4c05c07800298132b01826b0361b0,0x7a07a83ac23c52c6387b063c62878469cf832987b403d43c79c7284a07ac4b03247b813c00e006003701ed504851b04209d4d025d02bc602356871ccc7906c33c0b6c10e035cf30c2811484199cb035f0430222b5403be0970c0f6ad0e30584001b08),
(0x14c05c07800298032b01826b0361b0,0x83dcd62d4941cc520c41008501c01655807207a248478960908d3806a848b18e50868570a60c48d29f06758f38648530f40a58c70c7801c00c0063021e621dcd5b1a073ca121c6610c80439eb8198d088a77012f829ad03dc7090a340803331ae5bd0520c8c4380b6c0cf104ae3814f825a1028ee12da92bc0363cc4535cb4380f6a82428d82011d0b),
(0xf00010706391c0f831df0000073b80,0x41ee6b16a498a41a0413804260819303d33c5b841472c634f8352c61c7a87304bc71c43801e01601200a006003315ca3920f6a00401dee28548698626212183ceb010c573c0d3c1482010f7184a09ca21858f02cf04a0c42bdc051e0d40c227b009441673148e79db050100238c83b5ea6150703d8128c8e100e8098ac789c401140c),
(0x19805c0780023807260700e6073b80,0x41ee6b16a4a0e620c412804440e03383dcd62d4941cc520c41008841c06307b9ac5a928398a41046011003804e0f7358b5250731062094021500419a9625601c9d015e1d600a81e81081ab8221a31c3c23122507c1bd821e39419c18e3d229828c29c00900500300190ac798086c16e0814e3898d32466021ac29dc159004299ee5850c6900d720c163d65201cd599e80b0a403dab438c161443038e17c1a9501ed7208360825081e968d87438452218d02dd033c6203527741ea090086b0a671d6f200ac6b961419e5219c8031f05b46203d496c1c70900c438ab6a4cf1046d51de672405221ac019d05bc80735851202f3008c720aa6996f041e15),
(0x7000b3819c0038f8301800e1c73b80,0x20f7358b41cc520d420a402160430999e31600c810a822d87c1b4e29801ea1e3ce014b123c231a3d20de00f01300b009005003001a80920c2c795622140641d504b1e5330083a5ea810221ade06a60e508605a42e835ea290cf525013b0042998f021303a94903d841982b2900f3254762025011909),
(0x1c3c70f3f83f8000000001e3cf7800,0x106b1ee5a92418828398a010b803f860d62d4941cc523c620b8021800711c1ee6b16a4a0e62906208042e00e1f02d0210116b85845947b0438f8322442401601a01e02602a03203a00e00a006003320a081d4f4adc00898b510ad1a54b480a809c9030149598e140dc55a920104e4314621840b2352c829073156a7a5d002d49018a340827031608),
(0x5400f0050000780f3c1e01e3cf7800,0x3dc3523d4216010bd82da34a7c191e3c22583ca21a21e00b00d00f0070050030018c446a82e4c1e01048a7012f834673218d2bd70700e642de56b20e0040e68866495e4001605),
(0xc0ccf0078000780f3c1e01e3cc6000,0x20f62d0752483105cd314022f070c4c1ec5a9283b9a62906208045e0e09983d4941cc57348362c41008b81c11307b9a83a9241882c598a01160286260f7354941d8b31483104022c0504cc1ee6a0e62b1641a9220804560a08983dcd62d4941cc520c41008a00c33307b1683a9241882e698a01138186260f62d4941dcd3148310402270304cc1ea4a0e62b9a41b16208044c0608983dcd62d4941cc520c41008940c0cf07a928398a41b9a20b16011180788e0f5250773483104c562c021f00d31c1e8398ae6882a4906c58043c01a2383dcd5258b20c4141cc500868030cf07a92e6a0e62b1641882010f80389e0f41dcd3148362c41524021e00711c1ea4b9ac5a0e62906208043a00a6783d0762dcd20c413154900870014c707a0ee6b1662a9241882010e00289e0f315cd62c835244141c021b00511c1ec5b9aa490620a0e62804320086783dcd62d4941cc520c410086800ccf07b16a4b9a8398a41882010c80099c0440840650f00e40c40a5890024cb10d0290c13e0c4500580780980b80380d801800c64082096bdc251d060418d7b8ab315d00204b0b4e7400ab6360e798640092a6c1cf0a0e07b9ac22ca341cd002daf7158320a004b9ed0a8c558149408ec0b160498af128e1734013147021c45301c7406025b422038642c0c96882d01066515c9734c0809043942e694020a08730cc5381cd609680980d2a0e1609cb181712),
(0x7818981b0230307260300e1c73b80,0x41896bd0a72ce6290620804480e00f83dcd62d4941cc520c41008b41601f07b9ac5a928398a41882011502503e0f7358b5250731483104022903107c1ee6b16a4a0e6290620804480320f5b86280355bc1b41a47b800d03d0317904b0610f837a84a07ac5183a82b02bc01a01200a0060031844e63e004b54313dcd0a93060062531cf4b600094885b1a679e00100696b1c853c2522d0f69987800017886a6a56c7254e0086661e010886f4a9ae83000539221998778540725e3330e11040c7a54d71043051a0c),
(0x2661a180f023018761c00001c73b80,0x12c0ad00340c46f1a412416e3e0da118a0ef0074e81e61260068a8008804802801800c430b1c8681f049cc4041687a4aa3808e52d2f414c732c042b90f828620b1c06a60f404437300f441a94240c7048229865200e84aa0b618e6580857a5ca42500730271988200170a),
(0x27018071e03000f80e0700e1c73b80,0xf68c38f08378f50a38671f06e58850c48f20e78360c0803c02c02401400c006312da90bd90500c4015077c1ae6040b4b44a61de301dc82194c4bca21ad2d029907846113d206aa0c59d0e018a962a042988e601e7835010358b1952478823125eb6020d5240a38c4e6216100150b),
(0x2f018071e020033801c0e70e073b80,0x4247901bc42c02901919c634f8303173c60471c6105b861c33001e02601601200a00600341d801894b4c02312da70c18f40062584e87b1b000c2262c0d3c1e8525c02990c3c086215cc03d506a4e0424617314b110a0638c1535e9001808),
(0x64319030782182cc4cd80060cc61b0,0x41ee6b16a4a0e6290620804780c1e1839ed4a96c41c83104c5008dc1090707b9ac5a9241a0e62882011b8120a60f7358b5250731483104023400950c1cf6a54b618a838824180462010a383dcd62d4941cc520c41008c40055307b9ac5a928398a4188201180002ac0f40d40e40656d0085c308e04f1e13e0d251ea1230891871cb18104c1050c7005803807801800c606292d42ce4094cf008274a20b08920599af640a62bce20b92858005325eb3890e0a0ee2906f6194001d0e628a433c603b8685198579020125e5619a75906c0290d7260701d0c728c42bc641818e3a54d2a10770083330b050449018ac7b60b299e0589c9440274380453d8680cc503d2b408ee080a60b9e940967071a12),
(0xb01c3c079c0600c001c0e70e073b80,0x107b9ab52507330a4188201198180c60f7358b5250731483104023202c38b5e3da35c00c81ca12018b123027c1b880d628e00f29601301700b0090050030018c41801ac42dc7188300390c3b565201eb5392d618620820d6216e3b16e0148348826525e0298ec440862918f0394b6a4411820e430ed5ac0c218a1509c92998a2016f83920218aa4b8ec5bd4903d863950b231607288130d2502160d),
(0x10cd0337800780c003c1e1e3cc6000,0x41ee6b16a4a0e6290620804760d60183dcd62d4941cc520c41008e80bc0307b9ac5a0e62a9241882011c8078860f7358b41cc520c41524023800f01c1ee6b168398a41882a48046c00e6383dcd62d493148310507008d4014c6072c08f48f60012b7003205ab18052a58d78e38928469f06b28a6002c03c01c04c00c0065301aa386024a04103584340ab1a40a618ae0bd0b4a8067a1702b8e32004e636017ad2a02d05741873240a2bdcb419874a807315d07ad03201820be0e6ad2a0218e340eb784026b086795630398f4a86822cec039641a849785493adee330a8038097ad8821d4306180f),
(0x15010cc61818620c30d0660c0319b0,0x25c3d400cbd024e31e008bdc01eb523da1862ca3c27c1bca2562d020611019809e3c619e00700b00300194ce7a40c1c16a781cc684c82a84503c8e321236282243d6c6ba0700c804954d81de60890b780ee835832352f01cd0428c5725e05920c5140e7a4cc1856a001c09),
(0x1541033606181a033c1401e3cc6000,0x104b9ab629e7414c41882011e82107e0f7358b5250731483104023d0030f814a4e3d0012804808b1e30618219615839e39208a11621c7c1b0a3521da25611808c21e007003001b160718e3810a820de010589741420a48d041e32a822025e36c0aa20c044bc2e52d8220dcf4818182d411352f014703286023d217298b1082d7a4061c0aa20dc978162831411012f1954d310602258e11c2f5802d7a446220aa021b0d),
(0x15410c36061e02800cc466080c61b0,0x20f7358b5250731483104023e00445b943c231e34c24a09038a0961183527c19c62ce3dc3922c23da2c62563c609e10e1c2007003001844d398085c1e562c0e11870204a7021ab0a8a9189070348a0c0434840c398436ade5104cb6818783ca9029c71b56641064729808212b780687a481730ea191477010b83d2102ce6291a36086472d4061e0f488256b0c77c16019128700ef82d41119ab2bcf060083538e97ae0802c0c1944e390c1011a11),
(0x55413300078798a330d061830c6000,0x107b9ac5a928398a41882012403c4060f735073158b5244120c024707800c1ee6b16a4a0e62906208048e0e101839ed62969418e520c410090c1620307b9ac5a928398a41882012181c4060f7358b5250731483104023f0011581ca1e01eb1a00880ab58004a4e35028a2ce1927c1aca19e28c3963d41dc29e14208a246112102086007003001ad206918581c6a0890673ca33c004181827aa090b8e5034484c1613040733849794681814b790ae485801a9eb619c14902011c8e32caf1940732da250509314e08342a12129581a461e051a92052ccd19c8c298a06890a824271816a710af4858531e0068941425695020d21c6c298051a0497a8e100dc7610490bd6b0242c215c750c83029cf5892c084063bc4971468105ee320871c000298ea689614248373d6c1283000c807a58e8096a0256a3b4861b0a4180ac5894172441038a77c086408204a0e430dc5061e1d),
(0x433103378000780f3c1e0060cc6000,0x41ee6b16a4a0e6290620804840de01839ed62d49315071048300904100cf07b9ac5a928398a4188201208106660e7b58b524c541c4120c0240010ccc1ee6b16a4a0e629062080480020677b873c43833c03510c42c00931c22401901102102903161403903d78420432cf8350c41412471c30440c62411421c52c01601e02600e02e00600300c8141d25539ab031c543c6931c0532c413a50d7a0e06b0c3811652980d61c3012d04181aa11e0848422035442c0c91b80b4a0ef2298302de1724c32b14a481c21be0b0916c03d0674147280646a92811dc1025c77ac652298a481e413a0b1856c038c77c12542c0c79cce0a505052710),
(0x8660e002cc0c38071e0c0c01c73b80,0x570052e68d7001a77806a560072a40950958f30f09f06a60770e30b78b4003404402401400c006802425228c25b820129c3621ed4a1207046481542215674020e624c7330102bdcd59062525a18390f018e02bd8e811ab1046e7b52642801029a91b1cf40909700432a8900a00920c4b715411882a701e883522185ca035307a0042acc74bd0e6040a1a50f73562001a0f)]

set_option maxRecDepth 9999 in
private def d16_8 : Ds := [
(0x550c0c2618198300fc5678a000000,0x41cf6a4ea621662146208048c0890783dcd62d4941cc520c41009180830f07b9ac5a928398a41882012280261e0f7358b525073148310402440044781081c81ebcc2560d235420224a004b921c614e3d61d82c835c38e7c189034631a30e09631e11838225c3c209e0860c20030018804320237156f41c0e628500ad20094681196471c411acc03be0522d007a582804ea089c6381e3820a75806a486024304171de02ae064044b21c0f2c103042209),
(0x1540c3038618180330100668cc61b0,0x30a3d01121ca15a34c19229e28a34e2461543c631e7c199838e3922cc29635c11411e007003001882653409740af190ee5810a8312f0394d090c34080359d496390620c8e79c0a64128104cd500ae825e41a16e0313079c643b9804be0b4002a7944e68d26001a09),
(0x2540c303860460c03c140060c319b0,0x41ee6b16a4a0e62906208049a0c419839ed6254b418e520c410092c1183307b9ac5a928398a4188201258118660f7358b5250731483104024a0070cc1ee6b16a4a0e62906208049200a3902902d03d62833058c7ac33c70c61c5306947245982286b813401122c23c00e006003190c8500ae3ade4198ef041c55a16a024221c08f610674980e5a90520d07599c54bc03221e53397038149039822406b0a9607b02480d221912b38146838a321d26039704148332ce57a6080006b205457192f05170c),
(0x4cc0f0c606001803301801e3cf7800,0x41ee6a928398a41b1620804a20998983dcd41cc562c8352441009401311307b9ac5a928398a4188201278099860f735073148362c41524024e01311c1ee6b16a4a0e62906208049801e6178461469c7b803d00943c0190350310295147ac61c624534f8352c32401601e02600e02e00600362ca08214f498e3201211320b7a8c5035075412b7316a04085799233140c524f0435604ad4321845604a03b569429cc301434b16130885051a08),
(0x4660787403b30018060c0c01c73b80,0x83dcd62d4941cc520c41009541201f0639af4a16a290e61882012982303e0f7358b5250731483104025300987c1ee6b16a4a0e6290620804a400f0f1ac63c7b800df835bc6100255b47307985a002d3a85984a801a2a002202a01200a0060031046c501e882d2848c10505ac12c20525e3431ab100226290f4b9631882b4a1ea83001029e81ad86488434854b63e080002862c4979143041808),
(0x10b078068c13004001c0ef01c33980,0x83dcd62d4941cc520c41009500110ee38f38768f5041801201a072f28848e20062f70a20658c78e28558d30a41f06e60c28320f48e30b50a58a68a78258b0800c00620806f6ae0c43980590434b8a8090a059ccc825ca088087357060de5480875320b798a902cea6408f300a76288e5bcc90058e408ad7ac64280cb4ba07628221b90063e0b684036b1067b9620890d6006e82dec02d22411e518422431a05ba03780286b04a73d6301220f),
(0x18c07806b010600c00c26d84c361b0,0x20f7358b5250731483104025600407bc609c3ce31038638e1d401889629a2c225014c30e15c1d67c1bd239821428a38c1dc31231e007003001808359cc1509c9104ad6220f72c020a0af02dd0635002b58153c6b110607a92e834c7104ae4018f82da1035c828d8f509805b90233ce5080227ad0e4b4ac1050d600ae82de3200cf72a0969d805bca24b8e80a4e022ccf80d8a601661152e3a0220b1e5021b05b9c07b5812146711c066106b7a54e011c11),
(0xd0608600f00c39877e000001c73b80,0xad18d16a14f00340940e4055241a11cb1a43e0dec1c80ae0068a8008804802801800ca402ce6741a9608237b80a4c1a80886e781a8829242812c33a0859d004b9e1208a618c400a50d829cf200a862dc64b4e5201c742e0d3240429dab4990e625007b8271988200170a),
(0x24c078068612006004c06d84c361b0,0x839ed5b0c929d4820c41009601101707b9ac5a928398a41882012c01402e0f7358b5250731483104025700c05bce1160981dc19801eb4a016bd621e29621838631c38a2121187c1b5015611c1523c611e3542c619a0070030018c86530075c1c900d4b311ec09d21121ac03dd05958b024481c08128c0f72881309670818e4148d1ac420956d031f072083329c04be0c384055b44c7a5c820d4f3016e824e2095ab039f0620833314972e0700402635c832de5031e0d),
(0x268078068c12006001c0eb01c73b80,0x20b621cf51da93148208c025906009c1cf6ad864a0ea290411804b40881383dcd62d4941cc520823009680a02707b9ac5a928398a41046012c80604d2b1a71e10054cd1811a80cc1c63e0d4b1640ae1cc10610a1e40ab0af004802801800c207ada32214e1082063dc882da3010ce51d8f0a4a4025672b1e132862035887c1cb094877a54e5c0c0200ef4a9cb098a52258702dd0518a4019e9629cb3886043dac82dc1081eb68ca8238452198a4b970380a452cc07b2074808c598a1509c904170e),
(0x5c07c05e020982c0b018260c361b0,0xe312c08f00e4c918a12116d1061e80ae0a71eb1ec1a63e0cc51cc18916710b14c14f003801800da073ca11ac8611066721907b4e000cce410af69d83200cf71e086356a008e97c028290664381079dac088aa6820f4b96102caf11dc953588011277c06a3044b7940a7412d20d8f3010d81dc3030cf225a74380a4a04b3bd850806c798886a8ee001a0e),
(0x153073059822188010c06e600c61b0,0x20f7358b5250731483104025b0054c8169dc3da00cb5e35000e81a81c91a3d431c2861ca35610e7c1b0a19e00891c18e11619800700b00300190606a568839475012b40ccd2b0841a507029ac5b883035885c0ea730093a066715441040f3b4d02adc5301e950a015b0c5028eb7c1824a9205a0868158308807299d06bd6b3812208cc46940113d656a9c732c07198ad51049011c0d),
(0x19805e04f020381861c30301c73b80,0x107b9ac5a928398a41882013183803e0f7358b52507314831040262060878d615e382006a9a01cb1c34801aa9c35601ea580dc7c1bd02d43c831e31000d01100900500300184085b869699e21046b7352a43c052298d719e7801095804333cf008c417ac0e441a9081ed48c8b720452314f71da6800201bc4d4112b708615bc0d4c1c810c2f5a5b070108024c3131677858033d444b9072802f1212e5b583021a0d),
(0x17807605b0203818260300e1c73b80,0x4169521ed730e6290620804c00a0718292b635ee41487308230097c100a706b9e852d2c31483104e013401480e0a4ad8d7b904198a209c026102881c1ee6b16a4a0c520c413804d0043038292b635ee41cc418825009980848707b9ac5a92820ce6104a013301084e0f7358b5250731483104026402107c1495b1af720a4398411804bc040538292b635ee41cc419441009740808f05a5487b5cc290e61046012f80814e0f7358b525062906209c026100981c1ee6b16a4a0a4398620804c000cd1835cf4296961cc5208230097c010a707b9ac5a928398a41046012f80114e0f7358b525073148208c025e00129c1ee6b16a4a083398a20804ba0021783dcd62d4941cc520c4100970000ae01ad20a30f20b30758e6002a03a042062848c70720370530349f06e08c50870a78858d40f60b68c4890803402401400c00660248c388a1520065a9070b0444ac0a490c34082701488531a673ce0215a74396f618807198511c2f408234b5ca22de01046e525a67ac010392f1a14c6888073d050984d600c7515897ad04681ee31068104a73018d224aa43cc7621402ae0448088635c9798252150c680ef819c03310a4b96509c0649dcc5954821480635c681d0f1880a685305b9e73010a4960462c411a9cf5912d008236a56f339401006b735484bc23101e95360e5846202dcd5412f0b80f6b083408252150c6b8ef3400031d0a4942462ce6621492ac90000237a54d6396212211f),
(0x8f0100761c1e03c00e0700e1c73b80,0x107b9ab52507330a4188201390280c60f7358b5250731483104027104c38c1ee6a928398a41b1620804e00981783dcd52507314836082b009bc1302707b9ac5a928398a41882013702603e0f7358b41d4931483104026d04478c1ee6ad4941cc3105852004d80580783dcd5a928398620948c009ac0b00707b9ac5a928398a41882013500783e0f7354962d0731483104026900d07c1ee6b16a498a41a0413804ce00a1383dcd62cc55248340827009940112607ac0801a820032042072062d38e58f21f06638868d78e48c7035803c04c05c02c02401400c006402cee30901614047158b3bd0930c41801ea625ab291c03a18d59923009cf0a56a6b0802ad07625e6704626b00f4c16a290cf41d8d5b805219cf02cf0620620c00d6296f48861041ac4adea41c0e791464b4a208d2c5b48a780430820f4ad4d62c0f618a1708e43148e681885bcec581e9094647098b03dc41186128c407a9ab83121315c462d0f3c006291cf621678016c780a61b850200862b1670a1cf0c1a17),
(0x50605e04f0203a0061c30301c73b80,0x1ab08c40960f08e78f30b20072371f06e6075877803404402401400c0067300af62e044a90902de70c04c325005b0e1809e6380cb511054b1a208deb039106a52803ce60c04b608235bc0d441c931c0b51130430a730149411e55b0e06112852caf300c75bd050918900140b),
(0x54304f0478281a0070c601830319b0,0x20f7358b524c541c8310402730051c816b9201c80c810ac235409e00898624e39811230e2462ca7c1bdc21211621800b00700f0030018829800ed7b968600a950d0e39889681c4189415b08302dcd340aa4a0e05b0c1809e53140b7a0901b0e838161116067a4830358a5c126700a65a8876a18341c0f2983012d862816a2220760ca032de82046c398ac3906f5a140011a0d),
(0x50e07c05e02038000e0700e1c73b80,0x670a60660f38e78b2001a820b38b08c71f0635887803c04c02c02401400c006702165225aa618430bd6072a0d4a0e0610a983d661046b781aa83929501e7406025b0e042dea284cc49d0062c8a2bd26001507),
(0x53007c05802038380e0700e1c73b80,0x7846b801942403950479069cf8353c03533468453033c51c01e02601601200a0060031844083da95b94743204325aa014e8031a55192b2254b00c4879e01218ad601c783d00089eb1b9446a4862b1a079e0e4100c2a0ef6b926001708),
(0x3f017c040381c0380e00e0e1c73b80,0x20f7358b52507314831040276017c0c1ee6b16a4a0e6290620804ea023f183dcd62d4941cc520c41009d003f0206a05a04a378032920d50f69f06c38960b6803c04405402c02401400c006742405329cb690e9400c46357028109690eb3298531480425ed740ea5b00848da181d0049d4b2848d620093b48c32d45031407),
(0xcc004f0478281a0c30c781830319b0,0x107b5cb625462a0e20906013b8247860f7358b52507314831040277044f081880c81e810bc630e2ca39811a09c3c22127c1a5419621811e00b00700f00300194cf6106851e000216f29c4c0a4c62b0074296383cc02bd4c5910719d0b018a96060f20d40299af74181124083b9ed82c0879c2b3258513c08394c11896c021609),
(0xc80c4f0478281a0c700781830319b0,0x41ee6b16a4a0e6290620804f2089e103d03102901101902178c63861c6ac234404f8323c5147a450412859432c43001600e01e0060030892b734ea4400b41c1049845784a063d44434e61a0eb09809609e5089208350a3adc02b0c419da87a864500cc73db029d0b019e960a0519140315af74186281ea62c8838d8679483428f0018a062d0a79027014cc5bc8750d083ac062898983cc5780835a8f06140f3306b520e4011a10),
(0xe00018730383c198660c0c01c73b80,0x83dae618a83ad4418829009e01188707b9ac41cc520d6a1052013c020c4d8d1e400b5e818e16c0037e0c0f5e61ea0af00956f00680880a804802801800d6a780413b0d0184087b06559122425e008c8c2c04208deb524c860043601095bd5008c2263c0b441490816f60cc83a845201a63a2097b8411bd285914c0086163c095410b4a00f604a32344052dec0984770c063bda55a14e210057b8e9521a602150e),
(0xc00c30c606198330301801e3cf7800,0x107b5c83a924198ac5882013f8266260f6b8c541d8b20d49104027e04c44c1ee6a928398a41b1620804fe0866983dcd41cc520d8b52441009f810c5307b9ac5a928398a41882013d81801dc51411e518700454d00a44900c40f44e1811a73e0deb1e91451e71a118f00580780980380b801800c6023c2a61562494c07b8ea825a83a00f695905b8c4181e24ae0c0a80323c2b49d42610601316a825e141c0e2997063dab601c409e0818822182095b584531607106811de11900f12d5048585019ee4256a69d4903483308af088205a92e231a3051b0e)]

set_option maxRecDepth 9999 in
private def d16_9 : Ds := [
(0xa060187703830198660c0c01c73b80,0x418d73d285a8a4398620804f408c0f831ae7a50b5148730c41009f010a1f0635cf4a16a290e61882013e820c3e0f7358b5250731483104027d00e07c1ee6b16a4a0e6290620804f80150f83dcd62d4941cc520c41009e80261e04ab70c4001a92005a750f4007a978f51f06b30b60d40c20f30c50e6003404405402401400c00611898f02d30520016216223d2a1a80b30c2e11d8f4a180188af2402a03d63099874094b78062330f0088617b0095410b4a00c784a3234421b00b525e8804411b1285914f029607b027119c3061a0b),
(0x80cc30c607998330301801e3cc6000,0x83dcd525073148362c4100a2014c1307b9ac5a928398a4188201438218660f7358b5250731483104028602c03c1ee6b168398aa4906208050a0482783dcd62d4941cc520c4100a10080cf07b9ac5a928398a41882014180607e0f7358b5250731483104028200333c1ee6b16a4a0e6290620805020061f7ac73402903d5047b40116bc5147a431c03953c00961c79c12c01903130411460401601e02600e02e0060032980d129d0405270382d3312b414640098b4c14f0b1607106811de11900f1257060546281ca136084854901483688cf088205a92e230a3081d08),
(0x6060f803c003000701cf0f01c73b80,0x107b9ac20d6a4a0e6104a014000054cef1a618a00b40f46e1c41e118d3e0da116c1811e61841ea1cf00680880a804802801800cc72c00a6bdc4594878016d638ca5016c7a0a1219284bc021ad8a805405bd88384c4494860414d638eb4012c1896d53c211818e122097b4411bda04192c708237b00e441a94258010d6f540252016e3b20a698011b1c24112f6a00978c4b7298101180e),
(0x4660f8070003c00701cc0c01c73b80,0x3883dc2483d815c0069da3422420de012fc1a5a2d034c3d425400d1500110150090050030019cc02ad4e835e4088034a1f0731a52016849e066a8a4035674c10a308236340f441c92140d5a4f03290208dac039307a0c03954b721af225006342a1ac82001909),
(0x5800f804c003807003c1e1e3cf7800,0x2d011c008bd83567c1a561d41da1de3ca34a3c229a3d011e00b00d011007005003001a12a018ab7b20731caf501c98350220d6e030307b4e62a9e06a60e404026b08e595e3001705),
(0x67009c730381c1f87e000000073b80,0x20f7358b5250731483104028a009c7818b5c00c806bc21c87c1bc831a19e012a420ce00f01101500b0090050030018c4163d6881c0a4a0e4189a12b006290074bdae820620056a440ec79d28014cc2060d1840c7890b49d49381020b60460d28384c56104d008600b0eb43d49011509),
(0xbc09b03d830604300c860630c61b0,0x20e7b4eb4a90c3144120c029c04411c1ee6b16a4a0e6288241805380482383dcd62d4941c833144100a6c06313073da75a548610662882014c00c4260f7358b5250731483104029a0130cc1cf69d6952186290620805320251983dcd62d4941cc520c4100a640463307b9ac5a928390662882014c0086260f7358b525073148310402970108cc1ee6b16a4a0e2098a418052c0210b83dcd62d4941c833144100a4c02313073da75a54861062098a014880318e0f7358b5250720c41314029100531c1ee6b16a4a0e4188262805200096383dcd62d4941c413148300a3c0121707b9ac5a928398a41882014700219e0f7358b5250720c41314028d00431c1ee6b16a4a0e6290620805180082b83dcd62d4941c83104c500a2c00cc707b9ac5a928398a4188201448004ac045e11c100744f1ca00648d04510318814e1eb3e0dec0e812f1c718918f1cb10c0880c11a31650cb003805801800d4041d63338a9218a162d2740940088f0034af331ca0256d219c540d28028c51c08c58c8b7a12e6c14000d2d5910e629e501967121c9605405b8c521c680a40b798a460d01701ed284871ac450254c30ceb0a1053052b38d8a0040c3bc467152d081877b50e28c43029ab221e74b92b010c87c0655082c3bc06740ad105877b4ce2c0050196c121e9384c5031480c04b49408530cb08d2720d608390d4a9e32012e7a20a6ac8303d0b741aa498a079d8b12501298ec50049805062814c3ac494052058cc5231ea40109628c438d651808e42de56a541008ef698656380323d09715aa598a0730eb129013140c5a0f012924181c853e0d4ac41031cd2c0c7798a76290248600141f26),
(0x1cc0b0c19e0780cc30180060c319b0,0x41ee6b16a49068398a208052a0222983dcd62cc520d4941c4100a500435307b9ac590620a928398a01490018ac0840a5cf04f16d18d00f5cb1ec14110d3e0dc11e11c51830ce1e316508f005807803809801800d495b0a080c46084405bda98298e681ee6050b38c420b16f6a5ca8010703cc4741a5194c022927821630880c735504adea48185590433054902c86640232882b639aa7a6005812e608cd2a82a481861ae0229107038867c1a3298a04a0eb229c3031a0e),
(0x19e19e030c30c1806000e0e1c73b80,0x41ee6b16a4a0e6290620805600c331839e942d4521ccd60c4100abc1862307b96a4a1ac398a4188201578304c60f720e62b5841ad420a402ae06089c1ee4a0e66b0a45a86208055a0c111839e62a0eb5106d6082900aac1022707b907315ac20d6a1052015581044e0e7a92c590662a0ed10402a001863c1cf5258b20cc541c4168053e030c383dcd62d462a5041882700aa40288707b98b52507314836882015000331e0f7316a4a0e6290620b4029f00661c1ee314836b16a4a04138053c0015383dc8398ad6106b5244100a740022e92007a02a04a07276003a540e7801a05a06ad08570a09f06b30750d3003404405406402401400c006208c107356c7a8620820f5b54e608203396d530645a80e604a321846381242b60c521ac03d4148d06104437a80e6416d0880343d6d5398601c2942d8a23443039a15416c78c013bc4b629cd1040343d4d71183106007356c7a820629e33b8cd11cc40410a6aca91883003d6d53989400cc6920579c8501d6a4412e32d4d00c47719814a0e0834af2198429c10521c932c043142a4b9075b58079d21808c85a80e394301188208d8b53ccd700e64008562da951cc40250b6a8ac0e1b1b),
(0x71c1c70e381f83f0fc7070e000000,0x40c520c414a0ef7358b5005420fc0180c417b586291cb5250700a901d86301882e5a9283b58f3148015183b04603105ac798a472d4941c02a307218c0620b58f3148b539283805440e411818a47b9ac5a8620a50700a841c0e307b583105cb518a44a0e015201f6060e5a8620b58f4a0e629002a303e40c1ca4b507188262918b78054c06c0383507525c6290620b16f00a940c8070729262918b7b507188201530182c60d41c620b16f525c629002a503048c1a8398a462de3105497005500608383dac3148941c620b96a00a900c0ef072d4941cc520c416b1e01518181ce0d63c620b96a3148941c02a301ec0c1ac78c415a9c62912838054403c818292e6a0e3104c52316f00a94058070525e83b8c56906c1056015500924e052312872d4f399a310402a701248c16a7a50e29183104e668054e024838250e5a9e3104a461ccd00a9c04827062dea4b862098a46a0e015400901e0c5bcc523507525c310402a8010c8c18b798a472923105a838054c021878316f1882d41cc52292e00a94043070525c62918b7b507188201528082c60b53c6209ccd4a1c523002a701049c18b798a4525c3105a838054a020878358f3148941c620b96a00a8c040ef06b1e62912838c415a9c01510081ce0f734c520c4162d4941c02a100fc0c0c523dac1882941dcb50054800f878250772d43104c52358f00a8c01f0703148e525a83b16f1882015300364603105a83a92e62de629002a500648c0c5235071882c5bd4970055000c13818a46b1e3105283b96a00a8c00f0f03148d63c620a5075a9c0151001e0e06291497350762de310402a5002c8c0c52316f525cd41c62080550004b180c415a9e9438e66948c00a9c0092703148c5bc620b9496a0e01530010de031058b798a46a0ea4b802a500219c0c52316f1882a4b9a838054a004178316a7b9a62912838c4100a840071f04a0e6291ed6396a188201520006fe06291283b96a6b1e310402a3000cfc128398a46b1ee5a862080546000bf825073148d63d6a70c4100a880013f07b9ac5a928398a4188201508001fc6400340c4065ea1211870cd00940f7e0cc112a1e406718d00880780a80b80d80e805804802801800ca4018e170daa120e04902c1ad42104035a4882a8eb5018579dc8234803346279dc5094803206d138e1201a6105e3728a7029220b06b6a1a053ca4619677280d620ef4b88b6808f5a8cc285cb501813bd2e6a04100dc63950d239a0788ca2ac2429006385e3734483812e605626a9cd03d0c22ca75148032de17094d5a80c09dc96910a031a943c2e59dcd03c246196a2b9a079d466148b7340f0916651ca8381251a84b2056a030496a1c139c0950c4c22d0141c09205635344d03d462b02b711cd03cea2b0815b40f23166395ca331b1e),
(0xf00000f1860783c00cc661e3cc6000,0x20f7358b525073148310402b304033c1ee6b16a4a0e6290620805640780183dcd62d4941cc520c4100ab0050cef38c6805a26005206af48e48268062032f28022012072d38e58f08a61f06c7067802c03c01c04c00c0066281ee386026a1620820d2186c290607ac4a825811040f60cb032c88381c62aa097b483030414c14f5882b2906d799800880f6987022ca1009a4199857acc569c4173d0b014067b8e2485a8031c0b),
(0x6300fc038000383801c0e70e073b80,0x83dcd62d4941c833082500ac400526f70f58808660d08668f20d39f06f08d20c68f48378a3884803c04c02c02401400c006a0312522de839949600a65bcf0210a67b00e4c1aa41d601898d4c02208d6d03d1071c862b1e06aa0e480236bc472216e011707),
(0x7c0053301980780c3c1801e3cc6000,0x41ee6b16a4a0e6290620805700806783dcd62d4941cc520c4100adc07c0307b9ac5a928398a41882015a00299dee1cf00248d0065250c900954b16100c58a10d00d40a52c00b5a916d04b005803807801800c0b2b029428e668921041461956462c09399b0520a6281eb11e08484400ac832a4cf500ab3292811d810254262c861b426281ec4060259c4103d44340a9198a058827821e9029246344e0ac6c02d0a699c549c41494835bcca0140b3882c7a12603190e),
(0x1fc07f1f81f83f003c1e1e0000000,0x107b9ac5a928398a41882015b00e07e0f7358b525073148310402b50007f80e80881afc19c200b00d01101301701901d00700500300188030b1677188d1100331db0584a22046c5960603441180c5621a4390620940d3b166021005),
(0xf0000c719c01f83f31d8e70e000000,0x20f7358b525073148310402b90403f80681e80ca960da3ce0c835c7c1a9e00f01301700b00900500300180857b92230d6a525c02998f5c084019e50a8697084178cc43c100284437b405398883a1a01898f5c026291ee50d2180001788e32b4c440086285ee12923011209),
(0xb30100719c01f83f31d8e70e000000,0x83dcd62d4941cc520c4100aec10ce307b9ac5a928398a41882015d0201fc0340f40640a58d14b3e0dc71af1c40ce06400780980b805804802801800c620820d2a08f3a92e018ac7ae043148f081434b8431040531ded810850192a0c06f700a622922585ee315e45246e0c00f310a312a090046209cc56910f010af019237082a02140a),
(0x50cc30f1861f83c0000001e3cc6000,0x83dcd62d4941cc520c4100af8050cf07b9ac5a928398a41882015e00199dec1cf16e00b40d40a4c10064cb1410024c9045145049005807803809801800cc5034e80c16a70820590658192c41cc0829cf695232081052dec0a4c5009cd540275882959066615402812d3984e0a9053004a4b60b404412ad23311aa018a76a4281394002150a),
(0x7c07301b9a5e043230180630001b0,0x83dcd62d4941c413148300afc004d707b9ac5a928388262906015e8001ac0c5ab0ee18d0025ac16a1c11eb3e0dc816910700644e1091e114f0c30450c1085003805801800ca64c00808c475a920398ad131612980a4245009d62081462bd2c19c41380a67259050027114ce53069105456020933ce62802a490e358864021ed340ab700226192f538a7498a75010182c420b1403bcd072407495823390a098a0524eb10d01021a0e),
(0x22508704e03000d34b0265030341b0,0x41ee6b16a4a0e6290620805920ec0183dcd62d4941cc520c4100b201c80f07b9ac5a928398a41882016383804e0d73d8b50d0531c8910402c104243c1ed7316a314e9410620805820450783dcd62d4941cc520c4100b040484f07b9ac5a928398a41882016000169cef00740848d00540a40b40f40d40e40252f0cd1a11c81090c51a33e0d271a518404d0cf0e61c106e1e104f16a04c181001800c0b68dee2a4ca209402b9a7821e1581cd48d467a0802392d7a0c30ac41534e5731e80100d339e548c2b681ee32c430a8820a9c543d8d381c07b52b10c2a2082a040af638e8735e082c23128805bcce69c69510807352b1182f181cd78d61489441054f29dcc6a004024ce59dac78c0b6bc640a44e3082a3940f641a8072212),
(0x615188c081b0004f6c0988680f5800,0x83dcd62d4941cc520c4100b280613307b9ac5a928398a41882016300b0260f7358b525073148310402c50124cc1ee6b16a4a0e6290620805880120783dcd62d4941cc520c4100b0c0213f07b9ac5a928398a41882016100127c6a0cf00a4680cd00740340440d5a60024a700c54b16d18612c1033e0cee1811e80a308f1c510404c10f1aa049121001800c0451c225b1af1808a1844b635e738c0d1119028543031a239945090225020f1a4e470d80215a1808e8034a838d643298060c85688c13a00760c412a9a921c6c13410504a40804a60de77248400d8a135e8384603b16d0a08a2b0603a1a280485201830890a6a4e4028620a18d79ce01b1426b8a40906c004485360718184385aa4144c00ce8688c12142251c807320f18c0c3902d51502062116),
(0x185087048e3000c848d80460cc19b0,0x20f620e35b92a698a4104025400a03b943d235424830601e9c625e012b88018b861560d839e34c18a2463500dc2187c1bd02c639024a1da18e39211c11e0983020030018c8062909815c7088096b8d063d644018a1be07714832a120838ec50820339ac825eb1040f5b990325a1025c678dab60841335208396c788295bc066c18e2018e3a12a794610256f119a5638227a5a062e067040f718485b5894100750df0638af030e2311a848441335207ba0c5802f718445a58d012311),
(0x191087048e30009848d80460cc19b0,0x107b9ac5a928398a418820166024985e51250871c312b04e00c50c1240aa00f4ed0ec06b1c41a806c1af1c93e0cc51231e41c80e61671ee0a90af04c181001800c41335208396c784064b56c73ce2088096b8d063d6103dc61216d62441019cd6412f588266a40f7418b2200550df0638ef03082495c8304414ade03360c710054a06c73cea291830212a83ce10256f30dae608414b8c07b60c5840f3384c5952d01210e)]

set_option maxRecDepth 9999 in
private def d16_10 : Ds := [
(0x2114870489b000d34b1805820361a0,0x20f7358b525073148310402de07280c1ee6b16a4a0e6290620805ba0c50583dcd62d4941cc520c4100b701840b073dac5a92838c24308a01690214960e7b58b525071848611402d104112c1ee6b16a4a0e6290620805a40450783dcd62d4941cc520c4100b440840f07b9ac5a928398a41882016800c6060f7358b525073148310402ce012c0c1ee6b16a4a0e629062080596005a701501d23c48408c00533c0210090297a043013c03903d5a87883b4494708610398720230794f8319c4b86a04880a479843c7a46201b852c18400302dcd48d467848b201cd78d0932848516017b00e3808d718684bceb2880a605f0424ef03944588c84b4806b8c3425ec5a8087144d4bce102daf1994971c82021c56292f385ee0288b141096b80f6a4881a84b02de6734a34a8822810c0be0a49c0b73c641194969009339656b1e312145081ec838e5031e1419493888048deb0b58e3380f511621a12d0a2714),
(0x2214870489b000d34b1805030361a0,0x20f7358b525073148310402e606202c1ee6b16a4a0e6290620805ca0c205839ed62d493a0612184500b8014903073dac5a92740c24308a016d8212960e7b58b524e81848611402da04112c1cf6b16a49d03090c22805b2080e183dcd62d4941cc520c4100b800ca0307b9ac5a928398a41882016d81141e0f7358b525073148310402da02103c1ee6b16a4a0e6290620805b20410b83dcd62d4941cc520c4100b6006303073dac5a92740c24308a016b80c4260f7358b525073148310402d701860c1ee6b16a4a0e6290620805ac0258183dcd588ec3290908ca40095003823073dac5a92740c24308a016a0049860f7358b525073148310402d500913c1ee6b16a4a0e6290620805a80120b83dcd62d4941cc520c4100b4c0234f073dac5a92740c24308a016780442e0f7358b525073148310402cf00870c1ee6b16a4a0e62906208059a005a74b04380290217945a401d00501500979c03d03173c4884840257205a80397b878861023070431440cf833344bc12469c7083984946a04b80a452c1840032880c51d300bd020818a4260571c45029817c0e940440530ae8212702dcf19046525ac02462099042b8410218574149380864b56c7146f581c37b4264a88079944595c74b4801b8c943dac5900978cc26b98b581ed490e3519c2029272b98f4048048deb0b58e304402a149831c7581cd4914643c6b03da93286e29080325af638675b803511617a12d162914),
(0x255098c4a630004f6c0068680f5800,0x20f7358b525073148310402ea01821c1ee6b16a4a0e6290620805d20300783dcd62d4941cc520c4100ba00581307b9ac5a928398a41882017380903e0f7358b525073148310402e400823c1ee6b16a4a0e6290620805c600e0983dcd62d4941cc520c4100b880192307b9ac5a928398a418820170802a460f7358b525073148310402df0024f80e814a9a006a48018808ad2004b4a11e14621a25638a20615a3420ca7c19dc3d028630c14e09a15c2d40983020030019c0a2082b625c37b5c082c28128c20a9a41b98f3804103147690ce18d8021521808e800c874254512d8c010e8484a230ce36092082825201ae79562405460098921d6a6846f6ba0058901518a059869731a74082a78c8e634e06006742426110ac180e848a012140d7b90b1142a3082a70cef6348020d801050a4c0e20a8e40399078c6061c812a92810c0c21c29520a2092015),
(0x215494c4a1b0007363060e600c41a0,0x106b9ec5a86839844494201788241160960dc43bd0a0956d11802ed02601c12c1b8877a1412ada23005dc0446780d89710ed428225bca600bc40840f04b06e21de8504ab688c017801050e0960dc43bd0a0956d11802ef02092c12c1b8877a1412ada23005e20402b83dcd62d4941cc520c4100bc4060c307b9ac5a928398a41882017800450e0f7358b525073148310402ef00892c1ee6b16a4a0e6290620805dc010e783dcd62d4941cc520c4100bb4021a304b06e21de8504ab688c017580320e0f7358b525073148310402ec00273c1ee6b16a4a0e6290620805d6004d102972c0150053a828c00901901d03143023c79833c330698484788620f835a82b408c1947046187a439043851c1b452c1840032980e6055069c41014436392a41cc07094579d0d09c0c2844351126329c5009a783c220194c3b92f284020b1454192e3980e2a84d3a1e1385822812a80cc5004ee331a312822381454b990318aa01c4d63a01381820952a20cc0538a6134eb784c0514e2731af09c2c2804354126519c2015e7834205384533ceb684c07298269de509406530ee1b4410f2214),
(0x460d4434181a1b3023018e030c61b0,0x83dcd62d4941cc520c4100be004d0f07b9ac5a928390662882017b80903e0f7358b52507104c520c02f601205c1ee6b16a4a0e4188262805ea0106383dcd62d4941cc520c4100bd000dcf07b9ac5a928398a4188201798010ae0f7358b525073148310402f20015491e012b9400ebc6014a5c00480c81a9de11a3463d62ce21218208a7c1a9c39035430a3d42020901982c200700b003001892069941820a729941700ec13d2532810709814bc20134ca1a505394ca801c16092f52407314626b8200b5223a0c35a8416a4e041a0b518a05082f4b987104e56820932d46280ea4bc4c7040149d0232d456840d3892b28d0a105a74816582145518e04bc3070841480c5429b038022494ed52166072011),
(0x25408b0436300073630468600061b0,0x41cf6b16a424c7290620805f608449839ed62d48498e520c4100be81009707b9ac5a928398a41882017d8112260f7358b525073148310402fa02045c1ee6b16a4a0e6290620805f2004c932801d0394ac6942a83a813c41471c6045a8684f834b479843c32013070430c4b87842a478c23c00e006003501c7689651bc2c01824195c241d4113ce668dc503dc0589a38102a02dee4114969861500ef716066884053ca1731a731ccc0144450e0120d2838166839820a9e73346e28022514e06b20e30c883240f3c16c051d0c),
(0xe0602600e0380047260700e6073b80,0x107b9ac5a928398a418820181021a3e0f7358b525073148208c030103809c1ee6b16a4a0e6290620806000700f83d8d719474256520c4100bf80841f07b58e31d4b4a0a41882017f00903e0f7358b525073148310402fe008478129562da2de01881c81e80e81a814a1e1cc3c20de21c30e2d2006b547c1adc39229630221825034219a19e3820dc009005003001900e62d0133525201ac59828728a11006a3ba0d4bc80599c8531a9288235012d7c1c70118e3202b69ca3088e0531306bc620a4e072a0c7808c6a0a2585c6062309),
(0x60558230e03800532b05826b1041a0,0x10635cf194261214459d20184031a060c6b9e3284c24288b3a4030906248c18d73c65098485116748060808685831af718411950a22ce900c0c1082b0635cf194261214459d201830209160c6b9e3284c24288b3a403030404ac1ac73c650984b3910a480608046a18358f71841195672214900c0c0886306b1cf1942612ce4429201830108a60d639e3284c259c88524030302058c1ee6b16a4a0e6290620806120303583dcd62d4941cc520c4100c200604f07b98d41d2b518a41882018300b00e0e7b1a83a56a18886284030301218c1ee635074ad46290620806080242783dcc6a0e95a8c520c4100c0c0482b07b9ac5a928398a41882018300460e0e7b58b5250718886284030300858c1ee6b16a4a0e629062080608010a783dcd62d4941cc520c4100c0c0212b0635cf194261214459d2017e00380e0c6b9e3284c24288b3a402fd00581c1ee6b16a4a0e6290620805fe006a7831af718411950a22ce900bf00070707b9ac5a928398a41882017e80092e0e7b58b525071888628402fc00123c1ee6b16a4a0e6290620805f80022b50461012471023c2340150210350053846904ac02d0290250397902a400901d03d03178842413c3a070c4306a8f833042b808c1944840a45b479861c5a452c1b85341840033010b60d2d7848e0116750d282bca1031226c06a3a920704ef82c45181686992c7048501d4c139a9204e95020f0a0a27342c480483acca09440835233a98a008af3b5c122446194204b5ee204a069c438312a401cf190e64b165028ed13989204c05a1a34b1e12006d62c85405c6094408314349da30216c325ae090e9009cf0c0a85180c6a082585e37010b3a46a215e0088a6628693b4e95020e0a0457a8022bd2d705675240f09dd0594460358b2090178d80198a14088768402299a71a54c0940d4a99019c4072d0a48ce42bd203a90f0aca27140a3b42e624621b2e20),
(0x60718230e03800532b05826b1001b0,0x107b9ac5a928398a41882018502011e0f7358b5250731483104030702114c1ee6b16a4a0e62906208060a0022b79801533c00961c0393b070c2385a46ac4842a41244acf8342453462030471428c2145a81185b400e00600308147689ec498ae0256543c8a38c46194204b5ee2340c32d01208e3500a71046f7352903ceb70861521404bca2735670b00331428110ed1900b635d0414c74bc020a0ae8292073caa5850339c097944e62141104ea601ed498a9780eb70a01520830350b2c18e3380b42923390af088a75018f8352903d470b8ab40949789c08142b3a40f3a82e2a162031d14),
(0xe0300230e03800532b05826b1061b0,0x107b9ac5a928398a418820189021a9e0f7358b5250731483104031104023c1ee6b16a4a0e6290620806200702183dcc6a0e95a8c520c4100c3c0c84307b9ac5a928398a4188201878142860f7358b5250731483104030e02350c1ee6b16a4a0e62906208061a0304783dcd62d4941cc520c4100c300604f07b98d41d2b518a41882018580909e0f7358b5250731483104030b0085381881a81e812ad211c38a00eb0a01480a89234a3942dc242004a0e2de38e29630235415c7c1b9219e2123562183d034239a08c1820070030018c0c434c75b824181ae33148584830198b405cd79145008e96c02e78c0e5b10a334e40944750189835e3030ce209616a025128076a60c7818d33861408a40a2609),
(0x898181c0e0380053230582631301b0,0x107b9ac5a928398a41882018a02c0e60f7358b525073148310403130581380891601a81ea5e01889c00a8049ca3421d024a1942da25634c19830214628a7c1ade3c221830e21235409809a10a09e0070030018c0f62d0533524088a08258e79d430358b3150f51022015c77a9ac48c8062d0d815e600d88690eb315e32356c03d102982229c0963a0f50c0c79885585a8022309),
(0x18600ac50c2c00607800e061c33980,0x1543d009e1da34c01e95601cb4639a39230e2c81980cc30a7c1b9821e3dc39638e0d02ca3d21061161180030019cc02b52c811e81046b7814e831a11396c034707a8411bd6063a0a69cc0490af83588681ee1852b398420b94d030707ac017358258d2a79d20690ce83ca8781a37050c31c4110dac02dd053c011ad82439af50403634447296f001e0d),
(0xe00c13010626003c3c198060c319b0,0x83dac7256a3148341c4100c601130307b5cc5a548390662882018c0210660f7358b5250731483104031804130c1ee6b16a4a0e62906208062e081f983d8e6a92b20d073144100c540833307b98d52d24198a83882018a8087860f7358b525073148310403150083c81e89c008812bd200c81081cb4a01881ab0629e3862ce7c1ad435c3d630a39834e28619a24a38e21c00b00700f0030019d0073c6d82ca4081cb628e968c410356c49d4e288a6035e76412340c8063cae828e620c0e31d90515010258b119c56a8015a9ae7b1271002c5344458dc919008315d03b1e7401a432e0e79420629a91adc51002e5b0474a1aa07200d),
(0x2b180710c2c00787800e061c33980,0x20c235e351907495cb104031906500c1847b5432b8e9321620806320c4218308f6a86571d2642c4100c681854307b9ac5a928398a41882019002c21e0f7358b5250731483104031f05841c1ee6b16a4a0e62906208063c0b0818350c78d6621ca97284100c701450306a1ec58d2e394c45082018e0242860d431e3598872a5ca104031602580c1a87b1634b8e53114208062c0443183dcd62d4941cc520c4100c74087e3062dee40d2a29c866882012a01011e0f7358b5250731483104031c01860c1a863c6b310e54b94208063202b0183dcc6a96521cc940c4100c680478307b98d52ca4399281882018c8085260d43d8b1a5c72988a104031900a18c1ee6b16a4a0e629062080634010f183dcd62d4941cc520c4100c64020b307a9cc6a0e62912b1882012a00085e0f7358b52507314831040316000acc1ea6390d4aca4398620804a8001270112a002102951001902d61422400d0151300397a46980254bc01d03549003d0316a079c6101983385a471869c514618f8320c7946bc7286a46347b061c5b842c7b41a07b873c0060030058a6888b28de10314d1956f308206b1633a9e81040d5b06953cc2005af188ea4b1610296c1b9af208207b16a38dae1040d1bc465218b49cc08390f690a74a010719ed214c7020a46c12c71cc02a50c811ae39520819cc7a08100d6c521ed2082063c622acea6840b5346e63d020816f189cc4a9a103d6c5246d288201b16223cca6802c6a84659c6f005837b48b51c49381c833e056900153c622b5cc5802b6a849621e3163118),
(0x185006c50e26010870046460d019b0,0x73422813c6a42b84b40310397301a45106987a063c03d58c6245b842c720f836143305947b87903bc72431c7281981ac1b0006003081cc589267b541119eb031d053441729e059a0d60ca4040ec5a928089cd501e6831600998b13dc46a822329e05ba0d6040e5b04d321ea4a00f191d0694ed03dc60a56838841731a051a0b7a80c18825591c600230c),
(0x9240063509a60103700585831061b0,0x107b9ac5a928398a41882018d82511c0f40c5a800252e1ca1860ef1a616a14f1cd18e12c1660c13e0dea1671e90ab1451af04604a003801800c417a8e8614c900c803396c83d4d104e57820c419220b0c9028f02bc417a54c39606000253b04b7a149105257810a81d841a96f339b0600227a9203160760c0662c8f705aa011c0a),
(0x24c066057020618043006264c361b0,0xaa0ae16314812d1e70a910f1ea3e0dc816618e16518704c1cf08b08e003801800c833a5e033a0b40c807990d83927088ab7014f831a32250d719e7801c06bd2312025210684bc066c0ee191ed4016981dc1115cb031f05348343cc772e090006f6a08b484ee00160a),
(0x2530a83521a181434c100e000c61b0,0x3dc1dc00c99611a11410e00888a2462021ca3502967c1a4209e28e3d425a09011200700b0030018c806a9098398b1040f4995041ca62bdc10412b134c5024416c1cf398a07092f834276b80b31470225e3200e853a095b0a033ce26a969094c079c4d83921190095b5903a1c2081ec51a053a127030c52086e09c014a98621443001a0d),
(0x4c6149840394c2071810ec07df0000,0x41ee6b16a4a0e6290620806500253183dcd62d4941cc52082300c98020a707b9ac5a928290e61882019280407e0f7358b52507310620940324002a1c1ee6b16a4a0e6290620806460053f83dcd62d4941cc41882500c88000e707b9ac5a928398a41882019080015c0840d40a4055c61aa0ed0ee0035a616818b0a116c12414912c3e0cab0641811c916f06c164006804802801800c802a8416a126184401a90f2b8c410464731062bc0110d480408e7944118085629f04148052da280509010aa5b4261a1231058a2bc8e400042a12d1984a59480425a28054b2a880189286c0252010a0b46b488620a1407920e294805202d1a562071e0e)]

set_option maxRecDepth 9999 in
private def d16_11 : Ds := [
(0x22c0154407b8003c30d0618a031800,0x20f7358b525073148310403270400f804bda20a14834c3983c600681e80898638c1d21902963c81de1d839411c7c19120880cc15a0d434e35c35e0860c20030018149799a470cab5bc0e4b45009d4a481a333e0b2144161dc01ae04400ef5b029434625240d219f058caf024e41b44b50441638e022e0343c0a70c8d12d217ac07534500b929501e62360b28c4161c8043e0e1840763c482156301210d),
(0x1541c0c078181a033c140060cc61b0,0x825cd5b14f3a0a620c4100cb01821307b9ac5a928398a418820196010a260f7358b5250731483104032b020c4c1ee6b16a4a0e6288241806540380349c4b879822878478c32c7a071c48c7b0f834ac2a47205b41142b07b822423c00e006003280ce589093b0220b9e5041aa499805b5042bc2718c087ac8e6a8ec41c05231d030d69029a7189617100b634e43242818c8c69d6f4c100105cf480cd815441ad0d01df04b0e043964324ac18c8d7ac0a4412c105c9780ad819441b0ed021307ac836ade04a20a60c0d4b08a385eb041810),
(0x53013c00079e630c00c0660c0f7800,0x20f7358b5250731483104032e0610cc1ee6b16a4a0e62906208065a0c01f83dcd62d4941cc520c4100ca40130ef60470b7005ac68052678b28022012f08e28649f0607ab38e18858f4827802c03c01c04c00c00611016f722072306403d0a0c1c7494c06b98a825eb20c2f3a44a720041810a48a0179c602204152d2f3882070c8b8310f1040b221d060ce0731e20948658c60221c251d2f080225bdc72a08c031a0b),
(0x54c10f01018798c3331980000c61b0,0x106adec7254838824198a019803101e0d5bd8e4a90710483314032f02303c1ee6b16a4a0e62906208066002a6183dcd62d4941cc520c4100cbc01cc205a04ac78052b18f50012a78458c68d4806a032908a58b28271f06e18658e0802c01c03c00c0061100a83a60a798a03342848d6238c0f229c75a02c20c0d731103bd61101e63aa0e2a0a0325075894d088207a547820ce4816a3158273426281aa4a2070ac0b635492186e28820424af81d467018f4a8821ac2b025ae6188550cc5029075892d0a80e4882c32de5041a0f),
(0x4cc1f00007819833301801e3cc6000,0x83dcd62d4941cc520c4100ccc1803f073da62a9283b162090601990078660f7358b5250731483104033200333c1ee6b16a4a0e6290620806620061f53403903d23078400933801143c50402903101931c23861c324f8352c71c70c51462401601e02600e02e00600362c0f510f042466281a251e080a46023d2c09dca5906053162805e90880a2987023921101c4196064bc2011483724cf50c805882f531c9041e08),
(0x5701cc0007981a033301860c0f7800,0x107b9ac5a928398a41882019b8120660c5a9ee6a4413148341c0336011c3c18b53dcd488262906838066a0238383dcd62d4941cc520c4100cd800f0f07b9ac5a928398a41882019a801a1e0f7358b52507314831040334001c3a5c35429a24e004812a02010a4a19230a1167c1ac625619e38611c3d824221200b00700f003001ac0d620e61952419020821ec708e11012f71e08229206a907308ab09d001b161809a43140a5b5f07312208d2f7214720041038834c14879d00235628052c41d64481821b4283812412e0d18460221c261d6f09c084b1622846d061a0d),
(0x2a80950419a060f017158060c001b0,0xf58e08a60f70a48d40928f28f08a30850828e40730748d38b19f06508518a6842843027045827801c00c0064181e82ba0b31c414a9e063a05590682b4067c1c7191ae3816683d01128c9038b05b0224bd402ba0c58c0e7a0813accd001d07),
(0x80cd3c0007867bc30301860c0c6000,0x83dcd62d4941cc520c4100ce414f0307b9ac5a928398a41882019c00199deb00f4ce00840d5e918f0025e300654c00a5a70493e0d0d0c1045141005807803809801800ce043d2a1b081698a0735818092b105008248619d48380441aa097852a034e82c0c178409130c7721455242d3150c38805301411320d7254969cc57850c020e97846a2344002190a),
(0x298055181a982c003018122895000,0x41ae7ad86424aa3902218068009483835cf62d0651d252044300d001144706bdcc59caa424c41046019f821a8e0e6bd6c320a93a881188034002a82c1cd7b16831d454902310068004a4583dae62ce5428c92086100cfc08e8b07b9ab625462a0e4188201a000c6260f7358b5250731483104034001434c1ee6b16a4a0e62906208067e021e983dcd5b12a3150720c4100cf402b0307b9ac5a928398a41882019e8029860f7358b5250731483104033a003f0bc800280480681a81c81e91a29e31a2c20108129cc24e00ab1c00e8149d800cac40982122c63561500d025c3ca0943960d87c1a8a3d20c404e38c1943d618631e05835c3da35e08200184c7289cb4308032408708b03ad4a381217a206615070186d5412c2990051ca2838690c3105),
(0x5a0055181a982c0030081e0875000,0x416e691e9518e82b06208068e0f101831cd79149414c758c4100d201d00305b9a47a5463a0ac188201a28354160b7348f4a8c741583104034406a80c16e691e9518e82b0620806860d405831cd79149414c758c4100d181900b05b9a47a5463a0ac1882019f02501e0f7358b5250731483104034803808c1ee6b16a4a0e62906208068e0685183dcd62d4941cc520c4100d180a02b07b9ac5a928398a4188201a28129560f7358b5250731483104034402528c1ee6b16a4a0e62906208068604a1582dcd23d2a31d0560c4100d0808e0b07b9ac5a928398a4188201a10119160f7358b5250731483104034102302c1ee6b16a4a0e62906208067c00a1783dcd62d4941cc520c4100cf000d4707b9ac5a928398a41882019d80181c6214600540640740840240f40c5cf00440a40e4095280671af1a50a11c904a00b5661870860e41a71ca1813e0de80a312518a12218d18e16916f10c02b1ea14f081000ca43b9a15bc4802c80119c3805a94980e3a970215030808f59e0c2890a038a6641e74bd80121c3805aa132d06),
(0x684154186281ac00c00038a0219b0,0x107b9ac5a928398a4188201a783c0060e7b1aa5a4a63a04120c034900525c1ee6b16a4a0e6290620806920068b01d02950c02502d13c03103579c01938c5bc12461c38458850423858c6ac224584620f8330c78869c3245105306984942b47287b853c304003035061058b29dc5181e95b207311c04184122d8a68c80624af82966100ed520ae7a428081a93ba06509cd0184b6410f0b1e03914d815c30a0077353051842029c7411af4846402d8f4c0ca2a0207244d818ea03260c),
(0x15414c058001e02c0cc46668c001b0,0x10695eb61d28519c4188201a58310660d2bd6c3a50a33883104034a0602cc1cf2b16a424e66906208069a0a119839e562d4849ccd20c4100d30140b307b9ac5a928398a4188201a68108e60f7358b5250731483104034c0203cc1ee6b16a4a0e629062080696020b983dcd62d4941cc520c4100d28040f2538e5003206a07af08042f50c78d18d38b50e29f06d78e48d58450e18c38d40468c7026002242847801c00c00630214621dc96bc41015ee5c1ac308206b9eb815860880f2b59072cc3228ee040a87a4644b9002bcc750820734ac83d6620ca7701aa81923238af025b051883538e97960800064734c90a8af081e0b),
(0x14c140c4181e02c00f018060c319b0,0x106a5eb629c8398a4188201a70316060e7a58b5350720cc51040351052c0c1cf4b16a6a0e4198a20806a00a19983dcd62d4941cc520c4100d4408f0307b9ac5a928398a4188201a8010f860f7358b5250731483104034e013c081c814bc200880c81abce34631c2427c1b8a34e20a01ebd80108963dc24a25a2d23c621e00b00700f0030019d001a9e6815cd0880f4b59072d474008a698654bd07038c57c14448c80334ec82de83a0097b4b070d462808e42e0c49d070194e2146f4b4077a54410d01061d09),
(0xe1004a01c030c1401800eb01c73b80,0x107b9ac5a928398a4104601a982304e0f6b98a599074948208c035202209c1ee6b16a4a0e6290411806a40281302d61c4b86ac2bc03d49000d6044300292a84bc6183202acf8349852468433471079033c7041b87841bc01200a00600321526701ed828e3088106bdc85b085325603aa0d7adea0086509208214cd4816e83ce208dcb5308d400854a8c072e0778c2242c0c541af032008),
(0xa6025418630183c080664eac00000,0x40a41b14b424e67b9a20806b20f041814836296849ccf7344100d581d08f02906c52d09399ee688201aa83a01e0520d8a5a12733dcd104035407023c1ae7b16a424e6190a20806b809049835cf62d4849cc32144100d6c1009f0735ec5a90749865208201ae0141460e6bd8b520e930ca4104035b0202bc1ee6b16a4a0e6290620806b80306183dcd62d4941cc520c4100d6c040cf07b9ac5a928398a4188201ac8041e60f7358b5250731483104035800603c1ee6b16a4a0e6290620806ac0047f83dcd62d4941cc520c4100d540087f07b9ac5a928398a4188201aa0001fd8e1830c500e40358608900640c40440f5050ed0054ac00d58f18410d12e1a516118d3e0c881c41a104a00258818504b0ec04d0ef0671c110e043061001800c22339a022e057980d2bc4c19dc1088cf6806b815c60388f1306868422314606aa0f2180e23c4c1a5a10f2a06),
(0x303cf0c1e60600c000c0660c0f7800,0x41ee6b16a4a0e6290620806b401e19835cf5258b104c520d0700d5c0303f07b9ac5a928398a4188201ab801e650e10118d00254500440858500a40c50f1a114714b3e0d0918118900580780980380b801800c8302d4914027631606906611521524808218f58ce30242722c4c5212a5820623c6c28444041876a06b180875242f13103200483b20b4840322d2a114286106b3882a4258003190a),
(0x1980553018e190c3c060182095000,0x41ee6b16a4a0e6290620806d20e301839ed62d4941ca620c2200da011807073dac5a928394c4184401b2820c0e0f7358b5250731483104036802602c1ee6b16a4a0e6290620806ca0430583dcd62d4941cc520c4100d880470307b9ac5a928398a4188201b0808a260f7358b5250731483104035d0030f80681a81ca02008814b5839201284809000281ea04010816bda31624e3d234828635008815e2ce2127c18ca38c2d42463843520562dc34e05039a05e3d62de0c2001b9e0625ab829043a001315301356a201c34be0c0894403c69741820a802705267ac64401c959da17984403d484b84c685007a567689c5088203912b821437b80d531104ac8a005e2495cb1908a03c41641c349d00114c9805ab082c0d),
(0x8a82151e032188c0001e60c055000,0x835cf62d462092540ce100d9c1221306b9ec5a8c4124a819c201b302220e0d73d8b51882495033840364040c5c1cd7b16a3104548d013806ce05111839af62d46208a91a02700d980910b0735ec5a8c411523404e01b20106560f7358b525073148310403670180cc1ee6b16a4a0e6290620806cc0280783dcd62d4941cc520c4100d900403f07b9ac5a928398a4188201b18044660f7358b5250731483104036000643c1af7316a28c29320871006bc0078183dcd62d4941cc520c4100d7c00b3f073dac5a928394c3204401af0011560f7358b5250731483104035e00215814ad4308004bd228c006adc38e2c43480028da1c600ebce010a4e2c231020400888611839e2903883441427c1b062ce0963d018420239028a35c05a25405e3d62de102001a0e070c8f8242241c0f20dd048824101a81ba06384263944e5a184008e05208b805c341c0f50dd048824101aa0ba0640c44039486c0c338c2078905835470f2e09),
(0x1501c0006198623030d061830f7800,0x107b9ac5a928398a4188201b603007d0b00d5ed1e80024044065c800e5ec00f4cc1ab1273e0d681e31c518d1c116908e1e10cf003805801800c227c0081ac8e608285b86c21de020c0b709b04bc262b9e7029904a083028414b9ab788205a0e3811cc0394f39868224a32016a686027a4a671de04b20a4140e30d476a12f011c0a),
(0x303ccf079800000030d861830f7800,0x83dae62d07524c51048300dac03c3307b9ac5a928398a4188201b580661e0f7358b5250731483104036a00c0f810bda3dc202004a9e014808a867c1b0e312096018a1630629600b00f013007017003001ad85040e9128c81046d59c8873004185cb4894d60083038415412b694c05a547821ec20c0c089504b96b00d8a484c22158b281075092608167618a150909031809),
(0x8541c00078181b0c3c140060cc61b0,0x83dcd62d4941cc520c4100de01828307b9ab629262a0e2090601bb8304660f7358b5250731483104037706023c1cf49caa6a186590620806e40854183dcd62d4941cc520c4100dc808a83073d272a9a861964188201b700e8060e7a4e55350c32c83104036d01c50c1ee6ad8a498a8388241806de0322183dcd62d4941cc520c4100dbc0550307b9ac5a928398a4188201b7008a860f7358b5250731483104036d00d5080a80e816818a161983d411000480888c2ce1d63823c638c3d030a15808a11824e7c1b563c23863cc15239031a09c11e0070030019060435ee81d4c70149308851bc2602caa121c77850061d44338af1940b3244c71da17814d40c4c0b8870310922dc568ca602d070c04e6082052dee824cd20c0941db0531c60216e2b04f38441024c56c14b72006638eb23ca320c0f3a1506b981101e532a0d72c83035c9641e750c047354809de90b2311)]

set_option maxRecDepth 9999 in
private def d16_12 : Ds := [
(0x541830260181b0c3c140060cc61b0,0x41ed72d8a498a8388241806e00c80783dcd62d4941cc520c4100dc016032012022d78f58e38f70f60228828d30e40638f30460b71f0625807a548f18f08730f4027846827047801c00c006f029ab10cc4705e0539841202d18820795aa839267810e32c821b02f019a86088158c0e5250311c2f20c8e79c0a6412862007598901bca41b8ef0259052041695e04ae0a30c0e2054869de9021e0b),
(0x50d80326018633030d001830f7800,0x83dcd62d4941cc520c4100dd81983307b9ac5a92839066288201ba8324260f7358b525073148310403740640cc1ee6b16a4a0e6290620806e60c41983dcd62d4941cc520c4100dc404cc264005a022032f68f28e18c78908d60648e40639f06808458240e48b70d0866847801c02c00c0065301cc42a0979c2202da43c189181ca79cc341125315cf3814c825041816a786026b88302d227c1cd098ae4bc076c10a20c09089d052da41b52f509c1800c57b5c062608514067a54c1a1ae051a0b),
(0x55180c2181e00c30cc4678a0001b0,0x107b9ac5a928398a4188201be8334060f7358b5250731483104037c06600c1ee6b16a4a0e6290620806f2010a70296900092a422801530c6b07141987286a479072c6841b4724214f837b838c4902907ac29c4b453853c114284006003580ca291e97306c010af08c4b698cc03c6b0c045201c7418497a8a1781864048e5b4420b8ef015b032164019237c18a2a9201a0eb811cd105cf2810c81cc6031e50adc4188417b5c061e06400222a0ec499ae03200c),
(0x1541830260181a0c3c140060cc61b0,0x825ae5b14f298e81048300dec1880f04b5cb629e531d02090601bd03040e0f7358b5250731483104037b0130cc1ee6b16a4a0e6290620806f4022291142207a800901102979849c4142a04ac7b069871c43c62c5b078448c6a473cf836947205b812c23022413823413c00e0060031900e6a9103bd241bdcd02130628414b5c02be0b50c8f6380d3c1480892b681c6828a1134c903d705148371de04b20a404096ac4a30dc5042208),
(0x34018032061182c003c1e66ccc6000,0x4a072012022e58032e78f1897004207ae18e28f08d39f06f68b48d6026887802c01c03c00c00641818e38a017a04102de66408d2a0e063c69835c43140b685d04bc474012f7320d1a907031492406e694c0688298296f280ca105cf4ada11016419a057b02013d8329ccb20c047ac2829d82001a0b),
(0x30c180320606030030d861830f7800,0xb70f48052e38042062a60032c08012858b2805a022f68870b18a7802c03c01c04c00c00695018e2360678d0703441340ab7a0e06b8a283d660880b69c7023d032018f52e017242202de76408d418a06a92881dcc3a00b314500b5c01918e508ab7a42012da71948f400e86b8a24bd6600180b),
(0x1d00f0016606600f0c160060cf7800,0x83dcd62d4941cc520c4100dfc1803e638d58f28478660858448850f18440012022c50a40e68a60e09f06938d70878e38d4827001c02c00c0064181ca4a04f3848303d2a70907090013bc694284e0880c20dea6b9220814d612037a464025070c04e518a05b90c835e73140b7b5103b9841814f09e09708c5021af5c0ec71061539023a5e020c0e488f04282801ca41ade6538411b5497b1c4001e1731a331045011c0f),
(0x2940f0010780783320198668cc6000,0x20f7358b525073148310403820600fc1ee6b16a4a0e6290620806fc0041f03903d6ac02d32843001150c0097187983340296185a8394f834ac5182283b87a451c7ac6bc00e0060030804a790ab338662a600131cd5042274004328af1882653869215e0190077b95058903201c209e0853c20129c431caf1906052162805e749805089b063d430114e12ca77848373ce812c3000c0453c474adc120c0a784f05b841009e419909538602290b0b04f380c96882c7154f021c10),
(0x23303cc1879983f000000060cf7800,0x41ee6b168398aa490620807100862783dcd62cc520d491050700e1c10c4707b9ac5a928398a4188201c282181e0f7358b52507314831040381008ccc1ee6b16a4a0e6290620807000061f7ac0110316040216340197b402933803d61c22c00963850413cf837a443012401601e00e0260060031040f62d5048dc6281e85360e3a441591c08258f1a405539e811cc11040b20df07258208dec5a9c9200a6035487c1c938c80520e2805891808a589093b021101e452e0e1a4830b1271216a02923020e230485051b0c),
(0x14ce0311e01e130301986680001b0,0x83dcd62d4941cc520c4100e180181707b9ac5a928398a4188201c200222e0f7358b5250731483104038300055bd03d8014bd43421ca2c6298008a863d61d83c62d43da1c23cc7c1a5e10e18208c31239a25c2c211631e007003001b00d4ac4853ce1500cb4888c79423201e53220b729ac0090b4c02f3882051d69819ac20dc5780ea820c20a54d619658008373ca042a073016c3bd01209a3031f09),
(0x2d00e0311e01e10c201601e3c31800,0x38e39200ea8a00c816b5e2c22ca3103c22de2967c189a35c19419609e00700b00300188205356480dec20c0f488d02a8232014f32601714a6020833b96a794c072d0480de73140f20d70429c2081241b60c7a84103d8d24069580647a4256b94220c0a718504bca078d6e2850221820130836a56f5140653c870adc300170d),
(0xd40bc011e01e33300018668c001b0,0x3c21d609a352004a90008a121100983d029828635c1142827c1bc61ca10e2501da3cc09e3d809411e007003001818d4ad01509e70880c2a5f06994c021aa4ac4f384a0339222346a08440731a58192f500cf4888c194241816a3ba0f2a083021cf540e65882053586815e93140e488901a82c025a6121e750483015ee3c14b3140a188c771121001e0d),
(0xd30b0c1780783c3000601800319b0,0x41ee6b16a4a0e629062080712007875087a06a44a042413013800938c21411c68433c73468c514628f833847b03b813c79421c12823400e0160060033140720d1072d4051d2b2218228c6402ce6641aa2a80749468608c400c8b3998e6a8a628168712033bd804b50223c6a09d0050825819c93140b511d079c611010d7a60a6388302d2c2c0ca6a40161d4223503011e0c),
(0x2940b0c161841b33001806080c61b0,0x61c52062c5183b07147986944847a47343b829c48cf8323478c61878413c11c22812423c00e006003105473160e424011390503d5031c640256f5418868446538093c1e5104ce515e78240322d8f01d30434222b9263be0a0040a398a372122001b08),
(0xab0140c4218980730cc9e1e00c6000,0x41ee6b16a4a0e629062080718055814b84bc0190095b032002101d01102943439462022831c38c69468c23441cf835383a821c33400e0160060031040c2986723dc3011ea485a272ca603d090c04e680ec5046e6a0441900f52c30131a5301e70a60d708a6024ee7c1a14106059d8f8342a0880f7189019cac028e41a04e5842201cc52406f704407b085818e3700e809589508ce020e62a84c485803a82472d02188272906e79980011d10),
(0xc330133481a7810f33d800000c6000,0x83dcd62d4941cc520c4100e28003cee60f58022a48042a70d50012648918228032d18829f0644823860846880863802c01c03c00c006209d2419985400c50ad2f428e202441041e430d8520c08609b072426281ed586023a841024642c0c861d006906582c2e314ef6ac4a0a001100c83a60f195070b4c522c62020ed2906b099c0011a0b),
(0xc40c0cc3062c60436c08006c0f7800,0x41ee6b16a4a0e6290620807160021f01d02949400948401161469c3a05b852c434f8372872c33c7b048c12400e01600600320c0a49de25a024180eb78a0152022029ac1c087728071a161789a43140e42d906bd210092a2356e38c60224e25b50a09060428e982c4f0880963870229a32012a1220b38483024ea5890f0840249c8e435431040938dd06a8820a8ee611a3800602254243967084024b1c32914d011710),
(0x8f0103c0e1b661330cc1860c0001b0,0x412d7314b798a20906838071e08883825ae6296f20c4141cc500e381011704b5cc52de4188262a0e01c801600e0f7358b524c541c83104039001a10c1ee6b16a49068398a208071e0062983dcd62d4941cc520c4100e380055307b9ac5a928398a4188201c68002ac0940f58e00240440658d0085aa3e0deb1251491e104f1030850471010c3087005803807801800d077400a090495a4072b84a60d013810122d2f128641b600595067a8a678c416a48c0106d04166395ea20c0b33d50395a5019e90b4e460907028495c08171d0a041c408d693a0095a824138641ac106a0c753ce87020a09049598af0304448e0141c0b4b8821a8220a40629de8830041a9ed414eb304027a58831dc5299e01048968d811240c339e7814c02bd22205a7614c07a58410da1100297b0e6438a62bc0113523830c5785802246d120e02b92410d41071a1a),
(0x83e0c077e001c0380fc7e0e1c00000,0x41cf6a0ea4b163104c520072c0a00f83dcd62d4941cc520c4100e580c0e307b9a83b1662906a105201ca80884e0f7358b525073148310403940103fc1cf6a92c598a209c8340072400a1383dcd62cc5524834082700e4c0112707b9a62b16a49068104e01c9000a4e0e7b4c562d07488241a8039100119c1ee6a0ec598a41a9220807220021703503903d6bc6b872400d7a4019021031304f8319042c60461c41031c1ac01e02602e01601200a00600362c0f4283011d25200c20a1a748ca4305076a44e020e073144815691046462da92bc0102c8f1a5a76082010d2f22cad60c41041e5611ab31480838480b4e5200c9704e26a062091a06196f2988500c4869e0131481681033b841188062bc8c834620acc57918d018a438c4e0a1a0091c10),
(0x263118c421a1804f0fc8666c000000,0x41ee6b16a4a0e62906208072e0007f5385a05b83a00093a853c6a8530019730234f8379c49462401138c3386bc21c71468c30c21400e0160060031040c7b890194e3201213320811483031a90c0454106149d86414403146f4b44b09006281e9686021ac412b86c31de400820230e6815c3104067b89019ca41804d2b201498c02896f1848d718a16b9e458c40011d0c),
(0xc0500c31818a7ab31316018c0c4000,0x83dcd62d4941cc520c4100e64100af07b9ac5a928398a4188201cc0000bc8f14e0cf00f4e81a61c41a41c60025eb0ce16c0441e608e0a13e0d2a10d1e40651c90461ca18f043061001800c417a08750cc90082f49947291006010d5196e3bca0399af2296e124413a50f2286080c8103d82324ab201e9105c3598e20bce6424a4500803a5ab1382f1882f019442a608105ea2250331c04180ee586024b4a6029ac0c048710e30044d7ae09328051059073d0448c020adee81c043a5a37b841598056090e7b42a021e12),
(0x61c60714fab389858030c06180000,0x20f7358b5250731483104039a0002fb5831a35200a80ebd63d425c38c3dc2503887c195e2960069dc3c83cc1c20c81420cc00d0090050030018c41328a921d0008860290ea5c1031048b3a0c5480c7025ed1406b71480539828050f184480292482ca5201480bc6c708620ac0951a08394804282e1b1e2011c09),
(0x381d6380e38fc1c070000000073b80,0x41ee6b16a4a0e62906208073a0c38183dcd62d462a4834082700e700092707b9ac4a06209ccb291401cd800e4dcc1ed00b5610034671240094064ca16406a1210c700780880a805804802801800ca67820442ce969d0900c460960e314808350b3bd4310410621677282019dc25a54c408610212c3ae0e4a0e4189e12b806280884b60b79c620a92861d6e02507098ae209e003160a)]

set_option maxRecDepth 9999 in
private def d16_13 : Ds := [
(0xe02840521826030014d5826b0360a0,0x416e6b1e4120e62a86908074e0760183dcd62d2a3a0a61048300ea00e82307b9ac5a928398a4188201d401c8160f7358b525073148310403a70380ac1ed6396950467408a430074c0651183dac72d49185072184500e980c50b07b58e5a9230a0e4308a01d28186060f6b98b4a8e808c4521803a602a28c1ed7316a4a0e3090c228074c0522583dae62d4941c612184500e940a0c307b1cd5a54530462391001d20115460f639ab524c51848811c03a402152c1ee6b16951d053082418074c0341983dcd62d4941cc520c4100e980640f07b9ac5a928398a4188201d280c02e0f731ab4a8a63a04120c03a40128cc1ee6356a498a8390620807480228783dcd62d2a3a0a61048300e90028b307b9ac5a928398a4188201d200489e0f7358b4a8e82984120c039e002acc1ee6b16a4a0e62906208073c002a73380290110090310250350396846a029811060c41cf837a422c71453c3b80b06187205881b04a81b44bc184003031a149cce41449035c1110aa61c406b0e92146e0b40e3b1280914268181708675112a021a61a58e7918e0248a2c0466b1c050926810ad031aa12465205ce6804a21e0943180719aa28c492300e2b52609142031cd2a5412184203587090ae5a5cc01122341456a40e61caa0b5e21018d2848772d2d0390c51c62491a06284919c817300d0b92428d42481ac3854573c49031a50a8ee78840730e5205ab4a40d61c4a28dc1151e18),
(0x302980521806030014d5826b0360a0,0x8316d7b861208c5428e900e8418c0305b1cf694c2204693a9001d18315060b639ed314821854849c03a306150c18b6bdc3090462a1474807440c18182d8e7b4c5208615212700e84180c306356e790430a92831ca01d10298060b731af110a63a12150c03a305284c16e635e4118a83a8690807460a283831ab73c8218549418e500e841430305b98d790462a0ea1a4201d082802e0b731af110a63a12150c03a0042a4c16e635e4118a83a869080740082a38358f72d4918482320a700e840930306b1ee5a54118885399001d18125460d63dcb52461208c829c03a302452c1ac7b96a48c2411905380744048618396f6b107314821a82900e840902b072ded61d053088148d401d00115460e5bdac41cc52086a0a403a002152c1af62dc30a9283988510074203601839eb634a63a12a0886400e8c06833073d6c698a83a923204401d180c81e0e7ad8d315075246408803a10180ac1af62dc30a928398851007440300b839eb634a63a12a0886400e8004a33073d6c698a83a923204401d0008a1e0f6b96c41d491848611403a100c30c1ee6b16951d05308241807460185983dcd62d4941cc520c4100e8c0304f07b9ac5a928398a4188201d10060560f7358b525073148310403a100c05c1af62dc11a5474144620074001459835ec5b86152507310a200e800244f07b9ac5a547414c2090601d00025660f7358b525073148310403a000453c1ee6b16951d053082418073e0055983dcd62d4941cc520c4100e7c0054e00a03201201a02202a03a04204a05205a06206a07a072d78b60e58f70c50e20f30d40e48220410b40159f06270468f18f28c68660378d38e50530358560578308006f01988515ab70d007b4ca3902e1808b70cc251d88481ee09d42334a2025872a96d704e07b4a94086e0840561d266ade2501ee1a1242b4c2025872916d7050072d4638c4f214015a4e3731e2252c0b),
(0x3060c2561186030014d5826b1021a0,0x107b5cc5a5474048510cc01d80301160f7358b525073148310403b005005c1ed7316951d012144330075c0804b83dcd62d4941cc520c4100eb81008f07b9ac5a928398a4188201d58180c40940a40d40740840e40f5e302f1e20850e80c218910b3e0dc404e1a30ad14c0a41e616706d12a06f12c061000c2201d8b7c1262a90022d8d338e330c0a5b1f04048d005c611c89795a053cae41c644b40e23d4719528380457b96d0a12e680ea4160923d00191ed5b8c75280d79069339881002b49cce63ca9008af731a151dc06bca95090438c0852ccf6342410127605eb718a20816939a0c794c30310a0c16f2340e791071a4aa3006f5b1424102d70147492082bc0332d480b58f2004729829639eb18148619eb6848200587499cb794c01bd8b509040a80323dac71928051e1a),
(0xd4145015027030003106180d361b0,0x6a433c43c5303b44143a072449870c5842ac68460cf837b051c3286bc12c23013423800e006003191e660169835c1130af02970734834b5c03be06604487140f6416a191ed30187839611150c02dd06a864325607360f38c0d5a48f30587001a08),
(0xa6022c21624c3001010ec01c33980,0x107b9ac5a928398a4188201d603c01e0c6b9ea59d093148310403a906403c1cf6356a48ce5311020807540900f83dcd62d4941cc520c4100ea80c20f07b9ac5a928398a4188201d480d01cad00d54c1a80cf16700e5e90025c900c4cc12400f5af16618706c1ed0ae14d16f1e31cb3e0d451cc0ca1e610e12f1491610eb0ec0ed04a141001800ce9019cf2c08d61d202bda68118e49c05638d023da113d6d00d106382012d48791cd1840d6214e1bca2089c8781a3831600b14e10d067b527019ac2c08e7882353c086c16c05280a),
(0x610423121624c3001210ec01823180,0x107b9ac5a928398a4188201d883247603724e8331ed0a84b21403af0648cc1ee6b16a4a0e62906208075e0c90d80dc74a0cc5b54113c8500eb410a4305b9ac784e8498a4189401d68211260f731ab524672988810403ad00491c1ee6b16a4a0e62906208075a0084b32c23c0050393b40114142bc50c0a002972401908c2ac33c00d52002102d03d71c59430451819058872c404f831b87884103301986a02a809c60c7942b40ac4bc1840035040c434d0194462812b3aa0f0902a0346c2c10613d60209c68146858c0223c30419c4014c85a4677846042d427188f0a0625bc012414e401ea58c812b845300ef4860b5106813c0b51201720035a84e291e1072d0c),
(0x20b029425624830012146808d019b0,0xef1e91651cf1451ea00e5230ad1c61e81c908814316e18416f18114c3e0d4616316708904c12a12e12f04b161001800c220390b6c18f3040252d0d1b1e6089ee401a682969380ac23e0d70c417a1c051a0d590603a16c824c549c0d230b078dcd03ce20958953841519e062e0d4300e6982951c8200200a),
(0xb8001507800198cc3c140060cc61b0,0x20f7358b525073148310403b305005c1a97b16a71d05310620807640820b83dcd62d4941cc520c4100ec80c016918860c70250278468828e68928558d08731f06478938e40b30268e08f18978e1867044890801c00c00620ad26029f0714e0431e33256d2040d714c35a9e2190ec7810a8352f6a01031043394207a4c51ad4d110676b00f7412810405719f04b563221ec0353071c207a4c522c6d10c8c3b8096c148088cf581a9838a3231c7029b04a1e068ca23a486084455b4c9741e0031c0f),
(0xca40160610061b0c10d061830f7800,0x107b9ac5a928398a4188201dc02007e0f7358b525073148310403b703290c1ee6b16a4a0e62906208076c0601f01103932001d42801500902103552049c3b4730f837145b82b46a462c63800e006003191cd628291400c481e558ce469841035682406e3b4083a8a1489c620c0e4b0306bd4e021a20948a58c2203d0b2406e3b40e40c4a394811040d190f043dc7021a6285225a80869d451182e48c807a982805c9701a81894b2902d039412212510c4103da45c0ee1840e6ac4438de87014d20ca243020191ea608c172460231ae795215380d5048861443031714),
(0xc0c02c34660198f30f1f80000001b0,0x41ee6b16a4a0e62906208076a0958183dae5258b41cc51048300ed01233307b9ac5a928398a4188201da02161c0240456d00652e00848b04f10c00c4491e100a5e33e0d891ab00f54710a18708f005803807801800c41035ea340a748c07229865950f080e2628c92a1e6280e1112036a083039ec340a758c8042d86795c73a004299f060861101a832a09394e80098f340a45002242545399af41c0a315e260c28395e209143300e803ca40b1461a0e379424130c0031b0e),
(0x8a40d40618041a0c08c6658f0001b0,0x41ee6b16a4a0e62906208077e0a00b834cf5218959dc520c4100ef41009707b9ac5a928398a4188201de81802e0f7358b525073148310403bb02035c1ee6b16a4a0e62906208077401f8183dcd62d4941cc520c4100ee403a4202a03203ab2804a072238e40560d70448858430a60c50708b48228750518760c38c28d09f06848540468d18f08268918a28f1827842850801c00c006549c4a02c6861022021e72c1cb6840672c4d40de51918a780ad81921038c813d6369483619407ba0928c8a7300d3412508966401ee81ca20a1cb034d03942242da02be0e3906a63809341a506280b),
(0x15c00f319e01f80f30d06183000000,0x107b9ac5a928398a4188201e00035860f7358b525073148310403be00570c1ee6b16a4a0e6290620807780007f5b402d42c5b863c0110096b873461c5a832cf837a83a453c0195143204147a032859400e016006003018aa1910e5852a025662b90c21cc500d690c0875106a33c09115c1314675244b09004181e950a012b84103ce82406568c80124af805462980941c90505662852839163100c502083588e9094093316440d4708808219f068ca041c4c699e5584e05a0c5609a908149231c579963031b10),
(0x8a4114060607830318160060cc61b0,0x3d629a11c28a29008c2d81561ca3da2de14e31635438c21a7c1bc63c209e10e3861d211409c11e007003001844a725857b60010406539f06b0a059d0c199c5790835a1803aa0f7082d3280f74125280cd7050a3ac441b169038f053c41535c049a0c2840a7344c30d25001d09),
(0x111515070001988803c1e6688c6000,0x9e00a812aca0149da38234c2d81d43c401ebc82c635e3ca1c87c1b8c14e39421c2d23462c435039625a3d805c3dc39e1c2001812579d464356c43007711504bc68601e322a093b8c503c225412b6a920398a8831eb0254543d6d3b0c8601c950e043bd2a02d0c340af381043bd834b5ca20c0710590439a30102c73567408a602de90c04d5010c224ee6bd435240f3b0b032d04181ac40a0171c4100ccb6c085710087346c13ce1002211),
(0x8ac100f618061b0c10d6618f000000,0x20f7358b525073148310403c10003f90218600880c9d229a004b502d83d62147c1b1631e38e25c08a18208610a00700b0030018cce21401488ea3154c4386b2400209410410e332c411a1ed31ca40106053da683049104af42c87198011016d7960621cc502d4c141047106153da6494401046b6bcc729002095ab410e330064018416414f29061635e64944001180d),
(0xac017001f879b3c10d06183000000,0x83dcd62d4941cc520c4100f0c1803f07b9ac5a928398a4188201e10001fd8a00f5aa14810d00640244f00452f1a700e5c10e91c308e1e11e3081043003805801800c830158a0c0ce48445040e458cc81900f5245009982081e838e042ac2200ca67c1c7200836082a7a4ae104ae3a08b198030104c7196553c830382254186788257a0e458cc002180a),
(0x128414522a207b000f10438a021800,0x4126215037acee6354110079c0e015809cd4154161ccb20de900f1c1254304988540deb3b98d504401e282023609310a81bd67731aa08803d00400ec126215037acee635411007a20714183dcd62d4941cc520c4100f4c0b2c304988540deb3b98d504401e901650602735055058732c837a403d202c30c02622d83114ee435497807a40516183dcd62d4941cc520c4100f48092c307b9ac5a928398a4188201e88121c60f7358b525073148310403d001301c1ee6b16a4a0e62906208079c0225383dcd62d4941cc520c4100f300334307b9ac5a928398a4188201e380261e0f7358b525073148310403c50034181081881a80898601c80cbce35e0541123dc1920860cc1983421823c62541d83521d63c47c1b942dc24e1d020c3441ca38811a29211e29c102001880a1b5c72050f73408788d06114e6818279a08228c402d21740ad18c800952282de6200cb68ca27242e681e861202328c4025656c02e188205a90480da77a405530901b4e3200a15be091194d030484c1e17340e4114c099e210270d),
(0x15c02f0c3b0389858030c02100000,0x107b58e3116a3a4a8188201e200303e0f7358a5a12521cc310403c600567c1ee6b16a4a0e62906208078c0053f83dae62d4621d2540c4100f100061f073dac5a92831c85188201e20002be0f7358b525073148310403c40002fa1e00880cbd0392014816bd43d200eb9000a95c012810bcc3083d83c835e30a1983941021880069c20cc0ce35629a2423122c20d600500300184c7289cb4308008803414d049143100274920a32c620980722e05488235140b240e8062605),
(0x49044150ca0b83c0048065030341a0,0x1050d6c6bd28298e4704401e78344160a195077918b3352e08803cb06808c1435b1af4a0a6391c11007960c3018286b635e9414c72382200f28184a3073d6c68d28298e4508201ed0229e60e795071918b3352a10403d904534c1cf2a0e3231666a5420807ae08a59839eb63469414c72284100f64110f3073d6c68d28298e4508201ec0221a60e795071918b3352a10403d60442cc1cf5b1a34a0a6391420807ae08279839eb63469414c72284100f58104d3073d6c68d28298e4508201ea8209660f7358b525073148310403da03368c1ee3a0aa231a65a4620807b2066c183dc741544634cb48c4100f5c0cca307b9ac5a928398a4188201ec8193460f7358b525073148310403d803260c1ee3a0aa231a65a4620807ac0645183dcd62d4941cc520c4100f5c08da307b9ac5a928398a4188201eb011b060f7358b525073148310403d502328c1ee3a0aa231a65a4620807920381183dcd62d4941cc520c4100f50051c3073ca838c8c599a9508201e680a3060f71d055118d32d2310403cd01430c1ee3a0aa231a65a46208079002851839eb63469414c72284100f34041c307b9ac5a928398a4188201e780542e0f71d055118d32d2310403cb00a0cc1ee6b16a4a0e62906208079a008e183dcd62d4941cc520c4100f2c00e1307b9ac5a928398a4188201e50019660f7358b525073148310403c9001d0c1ee6b16a4a0e629062080790002e142400500961039862c0216344b842841403102541c72003903d2ac01163831c02963c00d51840c12c60c438f8379843c3340193146284305985207b078850c0a813873c184003201cf519831352e500e46a2096186f0148b4412c3394862401208ef1bc0b49590220c9039ea3206c3914e03527640883240a19d06291c13100e1bdb052d240286d625667050073d4910d872240e79d0629142232f0c)]

set_option maxRecDepth 9999 in
private def d16_14 : Ds := [
(0x50c12050853051054c18026b0360a0,0x103a12c209af70cca0aca01f08348060f7358b525073148310403e2068c0c1074b0446b9e50acca1807c00c21581d09798aa638646856200f841822303a12f3154e6106b134201f083021608608e9235cf284cb1a803e004905c0ef32125531c3205a25807c20910981de6424aa7308312c2d00f841210703a12f3154e6106b134201ef82187e07799092a9cc20c4b0b403de0430ec0e84bcc5539841ac4d0807bc0861b81d8470d457a126089ab00f7410c3303bcc84954c70c81689601ef02185e07799092a98e1902d12c03dd0430ac0e84bcc5531c32342b1007bc0860f81d09798aa73083589a100f7410c1703b86c228a87992b688201ee82181e0c7adca6a5072086609403e1042c0c10e0bcad21d824ad461807c008519821c1795a461d2230d6a00f801090f03a12c209ae7986b2a8201ef02107e0761109135ee1982a2ac03dd0420ec0e84b0826bdc33282b2807ba0841b81d844244d73cc32ac2a00f741082f03b088489ae79865585401ed8210560742584135cf30d6550403dd04207c0e84b0826b9e61acaa0807b60840b81de670da2621240954b00f781043f03bcce1b44c424812a9601ee8208760770de668988490a15a803dd0410dc0ee1bccd131092142b5007b60821981de670da24308952c2500f741042f03b86f334486112b514201ee82083e0770d845150f3256d10403db04103c18811c896b9eb518a30807c00526183d053992a639ab1848200f840a28307a0a73254e62da410c201f0814286083a5e5329cc1056468c03df0253ac1074bca6539820ac8d1807bc04a71820e9794ca6382268d6400f78094cb041d2f2994e6082b234601ee8129860f399054a9cc5b44408c03de0252ac1c71b1442bd016892b3007ba04a5183ce64152a639ab08c4400f780946b061c8e50ca87ac4d305201ee8128960f399054a9cc5b44408c03dd0250ac1ec5b9aa4a0e628c811007c20498183d05734243b1665086900f80092a307a0ae6848c399634a8401f0012296083a582235cf2856650c03de0243ac1074b0446bdc12a86b3007ba04871820e96088d73ca15994300f74090cb041d2c111ae7942b328601ed8121860c391024b5ee52c2329803dd0242ac187220496b9eb514c11807ba0483583ce64152a7316d1102300f6c0902b079cce68c4c415614a8801ef0109d60c391eb305c8128a968c03dd02138c18723d660a1ca134654807ba0426583ce662c81720ad1254300f74084ab079ccc5902e415a24a8601ed8109460f399cd1890c595440a403dd0211ac1e7339a31218b2a8814807b604225821e53a4ca7304122c6d00f7c064d7043ca74994e6082458da01ef00c9a608794e93298e0886d22c03de01931c10f29d26531c110da45807ba0326183d053992a7316d2086100f7806497073147190af405a9119601ee80c9260f414e64a98e6ac6120803de01915c18e51c832a1eb119a90807ba0322383d053992a7316d2086100f740641707b9ac5a928398a4188201f080c6060f73505090ec5984a48c03e0018a4c1ee6a0a1230e65a4625007c0030a3821823a48d73ca132c6a00f78060d7043047491af704a3519601ee80c1a608608e9235cf284cb1a803dd01831c10c11d246b9e5099635007b603061831023912d7b94b184c500f7406097062047225ae7ad4628c201ee80c0ae0f414e64a9cc5b48218403db01805c1ee6b16a4a0e6290620807c002d8183dcd62d493a0a61048300f7c05ab304382c128c77952b690601ef00b54608609c1518ef2a5ab19003de016a4c10e0b04a31de54ada41807ba02d418398a404463bda32ad2400f7805a33063948104c77ac856a4601ee80b4460c409ca098ef591a51a403dd01684c1ee6b16a4a0e6290620807be02ca7821c16094679d2520d6d00f780594b04304e0a8cf3a4a3235601ef00b28e08609c1519e7494646ac03dd01650c1cc5202233ce36a4855807bc02c878398a4044679c6d490ab00f740590b07202c508cf38da44aca01ee80b20e0c729eb6a4e8110a130c03de014acc10f2b82d21d824a9633007ba02951821c1795a43b0495a8c300f740529304382c128c77952b690601ed80a5060c729eb6a507208c328403de01453c10f2b82d230e910cca5807ba028a5821c1795a461d2230d6a00f740514704382f2b48c3a4461ad401ed80a286083a5e5329cc1056468c03dc01430c1ec5b9aa49d05304432007bc02559831027aca33b944684c900f7404a9307a0ae6848762cca10d201ee8094660f415cd090ec599421a403db01284c1ec5b9aa4a0e628c811007bc024a7831027aca371c8a325a100f740494707a0ac5886e399a44a8201ee80921e0f4158b10dc73348950403db01241c0e84bcc5539841ac4d0807b80240b831ca7ada93a044284c300f74042b306394f5b52839046194201ee80829e0f734e6189882ad2122803de00935c1cf69c6613101524a45807ba01269839ed38cc24314122d2500f74024c707b1673102e415a910d401ee80492e0f62ce6205c82b5221a803db00924c1ee69cc31218b291490807ba0122b83dcd39862431652292100f6c0244707b9ac5a927414c2090601ef0035660e7b501290ec50c4b49803dd006a8c1ee6a0a121d8b309491807ba00d1983dcd414243b1661292300f6c01a2307b9ac5a928398a4188201ef00329e0e7b501291871a92612c03dd00652c1ec5a0a21b8e66a4815007ba00c8783d8b4144371ccd4902a00f6c0190b03bcc84954e61062585a01ee0030560c7adca6a4e81102519803dd004acc18f5b94d4a0e410cc12807ba008a783dcd62d493a0a61048300f7400ab307b9ac5a928398a4188201ee80129e0f7358b524e82984120c03dc0012cc1ee6b16a4a0e6290620807b80022783dcd62d493a0a61048300f6c002b307b9ac5a928398a4188201ed80029ce11811031831e418610d1851060ea0eb10b1c40e500d4ed0015e216d1ea00a4661891e31c91e11c200240940340550a00640b40440c5cb00740f58d0085c51c60e81871ec0e210400e5e90ef18810c1e71cf3e0dc81cc1c718f1ee0ec10f107000cc040dc46a58b7880f49d8e29101680ec53dc32a029031e53a043705603b94f610a81100e7acec52502701874950279820711283098f58dc042de73088c500a76b961330488d410a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_0 : ∀ p ∈ mp d16_0 ++ (mp d16_1 ++ (mp d16_2 ++ (mp d16_3 ++ (mp d16_4 ++ (mp d16_5 ++ (mp d16_6 ++ (mp d16_7))))))), StV 5 [(11, 2286572151)] 16 T17 p :=
  stV_append (batP (w := 119) (by decide) d16_0 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_1 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_2 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_3 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_4 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_5 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_6 (by decide +kernel))
    (batP (w := 119) (by decide) d16_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1 : ∀ p ∈ mp d16_8 ++ (mp d16_9 ++ (mp d16_10 ++ (mp d16_11 ++ (mp d16_12 ++ (mp d16_13 ++ (mp d16_14)))))), StV 5 [(11, 2286572151)] 16 T17 p :=
  stV_append (batP (w := 119) (by decide) d16_8 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_9 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_10 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_11 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_12 (by decide +kernel))
    (stV_append (batP (w := 119) (by decide) d16_13 (by decide +kernel))
    (batP (w := 119) (by decide) d16_14 (by decide +kernel)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e16 : (mp d16_0 ++ (mp d16_1 ++ (mp d16_2 ++ (mp d16_3 ++ (mp d16_4 ++ (mp d16_5 ++ (mp d16_6 ++ (mp d16_7)))))))) ++ ((mp d16_8 ++ (mp d16_9 ++ (mp d16_10 ++ (mp d16_11 ++ (mp d16_12 ++ (mp d16_13 ++ (mp d16_14)))))))) = T16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f16 : ∀ p ∈ T16, StQ 16 2286572151 T17 p := fun p hp => (stQ (by decide)).mpr ((e16 ▸ (stV_append g16_0 g16_1)) p hp)

set_option maxRecDepth 9999 in
private def d17_0 : Ds := [
(0x1ff03fc0ff07f87f8ff3fdfe000000000,0x2307358b5250731483105e000883f80e307b9ac5a928398a41882000803f806307b58b5250731483105c000781f80e307358b5250731483105e000700f80e307358b5250731483105e000680780e304a0e67b9a520c4162d4000580383e30525076b166290620bdc000500381e305a9287358731483105e000480380e305250733dc520c416b16000400183e305a9283bdc6290620b58000380181e306b16a4a1ee398a418820003000bfe3062d4941dee698a4188200028009fe3031483105ee6b16a4a0e00020008fe3031483105ee6b16a4a0e000180087e3031483105eb525077358000100083e307b9ac5a928398a4188200008007fc0f4087e0c0980a80b80c80d80e807806805804803802801a00c00c10c8308907519202b16a041e27052d101302),
(0x207fc00003f7e001f83f0fc7e7efc00000,0x2307b9ac5a928398a418820006027e06307b9ac5a928398a418820000017e060f00c4018028038048059e900f40780880980a80b810c00e00d074820e7b02b5314959d10045ee021102),
(0xf0011f0003f01f81f83f0fc7e7efc00000,0x2307ad496b10731483105c0009000e0c0780880980a80c80d80e405804803802801810fe0c00e00d6a4b5078b1d00292b439b0644e0011002),
(0x8781f00003f01f81f83f0fc7e7efc00000,0x107c5cd62d4941cc520c410005810f03183dcb52507334a41882c0005407107183d073398b524a41882d0004c0130607205200c01401c02402d05803c04404c07a05c06406c08600700683816a485a27b00941dcc7ac2a6a0e05a921731ed5250d3822c73d6e6b169444f05010951d8b7ba206a540435878bd6e031207),
(0x807fc00003f7e001f83f0fc7e7efc00000,0x2307b9ac5a928398a41882000a027e06117b5c6290620b16a4a0e0006017e040f58f1e900c40780880980a80b805804803802801810c00e00ce94020b7b02a7314b800e9445ee021102),
(0x8f81e00003f01f81f83f0fc7e7efc00000,0x83e2e6b16a4a0e62906208003008f8103902d00600a00e01201683001e02202602a03d03203604300380341c0c5a82e6bd283a40e63da152d285a9ac7ba203ad2d51d0e7c580011204),
(0x807fc000fc07e001f83f0fc7e7efc00000,0x20f8b9ac5a928398a41882000b8201fc0e4065e700b80a80980880780f60d00d805804803802801810c00e00c61101cd790e5310653002e7c5a2011302),
(0x80ff8001f8003f83f87f1fcfefe0000000,0x1ee8c1ac5a928398a41882000c8203fe117b9ac5a928398a4188200030103fc074018028038048058069e800880980a80b80ca0e00f600c00c10c4103ca620d0e39cc573c440c460021202),
(0xf00100fc03f3e03e003f0fc7e7efc00000,0x2206a02c02401c01400c087f060070064330a21b611004a620d8d80622014441b41064426000b03),
(0x9c01c0007e040f8f001f07c3e3e7df0000,0x1487800c01c025030f3003403c044055f0608607a0070065191cf04031130a4139e38322102127301507c5ab001003),
(0xf801007c01f1f01f03e007c3e3e7df0000,0x540180280380480d40680780880980b80c80e810c00e00c83105ac82cc500c4122c10694cc62c0d105c47986c6ac042bc2e88ca41b0418adb001462230105c42d001006),
(0x91c1c0007e040fb8001f07c3e3e7df0000,0x7a42bc03178800600a00e01201a01e02602a03d0430038035a92d79e268200428dcf040510b0c801d4d7c58959444180307c5cc001004),
(0x93c1c0007e040fb0001f07c3e3e7df0000,0x35c00abd415e018bc400300500700900d00f01101501e821801c01882f010a671d8342547781ac8acc110c0e2298f814a41b9e08062261444180307c5cc001205),
(0xf0011e0007f03f83f87f1fcfefe0000000,0xf405804803802801810fe0c00e00ca431c4383e2101483301f014427000a02),
(0x903fc00041f5f02003e007c3e3e7df0000,0x73403d6b87ac53c79803101a01e02202601200e00a00604300380361ccf728291010941dee32991800622902f6822b6292873c103c4cc001204),
(0xf8010f003c001f81f83f0fc7e7efc00000,0x3200c01401c02402c07a03c04404c05c0640740860070063004442acc773dac5812a7a1d1394c3201d00c44f001003),
(0xfc01007c01f00f8f01e07803e3e7df0000,0x40c00a80300500700901880d00f01101501701b01d021801c0180e8525c2684cf62d40215c37c44d7b8084b0ea8994c02c4178dcd20c45228105c42c001105),
(0x9e01c00030f67800780f3c1e01e3cf7800,0x78843c03100600a00e79401601a01e02602e03d04300380320da91062f54007438ac5c1e6880436914083e21498e542d90045cf001004),
(0x8f01e00007f03f83f87f1fcfefe0000000,0x740180280380480580680880980a80f40c80d810c00e00c83105e68158701486388107c461001002),
(0xc7817001c0001f81f83f0fc7e7efc00000,0xf1905803200c01401c02402c03c04404c07a05c064074086007006119040794f033949381a87add161065301f074422001203),
(0x1fc1387ce1f70f8000000003e3e7df0000,0x106802ac1003403c04405405c06206c07402401c01400c08600700674180f4b1ca8b54c5802248d06214821b17054420001203),
(0x9f01c00007f03f83f87f1fcfefe0000000,0x3a00c01401c02402c03506804404c05405c06c07a0860070064089f03006829c83105e6815a7018a7200707c441001103),
(0x3f8160fd83f00000003f0fc7e7efc00000,0x107003203c04404c054d1806407406a02c02401c01400c086007006b5240f435cc89c62285ac81cc4010a3331b004422001203),
(0x7f0181fc00003f83f87f1fcfefe0000000,0x75c4001802803804805806a0f00880980a80b80c80e410c00e00c4323a060050729cc5238500c460001202),
(0x7f81c0fc00000001f83f0fc7e7efc00000,0xe0866800c01401c02402c03c04404c05405c06c07300600608620986e011302b58b4bda851e2e018a41b9b00c440001103),
(0xfe0103fc0ff07f87f8ff3fdfe000000000,0x840980a80b80c80d80e807806805804803802801810c00e00c611008829d30320e628c500c480001102),
(0x1e01e0004f018780780f3c1e01e3cf7800,0xd00f007005003021fc181e801c019d0b6bcac84406314e802e0d8bd841a5ee12a11004821b9498062f01061101507c5c9000a05),
(0x1e01e0003e020f80f8e007c3e3e7df0000,0x7205a02401c01400c087f0607a007006523c6b041d1088a41b9628062f00c82280305c5ee000b03),
(0x19c1e0003e020f80fb0007c3e3e7df0000,0xa81ebcc00300500700900d00f016813021801c018c2f5c040718a4418ec4a96d8bc073214c03d315b4642b9e082e2110ca2204105c5cf000e05)]

set_option maxRecDepth 9999 in
private def d17_1 : Ds := [
(0x17c1e0005e010f80fa1f0003e3e7df0000,0x41e39a3d63cc25e00900700500300d00f011014821801c01980a7b121588e84a16c781aa898e3105ea2c08b7012742d807b62a3148372830145e0001005),
(0x3f81e0007c001f81f83f0fc7e7efc00000,0x1183dcd62d4941cc520c410006c100ff183dcd62d4941cc520c4100068080fe07a03203c04404c05406402c02401c01400c08600700621840f338ac81043004ce7c0e428cd020825045cf020f03),
(0x407fe0007c001f81f83f0fc7e7efc00000,0x2307b9ac5a928398a41882000e023e06117b9ac5a928398a41882000d00fe05cc3e0c0d60f00b5e11e70cf00780880980a80c805804803802801810c00e00d074bdaa02c2c82d2d51d107c580021502),
(0x5c01e00001f3f00f001f07c3e3e7df0000,0x2a054b7802401c01400c087f0607a0070069399005c1517b8652418178a20694648004d0c58f000c03),
(0x51c1e00001f3f038001f07c3e3e7df0000,0xaf00d50f00540180280380480680780c40980a810c00e00c6223d81818ad00c417b0b0225a0190b0605ed880463a1607452f628a41b42080a2f61483100306c5ec001006),
(0x53c1e00001f3f030001f07c3e3e7df0000,0x78c0317342bc00600a00e01201a01e02202a0430038034a14e3816c8bcc3105ec2c08a680a41b42080a2f60c858302f6c402000f04),
(0x503fe0003e020fa003e007c3e3e7df0000,0xd70a79058c38f3803403c04404c02401c01400c08600700631058b29887780a3238225822f6212a380d0645ed001003),
(0x807fe0007c001f81f83f0fc7e7efc00000,0x8c1ee6b16a4a0e62906208003a08f81845ee6b16a4a0e62906208003603f8103502d83873079c01e02202602a03201601200e00a00604300380341d805a9af0c12b4a90d63cf1041093820d7b02b52d2d51d107c580021204),
(0xa601b0010f0007987b0f3c1e01e3cf7800,0xf30f0800c01401c02c03403c04c05c07a087f0600700641283173e0048c611112083e2e5190c381b07c565000f03),
(0xa0e1b00100f1c01f83f003c1e1e3cf7800,0x20808f00454f1e81e100d40180280380580680880980f40b810c00e00d0a724058be0638c8c6882b7c60031c0f724b16a1453980a7352f8a02222de38019168c8c105b07c560001306),
(0xa01fb0010f0180187b0f3c1e01e3cf7800,0xc68d58e5807af4887800c01401cf2806a02c03403c04c05c086007006f005441192568c61239a05312f110611280d4c5ee0804f711aa30d241a9e2025b1704625100f736290990c394107c56d001307),
(0xa03f98011e04003f001f07c3e3e7df0000,0x72c5b84bc03579802201e01a02a01200e00a006043003803324e85aa207c1a0105ee2358619462239e12b22d01d0b4b4107c546001004),
(0xa601b0003e067000f81f07c3e3e7df0000,0x1200a00600e79801a01e02602e03d043f830038031902d81411789c22906d0403173c24139e0816236a0ec328107c569000e04),
(0x8f01e0006700c78c780f03ce0e03cf7800,0x1de3c23ca00b00d00700500301101501e819021801c0198ed2ad507b22020dc81062f4c003209cf440110a4a669c0b83e2c5046410130445cf000f05),
(0xa1c1b0003e078000f81f07c3e3e7df0000,0xa7806a00c01401c02403403c04c07a05c0860070062091cf6c0c5180c70214c7c5a95882373db022ca0291a3105f0881c83980c53d2d8aca41b9e180222688851b4107c5c1000e07),
(0x3301d80087000780798f63ce0e03cf7800,0x300500701280b00d011015021fc1801c0194c7581906c5ea399858a8107b5641b9020c5e98006413d008062e4846222410445ee000c05),
(0x30c1d8001e000fbc001f07c3e3e7df0000,0x7207a00c01401c024034062044054087f06007006523c62041d10b0a41b9828062f00ca4130107c5c1000e03),
(0x93c198011e040fb0001f07c3e3e7df0000,0x20a20d00556e1ed00c40f40180280380480680780880a810c00e00d820b8a438ccf00c4c0948683c0e41d2d301eb8b14523860641f1088c941da062a2f59444180307c5cc001206),
(0x8f81e0007c001f81f83f0fc7e7efc00000,0x7a03200c01401c02402c03c04404c0540640860070063118100bd852384118204798e570cc4288107c5c1000f03),
(0x3301d80080f0078381f07c01e1e3cf7800,0x1183dcd62d48398a920c41000780084e07a978f2800c01401c06202c034044054087f0600700641aa0c0adf1008c72bda88022e48c4458030545ec010f03),
(0x30e1d80080f0078c01f07c01e1e3cf7800,0x1a81eb143ca1de00300500700b00d018811015021801c01844b8008a7b9833992d781cc8a0a41aa000adf1608e62a5a07a22c7104b180307c54c001005),
(0x301fcc008f00782003f003c1e1e3cf7800,0x2de41e3c241c31200b00d00f007005003013018821801c0198ac7a8e08052811061035eb8b1c531c1053dcc42462239e16ae2c018e8500b0645e9001005),
(0x3301d8001f003833800f03c1e1e3cf7800,0x4bc00600a00e03502503d01601a02202a043f830038031904d786207418410ded0c011730c75952883d51018e55a410445ea000f04),
(0x29c1cc008e000fa0fb0007c3e3e7df0000,0x20f1c900e40180280380480680780b409810c00e00c20191a27acac71cc052d0c8a5ed089e08156e310673010d53e2b624652400e7862b110a3101700c5ee000e06),
(0x1e01cc008e020f80f8e007c3e3e7df0000,0x7207a00c01401c02405a03403c04c087f0600700651920b1383103c652400e7862b1086522c10745e1000e03),
(0x183ff00001f00f9f03e007c3e3e7df0000,0x8c1ee6b16a4a0e629062080040087c18c1ee6b16a4a0e62906208003e067c103983c02903d78463402e02602201e01a03601200e00a0060430038033a130339ea881a73010e4be01534e6702096bd6a4212a718f06c5e0021304),
(0x1f01d8008700c780780f03ce0e03cf7800,0xc78072978f4007af2877805a00c01401c04a02c0340440540860070069021cf1ac4a60509039e4509611b9280106b12a2162d403992d444a6395ac041717a86443dc14c22011043720304c5e0001307),
(0x1cc1d8001e040f8c001f07c3e3e7df0000,0x18f00e40f40480380280180680c40880a810c00e00c627020463d4508c41730b0235e03980952df1431a520dc014191784851bd808062e11443230100c5ee000e06),
(0x2e01f00010f0079780f003de01e3cf7800,0x3500a00e03983802903d4bc01601a01e043f8300380320d2c7897088027429cf2b611018c74380a8362f298e87b550045c5000f04)]

set_option maxRecDepth 9999 in
private def d17_2 : Ds := [
(0xfc1cc008e020fa0f80007c3e3e7df0000,0x20c00560d00f40680780480380280180980b410c00e00d070312a345eb689607b8a619c241056e290104bc674296c025f1698642bdcb802211104518170745e1000f06),
(0x3c01d8009e00f000f81f07c3e3e7df0000,0x600a00e01203d81801a01e02202a043f830038033a12662a007c564195c00c1b178865208018362f718e84b010545eb000e04),
(0x3e01f0003e007000f81f07c3e3e7df0000,0x1cb1e900f54f00540d40180280380480680780980b810c00e00c400b865390cf6a927045866bd0b1888f686092b8095018f42e2d31ca3238408062f69444184106c5ee001106),
(0x3f81f0003c001f81f83f0fc7e7efc00000,0x1183dcd62d4941cc520c4100088100ff183dcd62d4941cc520c4100084080fe03207203c04404c05c06402c02401c01400c0860070063100267ba0b21441180ae798f020c85800267c5c2020f03),
(0x407ff0003c001f81f83f0fc7e7efc00000,0x8c1ee6b16a4a0e62906208004608781845ee6b16a4a0e62906208004203f8102903583c79c72c01e02202602e03201601200e00a00604300380341d808296f0b5274a00b63d418352a4416d7b2203a54d800ec7c568021204),
(0x39c1f0003e018000f81f07c3e3e7df0000,0x2b468803500600a00e01201a01e02602e0430038031040f710e533461101cf2b60b20ce8628c05be2d49444184106c5ee000e04),
(0x6601f0000f0007987b0f3c1e01e3cf7800,0xc01401c07207a02c03403c04c05c087f06007006220c295400f8b8831040a8262f71d06600b06c5eb000e03),
(0x2fc1d8009e040000f81f07c3e3e7df0000,0x7284bc83001a01e02202a68803501200e00a0060430038030082d28cce3bc893b10b53db101909530065be2d3946220410745ed001004),
(0x60e1f00000f1c01f83f003c1e1e3cf7800,0x47877802206a00c01401c02c03404404c05c0860070066381c94162d7a8e5339ea6a62041cce480b17a9a831c057a5d16a14220e0d5bc31030835c00263e2d09043600305c5ed000f07),
(0x601ff0000f0180187b0f3c1e01e3cf7800,0x63872c82478469443c79400600a00e03501601a01e02602e04300380329d106b1eb880c1009a9199c5790647280113e2d498e8614105c5ed001304),
(0x603fd8001e04003f001f07c3e3e7df0000,0x7284bc69883003502201e01a02a01200e00a0060430038031040d60cce3bc884ae00329f169ca31102063a2f6a4e88356f54406001004),
(0x7801f00001f00f9f03e007c3e3e7df0000,0x6202a02401c01400c07a05c06c087f06007006520deb14430600a41b1e2885700104518030645eb000d03),
(0x5c01d8001e040f8f001f07c3e3e7df0000,0xc01401c02407207a03403c044054087f06007006228c8c0c1d1781274196a835f1024e8680d05c5ea000e03),
(0x803ff00001f00f9f03e007c3e3e7df0000,0x460f7358b52507314831040024043e0814c1601cb1a00d00f01101300900700500301701b021801c019ccd0292e78608399a05216f741283981053dc14b5074a8ce7c2206a50e518f07c5a0011105),
(0xc30178006700f80f800f03c1e1e3cf7800,0xb00d01681501e819007005003021fc1801c019cc553d3042e2020d8e1062f6c0063aca9429f0880c559d0083e2a4904d181d07c581000d05),
(0x5e01f0000f018780780f3c1e01e3cf7800,0x87807a072a7806200c01401c02c03403c04c05c08600700620bc04199c5828641282f8a5d0020e62b1706be2020de91062e540011904a4c1d17808313dca8262101cc8680b05c5ec001007),
(0xc0e178007800f80f800f03c1e1e3cf7800,0x8c1ee62d4941cc56906208004a0c0277847304bc7a003d5b003900600a00e01601a02202a0320430038030898068d0e2c0841b1c20c5ed800e603d692c5ca414c03ad2f8b90a1848c78a006c5c20b0041a9ed838e5301697a1d150c8d138307c580011208),
(0xc01f3c0130067800780f3c1e01e3cf7800,0x3d6bc83472c00600a00e03901601a01e02602e043003803081e220cca2b9a103da31192571083688014ba2a788801852f8b9aa0044978d6d53883111a103d31728c5601075bd30720ec301d07c565001008),
(0x8781f0000c706399c33801c0e70e073b80,0x1183d07315cd62c8350829000a410527183d07525cd314415b083000a01042f183d4941cc5735841882b000a010167183d8b52507315c41b4410009c1006e378678f08f2007a05200c01402402c03c04c05c06c0860070062081ec414e458ce103d8828c8b114807b942485a60248d5142e13cc83bc011296988d0703d814894b1a40a7b8872a1a6185823a20f8ac062b88a4c1ed880626050783d71014ce201307c5aa04110b),
(0x7801f0003c001f81f83f0fc7e7efc00000,0x280380480580e40780880980f40b80c810fe0c00e00ca620c028062f721493b1b003e2b000f02),
(0x807ff0003c001f81f83f0fc7e7efc00000,0x108bdcd62d4941cc520c410008807f03183dcb53528398a41882c000980130606a053f06e58f3907003c04404c05c06402c02401c01400c08600700683816a4860c7b5283820d0b1eb52d806a121838ea5212d3822c83d683816a489a17b127429ac7ae20831ab8250e54407021307),
(0xb8018e010700079f83f003c1e1e3cf7800,0x1cbca00d40201101301e807005003021fc1801c0190620b1f003a2b398ad828117a127299b04822f428641040b83e2e6104373d7064420000e05),
(0xa00fb8011c001c01f83f0fc7e7efc00000,0xc70e50978f3806b021f0600c01402402c03c04407a05405c086007006768149405627b0430bca4045ae30c2f110cd7440562d506a5c7881093a18d045707a86203dc50c5a4321276c1608bd4c001307),
(0xa01f8e010706001f83f003c1e1e3cf7800,0x3d629c3903503ca1de01ac1600300500700b00d011013017021801c0180417b86d5948c20d6f0818d8b84942a0d338b101ce53280d8a60f4106c13c2e6c560001305),
(0xa03f9c010e04003f001f07c3e3e7df0000,0x31e00a81ebcc2dc35241801a80d00f013015009007005003021801c0190a37844c045cd1888e685892bc0a5a60d438f1018c742da08a60f514837344c0c5e0001305),
(0xa6018380f0067000f81f07c3e3e7df0000,0x2207a07206a02401c01400c087f0600700642b46e13e11004a41b9e18022268ca2201b07c5c1000c03),
(0x8f0181c1e000c78c780f03ce0e03cf7800,0x1c500e4ee00f5ec00940180280380580680880a80c810c00e00c83720418bd300082e40c857820952c0f3b51149983105cf04124620a73458a736005b5868815079cab4240f711425846f4240322c4a88464139e88022148444181107c5c900110a),
(0x91c19c010e040fb8001f07c3e3e7df0000,0xb7006200c01401c02403403c07a04c0540860070063089cf624b0300e80192b7c58d520c70356c4be2a1048e7b20628c063a00b53d2c8b4647158283e21008a3204107c5cc000e07),
(0x98e18e010706079c038003c1e1e3cf7800,0x1cb18e1af1e100460d1c800e40180280380580680880980b810c00e00d6c780433b8b1205c2010695a20c314e0535e96450629c0a4b1ab8a16063dc3290c11044322d90045cf001306)]

set_option maxRecDepth 9999 in
private def d17_3 : Ds := [
(0x8781f0003c001f81f83f0fc7e7efc00000,0x3200c01401c02402c03c04404c07a05c06408600700611881023cc72b8620b9e58116601066288100c5cf000f03),
(0x6181bc0000760381c03831d8e70e073b80,0x1183dcd41cc562c8350829000a808126072062f2007a00c01402402c03c04c05c087f06007006b601c34262a11dc9029a46196729d030316f706223148d525f1041c3130283c1eb880626050083e2b3988553410745e9010f07),
(0x6061bc0000f1e00780f003c1e1e3cf7800,0x83c02e03103572c00e00a006043f830038034b940315875c5032320012df1684441c1ac7862058c82581b00c5ec000c04),
(0x606133c0c0f1e018030003c1e1e3cf7800,0x73c01900600a00e01603501e03102602e043f83003803418e5729805c52220e0d63c3102c64640025be2d09062634105c5e1000f04),
(0x50e19e0000f7078c00701c01e1e3cf7800,0x1af00f52a18a00b40180280380580680c40880a810c00e00ca7301097b9916a5c8018eb2aa2d1049002de81b144189ea0419158483541815be201104b180307c54c001006),
(0x33019e0080f3078380701c01e1e3cf7800,0x1a6bc02d03d02103102a00e00a006043f830038037250069d66544a410dea0c0115b083540028bd6c08c4458030645ea000e04),
(0x330159c0e0f0078381806001e1e3cf7800,0x31401e81a80300500701880b00d016811015021fc1801c0190618014f5c5821916c0894f8c006381a84ae2a2b8435918083e2a08c2458050545ec001005),
(0x278170e0cc700398030001c0e70e073b80,0x32658c3806ac2006285805200c01404202402c03c04c05c0860070060234c952dcc394a60114e6456d4b16020c4d818e11882c41e0b8bc0743c021a56a884a43012a639716a0e05bc2d13123001307),
(0x1fc1f8001e00f000f81f07c3e3e7df0000,0x460f7358b5250731483104002b0301fc1e01e80abcc00d00f01131a01501701b009007005003021801c018820190a7821ee10cb0691e1881cc52c084b8cd89c41039e56c144194648004e0c5af011205),
(0x1fc1c780e0070000f81f07c3e3e7df0000,0x41e00ab863d425a00d00f01101501701b009007005003021801c019d2642d8e8b40a190b0685e2881c931c0c4396d8a841035e5740c3214648004e0c5af001205),
(0x3c01e60047003800780f7c01e1e3cf7800,0x1100b00d01a814807005003021fc1801c0194e648170645e8398ab425f1041841a9cf13611004441bda082a2e0906208150745ed000c05),
(0x2f01e60047003810780f1c01e1e3cf7800,0x16f20e00f40a40d401802803805806808810c00e00c4103dca310ad190437b410545c1105c020d8f6c141129cf2360800d89400c7715b15906a73c4d844015a009399b1530a80256c2a8ed718622380a8062f6848312810745ed000e0a),
(0x33c1c780e0030000f81f07c3e3e7df0000,0x2b468801583800600a00e01201a01e02202a0430038033a1893016e8a9a8324e0639716a841039e56c0c321464104106c5ee000f04),
(0x3e01dc008e007000f81f07c3e3e7df0000,0x20600540d40180280380480680780980a810c00e00d07344097aa0c5a92b0218d33a27089c080daf4948a4ac074358e898851b8028062f6944320030745ed000e06),
(0x27c1c380f0060000f81f07c3e3e7df0000,0x3d241634421c01a80300500700900d00f013017021801c01a54c01d0f6ae261040f19130534a63a00c5396d8a441702046bcc519444184106c5ee001005),
(0x2fc1dc008e040000f81f07c3e3e7df0000,0xabcc00d00f25c41801301534401a809007005003021801c01a0c70256c53e2d0044f715033348a4ad8d044c871c22039e56c1241946220410745ed001105),
(0x603ff8001e00f000f81f07c3e3e7df0000,0x460f7358b5250731483104002c041e0c22f7358b5250731483104002b00fe0812c1e01881cb9401501701100f00d01b009007005003021801c01ad4061cce4b4283a130519eb881874180c53d618256a031096c1c63a12b800cc7c547021205),
(0x7801bc0000f1f80780f003c1e1e3cf7800,0x6202c03403c07a04c05d00801c01400c087f060070068399402c1317b883105ac82df101023101b05c5ec000f03),
(0x7301f8000700078079f07c01e1e3cf7800,0x25e00881e81ab5401c80300500700b00d011015019021801c0188307ac860154350820590ae44063111cf0ad0a800a63bda98820c4250d018ee7b22511070729e188169401af3322e29c64540015be2e1086458410745ea001109),
(0x70e1f8001800078079f07c01e1e3cf7800,0x1de3823ca41035401c80300500700b00d011015019021801c0188838394f0c40b0880f50cb03388110c0b5118f838e6624056be2e40c8258030745ea001105),
(0x581fbc010001f80780f003c1e1e3cf7800,0x6b079478443c83471462403901601a01e02602e00e00a006043003803418f0729e9880a1009cd2198578c64130206ae2f71d0651410745e9001304),
(0x3e01bc0100f0780780f003c1e1e3cf7800,0x1183dcd4a18b20c41398aa000b40b406f30e5800c05201401cc7006202c03403c04c05c086007006c589ae4914308083089a082e2f610437adb10c180105e020cab341a8398aa4c1cf880821b1e1881706a0e6700b0545e9011007),
(0x7c01f8001e00f000f81f07c3e3e7df0000,0x1500d00f01101c81b009007005003021801c01b14b0212e3b626424e65b2007c5474a0ca5c00f8b0642b5e1889d00144418030745ed000d05),
(0xa0e13e01c0f1c003807003c1e1e3cf7800,0x7a052a5806a00c01401c02c03404404c05c086007006852411730eb81862691817c220590415bc706b2204254031d855c5c20b00322de8834c5381497a1b170c8c105b07c560000f07),
(0x8c716701e0701c01c1c07000e0e1c73b80,0xe7896007a03206ad50b60d3805a02402c03c04401400c05406408600700631058f5c14d88107481c6611b1290c50250f72e27685801890b3c1430b040541f16aca4019077c54e4a8206bd671b082314804b9e75450b53c02099a520c626854b63e1102c0a7b4641158100140b),
(0x83c1f8001e00f000f81f07c3e3e7df0000,0xa818b1a00300500700901c80d00f01101501701b021801c01882d0148e79a0310480838aa78da31041073da6214a41b5e2805d100c8e284507c5a0001105),
(0x183fc07cc006001f03e007c3e3e7df0000,0x7207ac2b401a01e02202602e03601200e00a0060430038034a0d07a9d1680e7338104b5e15208510c0163a2b6a92e41c107c5a6001004),
(0x283fc07cc004001f03e007c3e3e7df0000,0x5bc5340298386a00357042b801a01e02202601200e00a006043003803188a162dd168087438104b5e1518441940b7322d0a9287b4f0345c0001304),
(0x603fc07cc006001f03e007c3e3e7df0000,0x83002602201e01a03601200e00a006043003803214430058e8ada0338ea485e26a08510c0172e2d61d4849810745ed000d04)]

set_option maxRecDepth 9999 in
private def d17_4 : Ds := [
(0x730167c067030030000f03c1e1e3cf7800,0x460f725073358522c620a8002f01891c60f72d4941ccd290620b0002e0183191a00e9d834200301280500734a00b00d01101501a819021801c01b98d010690a22220462636007c5c849cc02ad91534821bd8e8860d018ab3a0106c549021205),
(0x2fc1c780e0040000f81f07c3e3e7df0000,0x2de012c1834201abd425c00d00f011015009007005003021801c0184457b4101c5c410c0f09170534a7301ac53961424e85a5a063a2a314648004e0c5af001205),
(0x73017e0067003803800f03c1e1e3cf7800,0x460f7316a4a0e6290620b4003101e01c60f720ed62d46290620a4003001a81c042d83ca01c80300500701a80b00d011015019021801c0194c74c2205a1ea42d203a9a5644cb52507334ac880c72c5487ae004b9ac00c890a22220c4d7862e6400b4a147334ac88043205cd801f160c22201d06c5ec021009),
(0x38e1b1c100f1c01c038003c1e1e3cf7800,0x30401ab9631c01880300500700b00d011013017021801c01b8c53a12c8ac0a5b00d71447204c5300ea4322d725a06048333cab1316068826215c31888c7862d5c0063b8ab629a8880a601d0e6a58b50c820b4105c5ec001009),
(0x63c1c780e0070000f81f07c3e3e7df0000,0x41400a81c80300500700900d00f01101501701b021801c01a5063ad4e8b40c005a228cef3388113c05229ab80d274018b729b1310a2184106c5ee001005),
(0x9c01c780e0070000f81f07c3e3e7df0000,0xe03d02581801a01e02203902a02e036043f8300380328da41062f83801138802c1f168ce94196c801b151d09041cc32a2d000f04),
(0xe1ffc0000f0078078f03c1e01e3cf7800,0x2307b9ac5a928398a41882001981c7860f00b40840f5e116c00580680780980a80c80d803802801810c00e00ce62c18e7b6204398d0410a2ae27300ac3a04d0bdcb524032382d889ae602074a16531d06700b0645ed011306),
(0x7801cf0000701c063b3801c0e70e073b80,0x8c1ee6b16a4a0e4198412800640029382402902103900600a01201601e026043f8300380369d001adc25442e5012c220c76940869d614894e1a5ca014cd6222410c2b3a1f1041aa4b806620a7890611216081e2f690a650190745e9010e08),
(0xe1fe03c7003803800f03c1e01e3cf7800,0x20f00440840e48c00580680780980a80c80d803802801810c00e00cc83c1ae79620610620456d53029188246b92c5022e601a7406022988310520729ac5a0ee800ad7c586001206),
(0x701fe03c7003803800f03c1e01e3cf7800,0x107c5cd62d4941cc520c41000d00e03e02205a07202c03403c04c05406406c01c01400c086007006541cce6c18f88002185ac4954470c402398a8ac2d088604a98f711622046a4b22d02dac700e821471310620a40e5358b011007),
(0x6701be0007060783807003c1e1e3cf7800,0x40c00881e814a9601c80300500700b00d011013017021801c01a12a034ee3322519050705eb881820900c58d0f83909500e6635d129043600305c5ee001105),
(0x3f01be0107000783807003c1e1e3cf7800,0x1183dcd62d4941cc520c41000d40be02052c11028022d7806307000c01401c02c03404404c05c08600700694280b61c256b8a73450d7aa004a92801cae32e2d5250d730eb2c40b031c20a869410084b4aa5998e38c82700305c5ec011207),
(0x7e01fc0000f0078078f03c1e01e3cf7800,0x83e2e6b16a4a0e62906208006e07e01845ea4a1cc59cc56906208006a07621845ee62d494106209cc568006a03e0302d03d03900600a00e01601a01e02602a032036043003803681855a4c143943104107a8ab2194958083609d10818d794c9429c76b00e299485a4e902d420b88d60d07315cd831f1010620ad504be20031008),
(0x807f3f011c771c00380701c7070e000000,0x460f73507618ab20d420a4003600249c1a30e012b08018a4200c9940068ce25400900b00f011015017005003021801c018462019e921e25310a010dc1545ec5a8e62c088701283822d60d70118a022d4f885cc62d40825c82c4e941d431402b680620912879cad018a40b16f509c0011609),
(0x143f980180010faf001f7803e3e7df0000,0xf832b870479878483c01a01e02201200e00a0060430038033212f582078b9a031dcd485627a1093c0066ae2f7106a284027c5cc001004),
(0x307f60fdfc000000003f0fc7e7efc00000,0x83801969c0355b001e02202602a01601200e00a006032803003043524e85820d8bd801898e334272142200cac711e6698a3730440c5a0001204),
(0x407f60fdfc000000003f0fc7e7efc00000,0x3e0c064cc1a10018028038048059a700780880980aa0c00d40c810c00e00d4b8258878227698a3730440c5a0001402),
(0x443f980180010faf001f7803e3e7df0000,0xf832bc78471883001a01e02201200e00a0060430038033a4cd722007c56031dcd485627a1074c0065b62e788ac20403745ea000f04),
(0x161f9c01800187a7800f3c1e01e3cf7800,0x1ab16908f00e58d1c11c520e005806807809803802801810c00e00cc7402057adb17040273086495e3320f00156d8b9e22306a03dd10a464530204be2e11d0d8156f74406001206),
(0xc03f180180010faf001f7803e3e7df0000,0x3cc41401e80d00f011009007005003021801c0190651002f645ca0082e615e430d493a16f040d16b8415386503d6c21062285ea0458e000d05),
(0x461f9c01800187a7800f3c1e01e3cf7800,0x4162d23c211e38a41800b00d00f013007005003021801c019506800f16bdcb20d220054f8b981009cc2192578c821b1c97822151cc8800ab6c5cf001005),
(0x901f9c01800187a7800f3c1e01e3cf7800,0x3967c1b5841201cb8a38211c00300500700b00d00f013021801c01a0eb698107c5c5418eb79600745a22306a03dd10a464530204be2e120c7800ad5c5ee001205),
(0xc01f1c01800187a7800f3c1e01e3cf7800,0x21e3ca01eb924183d829638a00300500700b00d00f01301c821801c0188616240f545c4315c041c4d0bd600b92f2298b188821b1c053e29099075bc10745a5001305),
(0x17e191c18001f8207b8003c1e1e3cf7800,0x31a41c38239029c00b00d011013007005003021801c01844073469221eb20c50005cf8ada9521853822f71822039e35c0ad20c448002d5c5ee000f05),
(0x18e191c18001f8007b8003c1e1e3cf7800,0x1eb1a38431e41c00300500700b00d016811013021801c01a1493bc0e644a6398ae4016a8b1232360b0bdd1008e6531c04ae28290628002e7c56d001005),
(0x161f903d800187a783003c1e01e3cf7800,0x458f1ca1ab1c618d20e005806807809803802801810c00e00ce66c0a87ba20598a07ad09829c741e0d299608b9e1038491ad8522864509c062e2909d06800ae7c56d001106),
(0x181f903d8001878783003c1e01e3cf7800,0x41c3842dc4122ca016b9229c00300500700b00d00f013021801c0188246380a1c52b31d0f5960d8b805301cf42e0169c62229817262b01ccd400b0745eb001205),
(0x47e191c18001f8207b8003c1e1e3cf7800,0x20b20c1c11e814f005806808809803802801810c00e00c241adf07341112149638cf3c4050880e68d2443d69521853822f718415820d73ca4190438002b6c5cf000f06)]

set_option maxRecDepth 9999 in
private def d17_5 : Ds := [
(0x461f903d800187a783003c1e01e3cf7800,0xc68b68f48458072b08e2906002c03403c04c01c01400c0860070066281eb4260a71ce66a00583a2f584831281172d8941ccd7160b7c401038491ad85228e62adf0045cd40c8a1380c5c521001207),
(0xc70111c18001f8207b8003c1e1e3cf7800,0x5b801d7147083ac7b000600a00e03d01601a0220260390430038035250c399e58b800425c53296f61d2a331c03be2540c825bc100c5ae001204),
(0x481f903d800187a783003c1e01e3cf7800,0xc6887005b048e48a7000c01401c02c03403c04c086007006602ca8385e2734434900e62e2a0886462c096a9c1280ce69d2b0bd031102a4ad9170083538404ae2c098ed41410745eb001007),
(0x183f9c0180020f9f00e007c3e3e7df0000,0x3823cc41e00d00f013009007005003021801c018ca41016f0c58e0804e614c33bd683aa00325f17342012de470d256106b284027c5cc000d05),
(0x483f9c0180020f9f00e007c3e3e7df0000,0x558b16918d1e11e610f1c620c007806809804803802801810c00e00ce8335c08262f510222b00e7c56341da65262e7c003111ee0b0c558107335ca825f1014645804c0c5ee001306),
(0x131f9e018000c7b3800f03ce0e03cf7800,0x41e41c38a25400b00d011015007005003021801c018c4473c292a18020d0c0892f8b8063ae002a9f1734a63c00a7ae2d7296e040e86a4a6000e05),
(0x903f9c0180020f9f00e007c3e3e7df0000,0x41a35801e95c00ab823cc41600d00f013009007005003021801c018402730a619deb2144f584608b988399aa8022f7242012de470d256106b284027c5cc001205),
(0xc03f1c0180020f9f00e007c3e3e7df0000,0x1c91c620c00e407806809804803802801810c00e00c40584a473d43620e60412e6be2a089c01adec31487429ae041f14984103165791ae18c45205cc0456f000e06),
(0x431f9e018000c7b3800f03ce0e03cf7800,0x3cc1de016b1a2d001cb8a41825400b00d011015007005003021801c0190221a50f0458e0044f48ca43398410d21031117b8c75c00553e2e6812e40c8a62c22001305),
(0xc01f1e018000c7b3800f03ce0e03cf7800,0xd78f2807ae50c68e40e2906002c03404401c01400c054072086007006531dae045707a94b744e54c100300c5734e2585ea401c92094c58460089e92306d438c75b5c083e2a28c44638290450f001307),
(0x183f938180020f9f030007c3e3e7df0000,0x7c1bd200ab9231a41c01cb822cc41e00d00f013009007005003021801c0184620308b2ba2f5260d71a2079d08399cd82d208a82202dec710c328ca41056f74580001405),
(0x483f938180020f9f030007c3e3e7df0000,0xc5c60f7354941cc520c41000e00907f07807a02a858f48c6906003c03404c02401c01400c0860070067419cd4c40b828a3131cb78221219076b8114c16a20d8b088ae8bc063a010539ab8a42202dec710c328c44730255c5e0011107),
(0x903f938180020f9f030007c3e3e7df0000,0x7a80392b870459882c01a01e02601200e00a00604300380341a07525608b9a11016f63886194e85400e6ae29308642ac0f0c58e001004),
(0xc03f138180020f9f030007c3e3e7df0000,0xab9238c41801c80f00d013009007005003021801c01a0e60412e6ae2a41ccd7020a8ad22081c522c6663c2203d64639a5190432b80c5c5e1000f05),
(0x143f8f8180010faf021f0003e3e7df0000,0x2b80157ac70451883c01a01e02201200e00a006043003803424e66add150207498104296e8b441029e4730c518c851280f74581001004),
(0x443f8f8180010faf021f0003e3e7df0000,0x31439641800d00f011009007005003021801c019d260410a5ba2d1888e604aa8bc084ace0341516b841029e4730c51906c10405745ea000d05),
(0x903f8f8180010faf021f0003e3e7df0000,0x7ac51882801a01e02201200e00a006043003803424f00196e8b5420814f2398628ce94400652e2e68c851280f74581000d04),
(0xc03f0f8180010faf021f0003e3e7df0000,0x39638c41801c80d00f011009007005003021801c01992b38110545ae3980a6a5d012d083a5ae34171500417b0a4029ae1944c204037454f000e05),
(0x307fe00003f3e03e003f0fc7e7efc00000,0x2307b9ac5a928398a41882001d0201fdee8c1ac5a928398a41882001c80c1fdcc3e0c0d5ae1e10065e720f00780880980a80580480380280180ca00c00c10c60105a6790e560cc468825045ec021502),
(0x807fe00003f3e03e003f0fc7e7efc00000,0x7ba306b16a4a0e6290620800760807f01903579c01e02202602a83003201601200e00a00604300380318804799b1604a1101af230ce28c60105a6790e5614833082d0458f011104),
(0x1a1f1c01c000879780f003de01e3cf7800,0x41a25c010b5635839238211c00b00d00f007005003021801c018c496382b7c404299403a1cf4c1a11112c0397178ca67b9070282d820c76b810545e5001105),
(0x421f1c01c000879780f003de01e3cf7800,0x29601cbd83c211e00300500700b00d00f021801c0188236388b7c520299ee81c0a0b505301a853e0c71c43231217822e5990753c10745a5000e05),
(0x5c1a6016000ec32c02701c4e0e1d83b80,0x67877807a07257803200c014024087f0600700621b6060bdd1030a451d207ba2b414883a80e7c52b3950a0112f8b963131a00c1f1718430bd808362e3086c8002e7c4cd000d07),
(0xfe1a6016000f833800f03c1e1e3cf7800,0x41c2da41e3c238a1dc01101500d00b007005003021801c019062734100c5ec0804e690ac33c6732d202a9d17a041035c37c144610438002d645ee001005),
(0xc01f1c01c000879780f003de01e3cf7800,0x20c1ab00f6091ed12e001802803805806807810c00e00c22039647a4ac18c896384b7c4201002462de37352532807425ee834622258072e2f0a0cd394107454f000f06),
(0x1f01a6016000f803800f03c1e1e3cf7800,0x6ae28c7007206203a77800c01401c02c03404405408600700620c1cd2140678ce5501265b9f14106d8304f744011888e686008bd8802d253a9cc798e64aca043e2e508647b0100c5cd001107),
(0x4431a18118023c2cc2077800e0e1c73b80,0xb7007207a96857800c014024034044087f06007006459c11299e8724430aa0d045cc78c4c505b17ba001046f6022d839463a5642c1c88816941c0481a2f28c4d60150745e1000e07),
(0x5c1a1616000ec3c002701c4e0e1d83b80,0x7a44bc61003903d2b001900600a012043f830038033948e5a01162925239270457062128500e57b971214e40214c5ba291882f61a008b9a21b2060b9f1034436c0c17ba206082c198107c5cd000e08)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0 : ∀ p ∈ mp d17_0 ++ (mp d17_1 ++ (mp d17_2 ++ (mp d17_3 ++ (mp d17_4 ++ (mp d17_5))))), StV 5 [(11, 2286572151)] 17 T18 p :=
  stV_append (batP (w := 124) (by decide) d17_0 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_1 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_2 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_3 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_4 (by decide +kernel))
    (batP (w := 124) (by decide) d17_5 (by decide +kernel))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e17 : (mp d17_0 ++ (mp d17_1 ++ (mp d17_2 ++ (mp d17_3 ++ (mp d17_4 ++ (mp d17_5)))))) = (T17.take 172) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f17 : ∀ p ∈ (T17.take 172), StQ 17 2286572151 T18 p := fun p hp => (stQ (by decide)).mpr ((e17 ▸ g17_0) p hp)

set_option maxRecDepth 100000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f16
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f17
  exact absurd ht List.not_mem_nil

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H1 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H1.leaf
