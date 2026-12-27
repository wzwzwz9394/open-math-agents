import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H2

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
private def T17 : List ℕ := [0x1ff03fc0ff07f87f8ff3fdfe000000000, 0x207fc00003f7e001f83f0fc7e7efc00000, 0xf0011f0003f01f81f83f0fc7e7efc00000, 0x8781f00003f01f81f83f0fc7e7efc00000, 0x807fc00003f7e001f83f0fc7e7efc00000, 0x8f81e00003f01f81f83f0fc7e7efc00000, 0x807fc000fc07e001f83f0fc7e7efc00000, 0x80ff8001f8003f83f87f1fcfefe0000000, 0xf00100fc03f3e03e003f0fc7e7efc00000, 0x9c01c0007e040f8f001f07c3e3e7df0000, 0xf801007c01f1f01f03e007c3e3e7df0000, 0x91c1c0007e040fb8001f07c3e3e7df0000, 0x93c1c0007e040fb0001f07c3e3e7df0000, 0xf0011e0007f03f83f87f1fcfefe0000000, 0x903fc00041f5f02003e007c3e3e7df0000, 0xf8010f003c001f81f83f0fc7e7efc00000, 0xfc01007c01f00f8f01e07803e3e7df0000, 0x9e01c00030f67800780f3c1e01e3cf7800, 0x8f01e00007f03f83f87f1fcfefe0000000, 0xc7817001c0001f81f83f0fc7e7efc00000, 0x1fc1387ce1f70f8000000003e3e7df0000, 0x9f01c00007f03f83f87f1fcfefe0000000, 0x3f8160fd83f00000003f0fc7e7efc00000, 0x7f0181fc00003f83f87f1fcfefe0000000, 0x7f81c0fc00000001f83f0fc7e7efc00000, 0xfe0103fc0ff07f87f8ff3fdfe000000000, 0x1e01e0004f018780780f3c1e01e3cf7800, 0x1e01e0003e020f80f8e007c3e3e7df0000, 0x19c1e0003e020f80fb0007c3e3e7df0000, 0x17c1e0005e010f80fa1f0003e3e7df0000, 0x3f81e0007c001f81f83f0fc7e7efc00000, 0x407fe0007c001f81f83f0fc7e7efc00000, 0x5c01e00001f3f00f001f07c3e3e7df0000, 0x51c1e00001f3f038001f07c3e3e7df0000, 0x53c1e00001f3f030001f07c3e3e7df0000, 0x503fe0003e020fa003e007c3e3e7df0000, 0x807fe0007c001f81f83f0fc7e7efc00000, 0xa601b0010f0007987b0f3c1e01e3cf7800, 0xa0e1b00100f1c01f83f003c1e1e3cf7800, 0xa01fb0010f0180187b0f3c1e01e3cf7800, 0xa03f98011e04003f001f07c3e3e7df0000, 0xa601b0003e067000f81f07c3e3e7df0000, 0x8f01e0006700c78c780f03ce0e03cf7800, 0xa1c1b0003e078000f81f07c3e3e7df0000, 0x3301d80087000780798f63ce0e03cf7800, 0x30c1d8001e000fbc001f07c3e3e7df0000, 0x93c198011e040fb0001f07c3e3e7df0000, 0x8f81e0007c001f81f83f0fc7e7efc00000, 0x3301d80080f0078381f07c01e1e3cf7800, 0x30e1d80080f0078c01f07c01e1e3cf7800, 0x301fcc008f00782003f003c1e1e3cf7800, 0x3301d8001f003833800f03c1e1e3cf7800, 0x29c1cc008e000fa0fb0007c3e3e7df0000, 0x1e01cc008e020f80f8e007c3e3e7df0000, 0x183ff00001f00f9f03e007c3e3e7df0000, 0x1f01d8008700c780780f03ce0e03cf7800, 0x1cc1d8001e040f8c001f07c3e3e7df0000, 0x2e01f00010f0079780f003de01e3cf7800, 0xfc1cc008e020fa0f80007c3e3e7df0000, 0x3c01d8009e00f000f81f07c3e3e7df0000, 0x3e01f0003e007000f81f07c3e3e7df0000, 0x3f81f0003c001f81f83f0fc7e7efc00000, 0x407ff0003c001f81f83f0fc7e7efc00000, 0x39c1f0003e018000f81f07c3e3e7df0000, 0x6601f0000f0007987b0f3c1e01e3cf7800, 0x2fc1d8009e040000f81f07c3e3e7df0000, 0x60e1f00000f1c01f83f003c1e1e3cf7800, 0x601ff0000f0180187b0f3c1e01e3cf7800, 0x603fd8001e04003f001f07c3e3e7df0000, 0x7801f00001f00f9f03e007c3e3e7df0000, 0x5c01d8001e040f8f001f07c3e3e7df0000, 0x803ff00001f00f9f03e007c3e3e7df0000, 0xc30178006700f80f800f03c1e1e3cf7800, 0x5e01f0000f018780780f3c1e01e3cf7800, 0xc0e178007800f80f800f03c1e1e3cf7800, 0xc01f3c0130067800780f3c1e01e3cf7800, 0x8781f0000c706399c33801c0e70e073b80, 0x7801f0003c001f81f83f0fc7e7efc00000, 0x807ff0003c001f81f83f0fc7e7efc00000, 0xb8018e010700079f83f003c1e1e3cf7800, 0xa00fb8011c001c01f83f0fc7e7efc00000, 0xa01f8e010706001f83f003c1e1e3cf7800, 0xa03f9c010e04003f001f07c3e3e7df0000, 0xa6018380f0067000f81f07c3e3e7df0000, 0x8f0181c1e000c78c780f03ce0e03cf7800, 0x91c19c010e040fb8001f07c3e3e7df0000, 0x98e18e010706079c038003c1e1e3cf7800, 0x8781f0003c001f81f83f0fc7e7efc00000, 0x6181bc0000760381c03831d8e70e073b80, 0x6061bc0000f1e00780f003c1e1e3cf7800, 0x606133c0c0f1e018030003c1e1e3cf7800, 0x50e19e0000f7078c00701c01e1e3cf7800, 0x33019e0080f3078380701c01e1e3cf7800, 0x330159c0e0f0078381806001e1e3cf7800, 0x278170e0cc700398030001c0e70e073b80, 0x1fc1f8001e00f000f81f07c3e3e7df0000, 0x1fc1c780e0070000f81f07c3e3e7df0000, 0x3c01e60047003800780f7c01e1e3cf7800, 0x2f01e60047003810780f1c01e1e3cf7800, 0x33c1c780e0030000f81f07c3e3e7df0000, 0x3e01dc008e007000f81f07c3e3e7df0000, 0x27c1c380f0060000f81f07c3e3e7df0000, 0x2fc1dc008e040000f81f07c3e3e7df0000, 0x603ff8001e00f000f81f07c3e3e7df0000, 0x7801bc0000f1f80780f003c1e1e3cf7800, 0x7301f8000700078079f07c01e1e3cf7800, 0x70e1f8001800078079f07c01e1e3cf7800, 0x581fbc010001f80780f003c1e1e3cf7800, 0x3e01bc0100f0780780f003c1e1e3cf7800, 0x7c01f8001e00f000f81f07c3e3e7df0000, 0xa0e13e01c0f1c003807003c1e1e3cf7800, 0x8c716701e0701c01c1c07000e0e1c73b80, 0x83c1f8001e00f000f81f07c3e3e7df0000, 0x183fc07cc006001f03e007c3e3e7df0000, 0x283fc07cc004001f03e007c3e3e7df0000, 0x603fc07cc006001f03e007c3e3e7df0000, 0x730167c067030030000f03c1e1e3cf7800, 0x2fc1c780e0040000f81f07c3e3e7df0000, 0x73017e0067003803800f03c1e1e3cf7800, 0x38e1b1c100f1c01c038003c1e1e3cf7800, 0x63c1c780e0070000f81f07c3e3e7df0000, 0x9c01c780e0070000f81f07c3e3e7df0000, 0xe1ffc0000f0078078f03c1e01e3cf7800, 0x7801cf0000701c063b3801c0e70e073b80, 0xe1fe03c7003803800f03c1e01e3cf7800, 0x701fe03c7003803800f03c1e01e3cf7800, 0x6701be0007060783807003c1e1e3cf7800, 0x3f01be0107000783807003c1e1e3cf7800, 0x7e01fc0000f0078078f03c1e01e3cf7800, 0x807f3f011c771c00380701c7070e000000, 0x143f980180010faf001f7803e3e7df0000, 0x307f60fdfc000000003f0fc7e7efc00000, 0x407f60fdfc000000003f0fc7e7efc00000, 0x443f980180010faf001f7803e3e7df0000, 0x161f9c01800187a7800f3c1e01e3cf7800, 0xc03f180180010faf001f7803e3e7df0000, 0x461f9c01800187a7800f3c1e01e3cf7800, 0x901f9c01800187a7800f3c1e01e3cf7800, 0xc01f1c01800187a7800f3c1e01e3cf7800, 0x17e191c18001f8207b8003c1e1e3cf7800, 0x18e191c18001f8007b8003c1e1e3cf7800, 0x161f903d800187a783003c1e01e3cf7800, 0x181f903d8001878783003c1e01e3cf7800, 0x47e191c18001f8207b8003c1e1e3cf7800, 0x461f903d800187a783003c1e01e3cf7800, 0xc70111c18001f8207b8003c1e1e3cf7800, 0x481f903d800187a783003c1e01e3cf7800, 0x183f9c0180020f9f00e007c3e3e7df0000, 0x483f9c0180020f9f00e007c3e3e7df0000, 0x131f9e018000c7b3800f03ce0e03cf7800, 0x903f9c0180020f9f00e007c3e3e7df0000, 0xc03f1c0180020f9f00e007c3e3e7df0000, 0x431f9e018000c7b3800f03ce0e03cf7800, 0xc01f1e018000c7b3800f03ce0e03cf7800, 0x183f938180020f9f030007c3e3e7df0000, 0x483f938180020f9f030007c3e3e7df0000, 0x903f938180020f9f030007c3e3e7df0000, 0xc03f138180020f9f030007c3e3e7df0000, 0x143f8f8180010faf021f0003e3e7df0000, 0x443f8f8180010faf021f0003e3e7df0000, 0x903f8f8180010faf021f0003e3e7df0000, 0xc03f0f8180010faf021f0003e3e7df0000, 0x307fe00003f3e03e003f0fc7e7efc00000, 0x807fe00003f3e03e003f0fc7e7efc00000, 0x1a1f1c01c000879780f003de01e3cf7800, 0x421f1c01c000879780f003de01e3cf7800, 0x5c1a6016000ec32c02701c4e0e1d83b80, 0xfe1a6016000f833800f03c1e1e3cf7800, 0xc01f1c01c000879780f003de01e3cf7800, 0x1f01a6016000f803800f03c1e1e3cf7800, 0x4431a18118023c2cc2077800e0e1c73b80, 0x5c1a1616000ec3c002701c4e0e1d83b80, 0xfe1a1c16000f83c000f03c1e1e3cf7800, 0x14e1a1c16000f82c000f03c1e1e3cf7800, 0x1ce1a1c16000f80c000f03c1e1e3cf7800, 0x2e01b0c13000781e000f03c1e1e3cf7800, 0x43e1a6016000f833800f03c1e1e3cf7800, 0x4701a46106038c33008701c0ef01c73b80, 0x4531a46106038c33008701d0ec01c73b80, 0x43e1a1c16000f83c000f03c1e1e3cf7800, 0x5431b06118023c0f02077800e0e1c73b80, 0x50e1a1c16000f83c000f03c1e1e3cf7800, 0x8f01a1c16000f83c000f03c1e1e3cf7800, 0xe1fa03d300207b800f03c1e01e3cf7800, 0x121fa03d300207b000f03c1e01e3cf7800, 0x161fa03d300207a000f03c1e01e3cf7800, 0xc0e126016000f833800f03c1e1e3cf7800, 0x481fa03d300207b800f03c1e01e3cf7800, 0x501fa03d300207b800f03c1e01e3cf7800, 0x1c1fa6016004078381f07c01e1e3cf7800, 0x5431a1e118023c2c02077800e0e1c73b80, 0x501fa6016004078381f07c01e1e3cf7800, 0x8c1fa6016004078381f07c01e1e3cf7800, 0xc01f26016004078381f07c01e1e3cf7800, 0x198f8f01c0006399c33801c0e70e073b80, 0x1c1fa1c16004078c01f07c01e1e3cf7800, 0x500783c1300219b980cc33198060cc61b0, 0x501fa1c16004078c01f07c01e1e3cf7800, 0x418f8f01c0006399c33801c0e70e073b80, 0x8c1fa1c16004078c01f07c01e1e3cf7800, 0xc01f21c16004078c01f07c01e1e3cf7800, 0x4cc1b18118013c1cc19801c0e0e1c73b80, 0xc00f0f01c0006399c33801c0e70e073b80, 0x5861a0f13002199818cc3319866cc001b0, 0x383ff00001f1f01f03e007c3e3e7df0000, 0x803ff00001f1f01f03e007c3e3e7df0000, 0x9c1380198022c0138077604e0e1d83b80, 0x11c1380198022c0038277604e0e1d83b80, 0x1be1380198023800780f7c01e1e3cf7800, 0xb8130c1b002460218031cc666630c61b0, 0x48e1380198023800780f7c01e1e3cf7800, 0x138130c1b002460018431cc666630c61b0, 0x83e1380198023800780f7c01e1e3cf7800, 0x1e713301b0021c00380731d8e70e073b80, 0xc0e1380198023800780f7c01e1e3cf7800, 0x3313061b0003c043b6021c0ec01c73b80, 0x2b130c1b00078007bc003c0e1e1cf3800, 0x48713301b0021c00380731d8e70e073b80, 0x2f13061b0006c013bc009c0e4e1c03b80, 0x731306198003c1039e01800e0e1c73b80, 0x12c133018181e0003b1809c0e4e1d83b80, 0x14c1306198003c0039e06600e0e1c73b80, 0x86713301b0021c00380731d8e70e073b80, 0x12c13301b0006c003b1809c0e4e1d83b80, 0x12b130c1b00078003bc003c0e1e1cf3800, 0xc0713301b0021c00380731d8e70e073b80, 0x17e130c1b00078007bc003c1e1e3cf7800, 0x1b013c0186018c00387821c0ef01c73b80, 0x186130c1b00078007bc003c1e1e3cf7800, 0x1711e0198022c1138271604e0e9c03b80, 0x1f11e0198021c1238470e08e0e0073b80, 0x42c133018181e0013b1809c0e4e1d83b80, 0x3c1198186028c1438874600e301c73b80, 0x4331306186018c043b6021c0ec01c73b80, 0x41e130c1b00078007bc003c1e1e3cf7800, 0x9c11e0198022c1138071604e0e1d83b80, 0x486130c1b00078007bc003c1e1e3cf7800, 0x4c31306198003c1039e07800e0e1c73b80, 0x1b01198186028c1038074600ef01c73b80, 0x19811e0198021c1038070e08e0ee073b80, 0x19c11e0198022c1038071604e0e1d83b80, 0x1be11e0198023810780f1c01e1e3cf7800, 0xc301306186018c043b6021c0ef01c73b80, 0xc20730c18c0198007bc003c181e3cf7800, 0xc20f306186018c043b6021d00f01c73b80, 0xc18130c1b00078007bc003c1e1e3cf7800, 0xc4c1306198003c1039e06600e0e1c73b80, 0x4b01198186028c1438074600ef01c73b80, 0x48e11e0198023810780f1c01e1e3cf7800, 0x13f1b8011c041c0039f87e00e0e1c73b80, 0xc301198186028c1438874600ef01c73b80, 0x3381b8011c001c0039f87e00e0e1c73b80, 0xc2071b018c029810780f4c0181e3cf7800, 0xc20f198186028c14388746100f01c73b80, 0xc131198186028c1438874610ec01c73b80, 0xc0e11e0198023810780f1c01e1e3cf7800, 0xc2711b018c021c1839070e1800e1c73b80, 0xcc1b1812180f01cc19801c0e0e1c73b80, 0x83f1b8011c041c0039f87e00e0e1c73b80, 0xb818cc108c6181a1a032301806f0319b0, 0xc07138011c041c0039f87e00e0e1c73b80, 0x531946126048c243a6001d0ec01c73b80, 0xbc18d81098630183a07260300e1c73b80, 0x1e718f010387800638c701c0e70e073b80, 0xf01946126048c24386001c0ef01c73b80, 0xce191c138043820798003c1e1e3cf7800, 0x1701946126048c203a6001c0ef01c73b80, 0x17e191c1380438207b8003c1e1e3cf7800, 0x2e0194c12c04182078c003c1e1e3cf7800, 0x4b818f01038660183a070e0700e1c73b80, 0x5e018f010387800638c701c0e70e073b80, 0x48e191c1380438207b8003c1e1e3cf7800, 0x53819b0103856020383841c700e1c73b80, 0x50e191c1380438207b8003c1e1e3cf7800, 0xa01f83c180c1e0219bcc0cc66060cc6000, 0x223f1c01c0017008f81f07dc03e7df0000, 0x423f1c01c0017008f81f07dc03e7df0000, 0xc03f1c01c0017008f81f07dc03e7df0000, 0x607fcf00c0060001f83f0fc7e7efc00000, 0x807fcf00c0060001f83f0fc7e7efc00000, 0x303fa1816000f03c001f07c3e3e7df0000, 0x503fa1816000f03c001f07c3e3e7df0000, 0x207f83c1c001e001f83f0fc7e1e3c00000, 0xc03f21816000f03c001f07c3e3e7df0000, 0x407f83c1c001e001f83f0fc7e1e3c00000, 0x283f938130047020fb0007c3e3e7df0000, 0x483f938130047020fb0007c3e3e7df0000, 0xa03f938130047020fb0007c3e3e7df0000, 0xc03f138130047020fb0007c3e3e7df0000, 0xa01f83c1c001e001f83f0fc7e1e3c00000, 0xc01f03c1c001e001f83f0fc7e1e3c00000, 0x607ff0003c01e001f83f0fc7e7efc00000, 0x807ff0003c01e001f83f0fc7e7efc00000, 0x341f380198023803800f7c01e1e3cf7800, 0x441f380198023803800f7c01e1e3cf7800, 0x381f30c1b000780603c003c1e1e3cf7800, 0x481f30c1b000780603c003c1e1e3cf7800, 0xa01f380198023803800f7c01e1e3cf7800, 0xc01f380198023803800f7c01e1e3cf7800, 0xc01f30c1b000780603c003c1e1e3cf7800, 0x71f380198010780798f1c0e0e03cf7800, 0x2e13301b00069809b130b0185830361b0, 0x78f3301b00063803b070e07070e073b80, 0x441f380198010780798f1c0e0e03cf7800, 0x831f380198010780798f1c0e0e03cf7800, 0xc01f380198010780798f1c0e0e03cf7800, 0x418f3301b00063803b070e07070e073b80, 0xe1f30c1b002078078c03c1e01e3cf7800, 0xc00f3301b00063803b070e07070e073b80, 0x481f30c1b002078078c03c1e01e3cf7800, 0xc3f7801e0000f80f9e07803e3e7df0000, 0xd1f2e01e000478079701c01ee03cf7800, 0x4f0167c187030030000f03c1e1e3cf7800, 0x503f78016000f00f001f07c3e3e7df0000, 0xc03f7801e0000f80f9e07803e3e7df0000, 0xe1810c1cf007800638c70e07070e073b80, 0x158186318303062061c340c6060f0319b0, 0x411f2e01e000478079701c01ee03cf7800, 0xc3f81e1e0000f80f9e07803e3e1c70000, 0xc01f2e01e000478079701c01ee03cf7800, 0x403f81e1e0000f80f9e07803e3e1c70000, 0x500780f03c0267a6633003c1e60c031800, 0x131fa1c07804c7b0000f03ce0e03cf7800, 0x501fa1c07804c7b0000f03ce0e03cf7800, 0xc00f01e1e0000f80f9e07803e3e1c70000, 0x831fa1c07804c7b0000f03ce0e03cf7800, 0xc01f21c07804c7b0000f03ce0e03cf7800, 0x1c3ff80001f00f8f01e07803e3e7df0000, 0x803ff80001f00f8f01e07803e3e7df0000, 0x2e1604d3c001626032c04c065830361b0, 0x23c16261360003a30307260300e1c73b80, 0x298f601d3c001c26033801c0e70e073b80, 0x33016261360003a30307260300e1c73b80, 0xc72f01cc0089809a2c04c585831061b0, 0xb92f01cc0089809a2c04c585881301b0, 0x1e12cc1c300a1821a8c10d180630c61b0, 0xb812cc1c300a1821a0c10c186630c61b0, 0xb8f2f01cc0083803a3801c7070e073b80, 0x10e12f01cc0089801a2c04c585830361b0, 0x11e12cc1c300a1801a8c10d180630c61b0, 0x231f3e0178043800780f03ce0e03cf7800, 0x27813b016c041c08390701c7070e073b80, 0x441f3e015804380078701c01e1e3cf7800, 0x431f3e0160043800780f03ce0e03cf7800, 0x1b812f01cc0083803a3801c7070e073b80, 0x1bc12d81c600cc00c2072600e0e1c73b80, 0xa01f3e0178043800780f03ce0e03cf7800, 0xc01f3e0178043800780f03ce0e03cf7800, 0xc031601c1e03c03c00781e00e0e1c73b80, 0x6181b0e000719c1e03c001c0e70e073b80, 0x433161e06603c03c000701cc0c01c73b80, 0xe1f7c01f000078078f03c1e01e3cf7800, 0x59811c1c30759c0038383018070e073b80, 0x670171c0c700079c038003c1e1e3cf7800, 0x3e017c01f000078078f03c1e01e3cf7800, 0x601f7c00f0007800780f3c1e01e3cf7800, 0x461f7c01c0007800780f3c1e01e3cf7800, 0x781c10c73049834604300c186630c61b0, 0x671c70063841c3039c03000e0e1c73b80, 0xc01f7c01f000078078f03c1e01e3cf7800, 0xb00f87006383e03e000701c7070e073b80, 0x138fc01c7c04e031c00701c7070e073b80, 0x2701c2607604303038980600e0e1c73b80, 0x243f38014604c000f81f7803e3e7df0000, 0xa03f38014604c000f81f7803e3e7df0000, 0x8f81c01c7c04e031c00701c7070e073b80, 0x243f29814604c000fa1f6003e3e7df0000, 0x443f29814604c000fa1f6003e3e7df0000, 0x9381c01c7c04e031c00701c7070e073b80, 0x607ff8001c00e001f83f0fc7e7efc00000, 0x807ff8001c00e001f83f0fc7e7efc00000, 0xe1f50c0b30187a078c0301801e3cf7800, 0x481f50c0b30187a078c0301801e3cf7800, 0x861f50c0b30187a078c0301801e3cf7800, 0xc01f50c0b30187a078c0301801e3cf7800, 0x303f63818e038038001f07c3e3e7df0000, 0x9981c01cf0078001c03831d8e70e073b80, 0x1c1f78017800078f80701c01e1e3cf7800, 0x503f63810e038038001f07c3e3e7df0000, 0x8c1fa6006707078381806001e1e3cf7800, 0xff0fc03f003f83f87f03c1e1e0000000, 0xc071601c7c031c31c00701c7e7efc00000, 0x4c71e01c1c031c31c00701c7e7efc00000, 0x7e10fc03f003f83f87f03c1e1e0000000, 0xc0310781e000c38c39f87e000001c73b80, 0xa181801cf0019c07c0f831d8e000073b80, 0x703fe38070038038001f07c3e3e7df0000, 0x803fe38070038038001f07c3e3e7df0000, 0x601f71c0c701c01c038003c1e1e3cf7800, 0x581f71c10701c01c038003c1e1e3cf7800, 0xc01f0fc03f003f83f87f03c1e1e0000000, 0xb00f80e07c00fc0fc03f0fc0e0e1c00000, 0xb814cc10bc0219b9a33230180630001b0, 0x2cc171812780039cc19801ccece0003b80, 0x28f171812780039cc38001ccece0003b80, 0x2cc17180c780cc103807660cece0003b80, 0x131f27c11f0407b0018f63c00003cf7800, 0x1cc131e14785038c0007660cece0003b80, 0x831f21c11f0407b0018f63c00003cf7800, 0x1c3f3f80e1f70f8000000003e3e7df0000, 0x20ffc00007f7c003f87f1fcfefe0000000, 0x80ffc00007f7c003f87f1fcfefe0000000, 0x40ffe00078003f83f87f1fcfefe0000000, 0x80ffe00078003f83f87f1fcfefe0000000, 0x40ff8e01c0003f83f87f1fcfefe0000000, 0x3fc18781e0000f80f81f07c3e3e7df0000, 0x3ff07fc1ff0ff8ff9ff7fc00000000000, 0x17813b006f84e381c10701c70000073b80, 0x1f0136605f85c38300071e000001c73b80, 0x20a944312036000e1a3c7006078a0319b0, 0x40a944312036000e1a3c7006078a0319b0, 0x150f42612606000bc2874610ec01c73b80, 0xc0a1440d20c6000e623370060668cc61b0, 0x250f42612606000bc2874610ec01c73b80, 0x510f42612606000bc2874610ec01c73b80, 0xd00f42612606000bc2874610ec01c73b80, 0xe00f02602606000bc2874610ec01c73b80, 0x60a1c40c20c6000e623370060668cc61b0, 0x610fc2602606000bc2874610ec01c73b80, 0x226142312136000c9a6c60098c04c361b0, 0x826142312136000c9a6c60098c04c361b0, 0x18a14cc13c06000c622303006668cc61b0, 0x21614a3130c6000b629318126804c361b0, 0x26a14cc13c06000e623303006668cc61b0, 0x25614b8126c6000b629340126184c361b0, 0x25614a4d2536000a9aac4015880b0361b0, 0xcc145c13c060006990c04c065830361b0, 0x2781f0000c701c1e03c001c0e70e073b80, 0x6781f00000701c1e03c001c0e70e073b80, 0x1a8145c13c0600049a2c04c065830361b0, 0x8b81c0c03436460398332f0780630001b0, 0x8781f0000c719c1e03c001c0e70e073b80, 0x200f45c13c0600069b2c04c06583036180, 0x9e01c0004334660198cc3c1e0060cc61b0, 0x208b45c13c0600069b2c04c065820361a0, 0x260ff0000c701c183b073018070e073b80, 0x4331d8008600c3b03998660c0c01c73b80, 0x228b45c13c0600069b2c04c045820361a0, 0x860ff0000c719c183b073018070e073b80, 0x9187cc0043346621830c30d8660c0c61b0, 0xe00f150038070009c08711c0e70e073b80, 0x1187c10c38070009808f03c1e6030f7800, 0x2187c10c3807000b808f03c1e6030f7800, 0x604fc0e03807000ac0a709c4eb09c03b80, 0x6029c10c3807000b808f03c1ee030f5800, 0xe00f00e03807000ac0a709c4eb09c03b80, 0xa00b05c14c058021601334d065830361a0, 0xd99480d4304603061034c19866ccc61b0, 0x1d81480d4304600061034c19866ccc61b0, 0x4599480d4304603061034c19866ccc61b0, 0x5581480d4304602061034c19866ccc61b0, 0x44a1470140340636013048c18668cc61b0, 0xc199480d4304603061034c19866ccc61b0, 0xc281480d40c418360103431601e3cf7800, 0xe019080c4304603061034c19866ccc61b0, 0xc481440d40c4183019c06306066ccc61b0, 0xc4a1440d40c4603019304b18078b0319b0, 0xd00744314304603061034cd8066ccc61b0, 0xd0a1440d40c4603019304f18078b0319b0, 0xe0f24614985802038603e1c00e1c73b80, 0x2a0f24614985002038603e1c00e1c73b80, 0x460f24614985802038603e1c00e1c73b80, 0x620f24604985002038603e1c00e1c73b80, 0x8c0f24614985802038603e1c00e1c73b80, 0xa80f24614985802038603e1c00e1c73b80, 0x2a0f25814385002038c03e1300e1c73b80, 0x620f25804385002038c03e1300e1c73b80, 0xa98128c178041822180c10ce66630c61b0, 0xa80f25814385802038c03e1300e1c73b80, 0x4a9583150c4603018304818678a0319b0, 0x14a158c153046020180c4318678b0319b0, 0x181f05614305800783c003c0e1e1cf3800, 0x281f05614305800783c003c0e1e1cf3800, 0x601f05604305800783c003c0e1e1cf3800, 0x405915814c058006c21809c0e4e1d03980, 0xd00f49814184c003c1e06600e0e1c73b80, 0xe00f09804184c003c1e06600e0e1c73b80, 0x216129816604062c001304ce68630c61b0, 0xa181283160c4182c004310c9e1ec0f7800, 0x1581e0c060c0e18818730cc787830001b0, 0x10f1f8001e000f8038781e03e3e1c70000, 0x1581e0c060c0e18819c340c606030c61b0, 0xcf1f8001e003c03c00701c3e3e1c70000, 0x1581e0c060c0c60861c340c6060f0319b0, 0x16078f01830207a060f00f0781e3c31800, 0x5431e60046000f80398761c30307df0000, 0x50f1f80018000f8038781e03e3e1c70000, 0x4c31f8001e003c03c00701c3e3e1c70000, 0x5607ec000f0207a060f00f0781e3c31800, 0x14b4ac11e04063c007310c260430861a0, 0x1a94ac11e04063c007310c260620c41b0, 0x10594ac11e04063c007310c260630061b0, 0x130f4a6119843030c18741cc0c01c73b80, 0x11494ac11e040638007310c260630861b0, 0x510f4a6111843030c18741cc0c01c73b80, 0x600f4a6019843030c18741cc0c01c73b80, 0x610f4a6011843030c18741cc0c01c73b80, 0x28074ac11e04063c007010c260630c61b0, 0x29094ac11e0401bc007813038100c319b0, 0x244f02e12584c022c2276004e0e9c03b80, 0x604f02e02584c022c2276004e0e9c03b80, 0xa40f02e12584c022c2276004e0e9c03b80, 0xe00f02e02584c022c2276004e0e9c03b80, 0xa41f270133046021820f3001e1e3cf7800, 0xa40f93012384c021c2076008e0ee073b80, 0xd00f098070050c26002701db04e1d83b80, 0xe00f098070050c26002701db04e1d83b80, 0xe00f13002384c021c2076008e0ee073b80, 0x461fa0c10c0187987bf0000001e3cf7800, 0x103f02b06185302c000701c3e267d30000, 0x500f02b06185302c000701c3e267d30000, 0xd00702b06185302c000701c3e267d30000, 0x4c0fa181180303b038180603e3e7df0000, 0xd0070ac06605062c001300ce68630c61b0, 0xe0070ac06605062c001300ce68630c61b0, 0x121f016053051826000f43d801e1cf3800, 0x124f01e051850c26002749d804e1c03b80, 0x221f016053051826000f43d801e1cf3800, 0x224f01e051850c26002749d804e1c03b80, 0x604f01e051850c26002749d804e1c03b80, 0x920f016053051826000f43d801e1cf3800, 0xa20f016053051826000f43d801e1cf3800, 0xe00f01e051850c26002749d804e1c03b80, 0x121f096053051826000f41d801e1cf3800, 0x920f1a0051850c23000741cc0f01c73b80, 0xa20f1a0051850c23000741cc0f01c73b80, 0x221f096053051826000f41d801e1cf3800, 0x121f540053051826000f43d801e3cf7800, 0x221f540053051826000f43d801e3cf7800, 0xd01f540053051826000f43d801e3cf7800, 0xe00b12c06606c003600c63026064c361a0, 0x81e1f0001430399460bc1cd780630001b0, 0xe00b14c05c07800298032b01826b0361a0, 0x83919805c0780029803230582631301b0, 0x87817000acc166081a3c00c7860c0319b0, 0xe1f1c3c70f3f83f8000000001e3cf7800, 0xc381181d8380e38e39f87e000000073b80, 0x206730cccf066018030003c1e1e3cc6000, 0x667c0ccf0078000780f301801e3cc6000, 0x2a810fc00f305999e23c00c061830001b0, 0x2a070f0c0cf0661f82f0030180000f7800, 0x28670ccc30f1861f83c0000001e3cc6000, 0x2a613f003c31618198030301860c0c61b0, 0x29873c0c30f18606600c3018060c0f7800, 0xe01919805c0780023807260700e6073980, 0xe03119805c0780023807260700e6073b80, 0xe03919805c0780029813230582631301b0, 0x29e1fc0003300186600c3c1e0060cc61b0, 0x320f0781898130230307260300e1c73b80, 0x6067c0ccf0078000780f3c1e01e3cc6000, 0x2e010c3cc334198660cc3c1e0060cc6000, 0x381930cc0cf0619e03c003c1e60c0c6000, 0x6199c0ccf0078000780f3c1e0060cc6000, 0x620f0780898130230307260300e1c73b80, 0x940f07818981b0230307260300e1c73b80, 0xaa01803c0f0078199a3333198060cc6000, 0xa81980cc3c01e00678c303c1e60c0c6000, 0xb00f07818981b0230307260300e1c73b80, 0xae01003cc334198660cc3c1e0060cc6000, 0xb81900cc0cf0619e03c003c1e60c0c6000, 0xab64319030782182cc4cd800608c41a0, 0x2a964319030782182cc4cd00060cc41b0, 0x5871b01c3c079c0600c001c0e70e073b80, 0x6031981c1e07c00338601800e0e6183b80, 0x12a164319030782102cc4cd00060cc61b0, 0xa9913310cc78001e03030d0660c0319b0, 0xb991c3130c66001e0303c060060c319b0, 0x48a164c190306626022c70c186080319b0, 0x1b811c3130c66001e0303c060060c319b0, 0x1b811c0d303660118030030181e3cf7800, 0x5e0110cd0337800780c003c1e1e3cc6000, 0xd60110cd0337800780c003c1e1e3cc6000, 0xc1e164319030782182cc4cd80060cc61b0, 0x61f1541033606181a033c1401e3cc6000, 0x88b15410c36061e02800cc466080c61a0, 0x22b55413300078798a330d041830c4000, 0x2067433103378000780f3c1e0060cc6000, 0x4199433103378000780f3c1e0060cc6000, 0xde01433103378000780f3c1e0060cc6000, 0x710155403300078398a330d061830c6000, 0x88f0550c0c2618198300fc5678a000000, 0x9870550c0c2618198300fc5678a000000, 0x41870550c0c2618198300fc5678a000000, 0xe10115403300078798a330d061830c6000, 0xf10115403300078398a330d061830c6000, 0xa392540c303860460c03c140060c319b0, 0xe192540c303860460c03c140060c319b0, 0x46192540c303860460c03c140060c319b0, 0x1e614cc0f0c606001803301801e3cf7800, 0xc4192540c303860460c03c140060c319b0, 0x2a6170c00f3061981a03331980000c61b0, 0x26614cc0f0c606001803301801e3cf7800, 0x8b8140f03f01e0199a3303018060c001b0, 0x8e614330fc078001e00c00c0660c0319b0, 0xf0f4660787403b30018060c0c01c73b80, 0x130f4660787403b30018060c0c01c73b80, 0x88710b078068c13000001c0ef01033980, 0x900f4660787403b30018060c0c01c73b80, 0x80f18c07806b010600800c26d84c36180, 0x180b24c078068612006004c06d84c361a0, 0x500b24c078068612006004c06d84c361a0, 0x1819268078068c12006001c0eb01c73980, 0x5019268078068c12006001c0eb01c73980, 0xa99153073059822188010c06e600c61b0, 0x5717807605b0203818260300e1c43a00, 0x247163070c58620986038080264d061b0, 0x25917807605b0203818260200e1c33980, 0x45917807605b0203818240300e1c33980, 0xc71166071858c203840300c00e1c73b80, 0x138116c073059820180c2301806f0319b0, 0xc10f19805604f020381861c30301c73b80, 0xe00f19805e04f020381861c30301c73b80, 0x420f17806605b0203818260300e1c73b80, 0xb818cc104364619823010c066630c61b0, 0x4261163060c58620986038080264c361b0, 0xb818cc10436461982302301806f0319b0, 0x438116c063059822180c2301806f0319b0, 0xe0fb30100719c19c038301800e1c73b80, 0x1e0f8f0100761c0600c00e0700e1c73b80, 0x5c0187810183038339e07800e0e6183b80, 0x4c3187818003038339e07800e0e6183b80, 0x8a718b0100761c1e02c001c0e70e073b80, 0x980f8f0100761c1e03c00e0700e1c73b80, 0x9e0183c140358606183c3c1e01830319b0, 0x960783c140358626003c3c1e01830319b0, 0x98718f0100761c1e03c00e0700e1c73b80, 0xa03187810077000c39e078030301c73b80, 0xa9954304f0478281a004cd00060cc61b0, 0x1f813f017c040381c0380e00e0e1c73b80, 0x23f13f017c040381c0380e00e0e1c73b80, 0x2f813f017c040381c0380e00e0e1c73b80, 0x89e1cc004f0478281a0c30c781830319b0, 0x8661e0001330e1b061c330c1860c0c61b0, 0x89e1c80c4f0478281a0c700781830319b0, 0x130fa060187703830198660c0c01c73b80, 0x6007c00c30c606198330301801e3cf7800, 0x150fa060187703830198460c0c01c73b80, 0x1c0fa060187703830198660c0c01c73b80, 0x8a61c00c3301e01e1ac30301860c0c61b0, 0x8999c00ccc078001e0303319860c0319b0, 0x5616180e0c3060c01e050026064c361b0, 0x61f80cc30c607998330301801e3cc6000, 0x66780cc30c607998330301801e3cc6000, 0x181f80cc30c607998330301801e3cc6000, 0x406780cc30c607998330301801e3cc6000, 0x4a078c0c0cc6079e02c00301860c0f7800, 0x580780cc30c607998330301801e3cc6000, 0x861980cc30c607998330301801e3cc6000, 0xa981803ccc058181e03c3319860c031800, 0x12b0bc09b03d830604300c860430c41a0, 0x138f67009c730381c1f87e000000073b80, 0x6390b3098c3c6301870080c0600c319b0, 0x82b0bc09b03d830604200c860630c41a0, 0x8390b3098c3c63018600c0e0600c319b0, 0x8670bc09b03d830604000c860630c61b0, 0x9290b0c9833c1b180480309810c0f5800, 0x9390b3098c3c63018600c0e0400c319b0, 0xa390b3098c3c63018600c0c0600c319b0, 0x2b91c308cc1e61818c30c0406080319b0, 0x11a10b3098c3c631004300c860680f7800, 0x22991cc08f01581860cc00c06060cc61b0, 0x22a11f00b3015006603c03018060c319b0, 0x21290b0c983381b1804c0309810c0f5800, 0x21190bc09b039830604300c860630c61b0, 0x21a10b3098c38631804300c860680f7800, 0x23190bc09b031830604300c860630c61b0, 0x26190bc09b025830604300c860630c61b0, 0x31a10b3098c38631004300c860680f7800, 0x48290bc09a03d830184803098180c319b0, 0x140718f18cc0998981c37001860c0001b0, 0x15811e31e3002780784300ce66600c6000, 0x26610cf0cf006618630c30180060c319b0, 0x6670cf0cf007e18630c30180060c001b0, 0x7f071c1c70e381f83f0fc7070e000000, 0xc00f1f018383e03e00380e00e0e1c73b80, 0x8c0f87018383e03e00380e00e0e1c73b80, 0x3c0f9f018380e00e00380e00e0e1c73b80, 0xc1814c00c0761c1e03c001c0e70e073b80, 0x8781c000c0761c1e03c001c0e70e073b80, 0xf00101e00673c03038781e0cece0003b80, 0xc181401d0387800638c73e1f0000073b80, 0x15811e319b03062060300c08606f0319b0, 0xf80100cc00f1860783c00cc661e3cc6000, 0x560118f10cc0998199c330c1860c0001b0, 0x2867f00000f1860783c00cc661e3cc6000, 0xd40111e119803383398761cc0c00003b80, 0xd60110f10cc0998199c330c1860c0001b0, 0xd03107816600c38c399866000001c73b80, 0xc331198186030c30c1806000e0e1c73b80, 0x2e16300fc038000982c04c065830361b0, 0x7801f00000f1860783c00cc661e3cc6000, 0x8067f00000f1860783c00cc661e3cc6000, 0xa677c0053301980780c3c1801e3cc6000, 0xff01fc07f1f81f83f003c1e1e0000000, 0x381f01fc07f1f81f83f003c1e1e0000000, 0x3e017c0053301980780c3c1801e3cc6000, 0x80677c0053301980780c3c1801e3cc6000, 0x807ff0000c719c01f83f31d8e70e000000, 0x807fb30100719c01f83f31d8e70e000000, 0x8671b30100719c01f83f31d8e70e000000, 0x66750cc30f1861f83c0000001e3cc6000, 0x2f070c7031a7a5984c2c06018c0c4000, 0x286750cc30f1861f83c0000001e3cc6000, 0x22f070c7031a7a5984c2c04018c0c4000, 0x5a722508704e03000d34b0265030341b0, 0x242722508704e03000d34b0265030341b0, 0x49f615188c081b0004f6c0988680f5800, 0x109f615188c081b0004f6c0988680f5800, 0x1207615188c081b0004f6c0988680f5800, 0x2499615188c081b0004f6c0988680f5800, 0x2c09615188c081b0004b6c0988680f5800, 0xe01322508704e03000d34b026503034130, 0xe40722508704e03000d34b0265030341b0, 0xec0122508704e03000d34b0265030341b0, 0x3099615188c081b0004f6c0988680f5800, 0x5a72114870489b000d34b1805820361a0, 0x9261191087048e30009848d80460cc19b0, 0x5a72214870489b000d34b1805030361a0, 0x25812114870489b000d34b1805820361a0, 0x10e12214870489b000d34b1805030361a0, 0x31812114870089b000d34b1805820361a0, 0x42072114870489b000d34b1805820361a0, 0x45072114870489b000d34b1805820361a0, 0x11a72214870489b000d34b1805030361a0, 0x120b2214870489b000d34b1805030361a0, 0x12272214870489b000d34b1805030361a0, 0x25812214870489b000d34b1805030361a0, 0x30c12214870089b000d34b1805030361a0, 0x31812214870089b000d34b1805030361a0, 0x410b2214870489b000d34b1805030361a0, 0x42072214870489b000d34b1805030361a0, 0x45072214870489b000d34b1805030361a0, 0xc2052114870489b000d34b1805820361a0, 0xc5052114870489b000d34b1805820361a0, 0xe5012114870489b000d34b1805820361a0, 0x49f255098c4a630004f6c0068680f5800, 0x65012214870489b000d34b1805030361a0, 0xa91255098c4a63000076c0068680f5800, 0xc91255098c4a63000076c0068680f5800, 0xe09255098c4a630004b2c0068680f5800, 0x1047255098c4a630004f6c0068680c5800, 0xc2052214870489b000d34b1805030361a0, 0xc4052214870489b000d34b1805030361a0, 0x240f255098c4a430004f6c0068680f5800, 0x2c09255098c4a430004b6c0068680f5800, 0x3007255098c0a630004f6c0068680f5800, 0x3043255098c0a630004f6c0068680e5800, 0x4d1215494c4a1b0007361060e600441a0, 0x4e7215494c4a1b0007363060e600c41a0, 0x10d1215494c4a1b0007363060e600441a0, 0x10e7215494c4a1b0007363060e600c41a0, 0x1125215494c4a1b0007363060c200c41a0, 0x1143215494c4a1b0007363060a400c41a0, 0x3061215494c0a1b0007363060e600c41a0, 0x2a9460d4434181a1b3023010e020c41b0, 0x42b460d4434181a1b3022018e030c41a0, 0x6e7460d4434181a1b3023018e030c61b0, 0x103946c14704061b030c20c06980c319b0, 0x2429463144c4019a63032806086c0f5800, 0x2427460d4434061a1b0c2806098c0f6000, 0x2687460d4434181a1b3023018e030c61b0, 0x4c925408b0436300073620468600061b0, 0x408b25408b0436300073630468600061a0, 0x448925408b0436300073620468600061b0, 0x22b60558230e03800532b05026b1041a0, 0x24b60558230e03800532b01026b1041a0, 0x108fe0602600e0380047260700e6073b80, 0x6a760558230e03800532b05826b1041a0, 0x700fe0602600e0380047260700e6073b80, 0x7019e0602600e0380047260700e6073980, 0x868fe0602600e0380047260700e6073b80, 0x109560558230e03800532b0582691040a0, 0x10a760558230e03800532b05826b1041a0, 0x22b60718230e03800532b05026b1001a0, 0x118360558230e03800532b05824b1041a0, 0x422960718230e03800532b05026b1001b0, 0x302760558230e03800532b05826b1041a0, 0x303560558230e03800532b05826b1000a0, 0x804760718230e03800532b05826b1001b0, 0x10a7e0300230e03800532b05826b1061b0, 0x3027e0300230e03800532b05826b1061b0, 0x3047e0300230e03800532b05826b1061b0, 0x46a1e0300230e03800532b05826b1061b0, 0x50a1e0300230e03800532b05826b1061b0, 0x7021e0300230e03800532b05826b1061b0, 0x8047e0300230e03800532b05826b1061b0, 0x86a7e0300230e03800532b05826b1061b0, 0xb027898181c0e0380053230582631301b0, 0xb039898181c0e0380053230582631301b0, 0x1079e00c13010626003c3c198060c319b0, 0x15902b180710c2c00787800e061c33980, 0x81f9e00c13010626003c3c198060c319b0, 0x8261e00c13010626003c3c198060c319b0, 0x105902b180710c2c00787800e061c33980, 0x10f102b180710c2c00787800e061c33980, 0x94479240063509a60103700585831061b0, 0x30c102b180710c2c00787800e061c33980, 0x43f102b180710c2c00787800e061c33980, 0xb08102b180710c2c00787800e061c33980, 0xb08302b180710c2c00787800e061833980, 0xb08702b180710c2c00787800e061033980, 0x574c6149840394c2071810ec07d40000, 0x794c3148c40994621318126c07c30000, 0x53f4c6149840394c2071810ec07df0000, 0x5614c3148c40994621310126807cf0000, 0x104f4d814e04039602070610e306183b80, 0x10594c614984039482071810ec07d30000, 0x801f22c0154407b8003c30d0618a031800, 0x25314c6149840394c2071810ec07df0000, 0x98753013c00079e630c00c0660c0f7800, 0x38091541c030781842083c1401830319b0, 0x41891541c08078181a033c140060cc61b0, 0x42891541c08078181a033c140060cc61b0, 0xc01f53013c00079e630c00c0660c0f7800, 0xc21953012c00079e630c00c0660c0f7800, 0xe6154c10f01018798c3331980000c61b0, 0x2a6154c10f01018798c3331980000c61b0, 0x61f4cc1f00007819833301801e3cc6000, 0x6674cc1f00007819833301801e3cc6000, 0xc01f4cc1f00007819833301801e3cc6000, 0x3875701cc0007981a033301860c0f7800, 0x6875701cc0007981a032301860c0f7800, 0x7875701cc0007981a030301860c0f7800, 0x481957018c0007981a033301860c0f7800, 0x66780cd3c0007867bc30301860c0c6000, 0xa78180cd3c0007867bc30301860c0c6000, 0x7e10298055181a982c003018122895000, 0x60705a0055181a982c0030081e0875000, 0x6a305a0055181a982c0030081e0875000, 0xa610298055181a982c003018122895000, 0xa1705a0055181a982c0030081e0875000, 0x21e90298055181a982c003018122895000, 0x28690298055181a982c003018122895000, 0x460505a0055181a982c0030081e0875000, 0x464505a0055181a982c0030081e0855000, 0x4a1505a0055181a982c0030081e0875000, 0x4a5105a0055181a982c0030081e0875000, 0x4a5505a0055181a982c0030081e0855000, 0x501505a0055181a982c0030081e0875000, 0x685105a0055181a982c0030081e0875000, 0x701105a0055181a982c0030081e0875000, 0x68b0684154186281ac00c00038a0219a0, 0x207915414c058001e02c0cc46668c001b0, 0x20b915414c058001e02c0cc46668c001b0, 0x407915414c058001e02c0cc46668c001b0, 0x423915414c058001e02c0cc46668c001b0, 0x278114c140c4181e02c00f018060c319b0, 0xf0010684154186281ac00c00038a0219b0, 0x43e114c140c4181e02c00f018060c319b0, 0x478114c140c4181e02c00f018060c319b0, 0x2819e1004a01c030c1401800eb01c73980, 0x8c19e1004a01c030c1401800eb01c73980, 0x7f0a6025418630183c080664eac00000, 0x43f0a6025418630183c080664eac00000, 0x47f0a6025418630183c000664eac00000, 0x799303cf0c1e60600c000c0660c0f7800, 0xc070a6025418630183c080664eac00000, 0x10790a6025418630183c080664eac00000, 0x1e19303cf0c1e60600c000c0660c0f7800, 0x20670a6025418630183c080664eac00000, 0x30610a6025418630183c080664eac00000, 0x61f01980553018e190c3c060182095000, 0x42b08a82151e032188c0001e60c055000, 0x59f08a82151e032188c0001e60c055000, 0xc8708a82151e032188c0001e60c055000, 0x228901980553018e190c3c060182095000, 0x238101980553018e190c3c060182095000, 0x111908a82151e032188c0001e60c055000, 0x201f08a82151e032188c0001e60c055000, 0x430501980553018e190c3c060182095000, 0x280708a82151e032188c0001e60c055000, 0x301908a82151e032188c0001e60c055000, 0x4c0501980553018e190c3c060182095000, 0xe30101980553018e190c3c060182095000, 0x181f303ccf079800000030d861830f7800, 0x1987303ccf079800000030d861830f7800, 0xc01f1501c0006198623030d061830f7800, 0x1aa18541c00078101a0c3c140060cc61b0, 0x22a18541c00050181b0c3c140060cc61b0, 0x2a818541c00058181a0c3c140060cc61b0, 0xb0190541830260181b0c3c140060cc61b0, 0x2661050d80326018633030d001830f7800, 0x45418541c00078181b0c14140060cc61b0, 0xc419050d80326018633030d001830f7800, 0xc819050d80326018633030d001830f7800, 0xc921050d80326019830c30d0040c0c61b0, 0xcc19050d80326018613030d001830f7800, 0xc0470541c00078181b0c3c140060cc61b0, 0xc1410541c00078181b0c3c140060cc61b0, 0x10a7055180c2181c00c30cc4678a0001b0, 0x22291541830260181a0c3c140060cc41b0, 0x26191541830260181a0c3c140060cc61b0, 0xcc01055180c2181e00c30cc4678a0001b0, 0xcd01055180c2181e00430cc4678a0001b0, 0x41f2940f0010780783320198668cc6000, 0xc01f1d00f0016606600f0c160060cf7800, 0x61f23303cc1879983f000000060cf7800, 0x119923303cc1879983f000000060cf7800, 0xc01f2940f0010780783320198668cc6000, 0xab014ce0311e01e130301986680001a0, 0x88b014ce0311e01e130301986680001a0, 0x860723303cc1879983f000000060cf7800, 0xc0b014ce0311e01e130301986680001a0, 0x82e1203c03f07999833c30d06183000000, 0x838720f00fc0679e03f003c18000031800, 0x7870d30b0c1780783c3000601800319b0, 0x1e7c330133481a7810f33d800000c6000, 0x21fc40c0cc3062c60436c08006c0f7800, 0x5581ab0140c4218980730cc9e1e00c6000, 0xab8f0103c0e1b661330cc186080001a0, 0x2a98f0103c0e1b661330cc106080001b0, 0x6a18c310f0087b1e1c320c40183031800, 0x34818cc10cc099a1e1c320c1860c0001b0, 0xc0788f01c367818790c30060183031800, 0xb818e3007379806780f10c066000c6000, 0xb818e30c4379804600c10c0660c0f7800, 0x207f83e0c077e001c0380fc7e0e1c00000, 0x2e0188f01c347818780f30060183031800, 0x607183e0c077e001c0380fc7e0e1c00000, 0x7f263118c421a1804f0fc8666c000000, 0x2fc0500c31818a7ab31316018c0c4000, 0x8057c0500c31818a7ab31316018c044000, 0x5f061c60714fab389858030c06100000, 0xc0f2e615e010fa338181800e0e6180000, 0x781390d68c0b98de1300c0000630001b0, 0xc381381d6380e38fc1c070000000073b80, 0x2a7e02840521826030014d5826b0360a0, 0x2a7302980521806030014d5826b0360a0, 0x8a7302980521806030014d5826b0360a0, 0x180b302980521806030014d5826b0360a0, 0x1815302980521806030014d5826b0360a0, 0x1827302980521806030014d5826b0360a0, 0x1227e02840521826030014d5826b0360a0, 0x300be02840521826030014d5826b0360a0, 0x3207e02840521826030014d5826b0360a0, 0x7015e02840521826030014d5826b0360a0, 0x7205e02840521826030014d5826b0360a0, 0x34070a6022c21624c3001010ec01c33980, 0x61070a6022c21624c3001010ec01c33980, 0x60313060c2561186030014d5826b1021a0, 0xf0070a6022c21624c3001010ec01c33980, 0x84b610423121624c3001210ec01823180, 0x80473060c2561186030014d5826b1021a0, 0xc90d610423121624c3001210ec01823180, 0xa00b3060c2561106030014d5826b1021a0, 0xc91d610423121624c3001210ec01823080, 0x600bb8001507800198cc3c140060cc61a0, 0xa00bb8001507800198cc3c140060cc61a0, 0x8587c0c02c34660198f30f1f80000001b0, 0x9581c0c02c34660198f30f1f80000001b0, 0x601fca40160610061b0c10d061830f7800, 0x6521ca40160610061b0c10d061830f7800, 0x801fca40160610061b0c10d061830f7800, 0x1d218a40d4061800180c08c6658f0001b0, 0x1f818a40d4061800180c08c6658f0001b0, 0x406b8a40d40618041a0c08c6658f0001a0, 0x7f15c00f319e01f80f30d06183000000, 0x600b8a40d40618041a0c08c6658f0001a0, 0xae115c00f319e01f80f30d06183000000, 0xa00b8a40d40618041a0c08c6658f0001a0, 0xd6115c00f319e01f80f10d06183000000, 0x7f8ac100f618061b0c10d6618f000000, 0x7f0ac017001f879b3c10d06183000000, 0xc01f0ac017001f879b3c10d06183000000, 0x5f015c02f0c3b0389858030c02100000, 0x683128414522a207b000f10438a021800, 0x53f015c02f0c3b0389858030c02100000, 0x987128414522a207b000f10438a021800, 0x2e149044150ca0b83c0048065030341a0, 0x3a149044150ca0b83c0048065030341a0, 0x65949044150ca0b83c0048065030341a0, 0x70949044150ca0b83c0048065030341a0, 0x19a1128414522a007b000f10418a021800, 0x8e149044150ca0b8380048065030341a0, 0x2253128414522a207b000f10438a021800, 0x150b49044150ca0b83c0048065030341a0, 0x2603128414522a207b000f10438a021800, 0x4871128414522a207b000f10438a021800, 0x4961128414522a207b000f10418a021800, 0x5961128414522a007b000f10418a021800, 0x28e149044150c20b8380048065030341a0, 0x465149044150ca0b83c0048065030341a0, 0x46c149044150ca0b83c0048065030341a0, 0x46d149044150ca0b83c0048065010341a0, 0x64c149044150ca0b83c0048065030341a0, 0x64d149044150ca0b83c0048065010341a0, 0x66d1490441504a0b83c0048065010341a0, 0xa750c12050853051054c18026b0360a0, 0x22750c12050853051054c18026b0360a0, 0x4a750c12050853051054818026b0360a0, 0xca750c12050853051044818026b0360a0, 0x2ca750c12050843051044818026b0360a0, 0x2d8150c12050853051054c18026b0360a0, 0x318150c12050853051054c18026b0360a0, 0xd18150c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def T18 : List ℕ := [0x5f81207fc00003f7e001f83f0fc7e7efc00000, 0x1ff01ff03fc0ff07f87f8ff3fdfe000000000, 0xf0017f811f0003f01f81f83f0fc7e7efc00000, 0x87817f81f00003f01f81f83f0fc7e7efc00000, 0x8f817f81e00003f01f81f83f0fc7e7efc00000, 0x807f607fc000fc07e001f83f0fc7e7efc00000, 0x80ff40ff8001f8003f83f87f1fcfefe0000000, 0xf001307f00fc03f3e03e003f0fc7e7efc00000, 0xf801383f007c01f1f01f03e007c3e3e7df0000, 0xf00180ff1e0007f03f83f87f1fcfefe0000000, 0xf801c07f0f003c001f81f83f0fc7e7efc00000, 0xfc011c3f007c01f00f8f01e07803e3e7df0000, 0x9f81207fc00003f7e001f83f0fc7e7efc00000, 0x8f0180ffe00007f03f83f87f1fcfefe0000000, 0x9f0180ffc00007f03f83f87f1fcfefe0000000, 0x7f0140ff81fc00003f83f87f1fcfefe0000000, 0xfe0101ff03fc0ff07f87f8ff3fdfe000000000, 0xff0180ff000007f03f83f87f1fcfefe0000000, 0x41c18e016381f0000f80f81f07c3e3e7df0000, 0x66019e01838001f67000f81f07c3e3e7df0000, 0x9f81807fc00003f7e001f83f0fc7e7efc00000, 0x3e01a1c19c0081f00f87001f07c3e3e7df0000, 0x1f80007810f0203f01f81f83f0fc7e7efc00000, 0x1e000007f00fefc07e001f83f0fc7e7efc00000, 0x1f0000f811f0203f01f81f83f0fc7e7efc00000, 0x1c0003f0001fe07f83f83f87f1fcfefe0000000, 0x407f3f81e0007c001f81f83f0fc7e7efc00000, 0x807f3f81e0007c001f81f83f0fc7e7efc00000, 0x8f81407fe0007c001f81f83f0fc7e7efc00000, 0x8f81807fe0007c001f81f83f0fc7e7efc00000, 0x6073181d80080f0078981f03c0181e3cf7800, 0x67c1183ff00001f00f9f03e007c3e3e7df0000, 0x87c1183ff00001f00f9f03e007c3e3e7df0000, 0x407f3f81f0003c001f81f83f0fc7e7efc00000, 0x807f3f81f0003c001f81f83f0fc7e7efc00000, 0x8781407ff0003c001f81f83f0fc7e7efc00000, 0x87c1803ff00001f00f9f03e007c3e3e7df0000, 0xe007e0613c003c06060780f003c1e1e3cf7800, 0x30c1903fd8001e000fbc001f07c3e3e7df0000, 0x801f81e13c0133366601983333198060cc6000, 0xa819e0610f00b0c580261b3000c0678f0319b0, 0xae01f80103c01330199660cc0cd98060cc61b0, 0x4e01780183c00030e191e03c30c781830319b0, 0x603f1fc1f8001e00f000f81f07c3e3e7df0000, 0x83c1603ff8001e00f000f81f07c3e3e7df0000, 0x4f013b01b60107000793807003c1e1e3cf7800, 0x1c314cc159e11984038f01806000e0e1c73b80, 0x1f01730176604781038038071e0c0c01c73b80, 0x17814d817b0183808380390701c7070e073b80, 0x3e0159813f0033807c01c03801c0e0e1c73b80, 0x2e17801cf00013016069b2c04c065830361b0, 0x71e10e1ffc0000f0078078f03c1e01e3cf7800, 0x701e701fe03e7003803800f03c1e01e3cf7800, 0x5f013f01be0107000783807003c1e1e3cf7800, 0x1e01861f33c153356600180c0c180060cc6000, 0x7e007e01fc0200f0078078f03c1e01e3cf7800, 0x121c0d800407c3e078000fc1f87c3e3e7df0000, 0x13000007e60ff83fbe03e003f0fc7e7efc00000, 0x807f307fe00003f3e03e003f0fc7e7efc00000, 0x1f000007e00fe03fbe03e003f0fc7e7efc00000, 0x59815701b6010302c601e2030f08606f0319b0, 0x516154c1a78100c2f020621363026064c361b0, 0x52615419a0f10c021e2603033c198060c319b0, 0x4a815181803d030261a19a0c3cd661830c6000, 0x140e0bc00803d980007c07df07c01e1e3cf7800, 0x51314c31b0610601cc1b01e001c0e0e1c73b80, 0x13800003e707fc1f9f01f03e007c3e3e7df0000, 0x803f383ff00001f1f01f03e007c3e3e7df0000, 0x42875807ac0d03026187830c3c1601830c61b0, 0x1f800003e007e01f9f01f03e007c3e3e7df0000, 0x20590f01946126048824386001c0ef01c33980, 0x55814b818f01038660083a070e0700e1c73b80, 0x3e00e600238041f00f80f8e007e3f3e7df0000, 0x70c0bc00078078000fc0fc1f07c3e3e7df0000, 0x121c09e00838101f78000fc1f87c3e3e7df0000, 0x61e0f8000f0000f807c1f83f0fc7e1e3c00000, 0x7800607fc0fe3c01e001f83f0fc7e7efc00000, 0x807f607ff0003c01e001f83f0fc7e7efc00000, 0x1f800007f00fe3c01e001f83f0fc7e7efc00000, 0x28b02e13301b00069809b130b0105820361a0, 0x30b02e13301b00069809b130b0105030361a0, 0x50b02e13301b00069809b130a0185030361a0, 0x7c00cf00203c00f0c783800f83ee0e03cf7800, 0x861f0e1f30c1b002078078c03c1e01e3cf7800, 0xc01f0e1f30c1b002078078c03c1e01e3cf7800, 0x2e1c0273301b00069809b130b0185830361b0, 0x7980de00031c007183803c078e07070e073b80, 0xc01f481f30c1b002078078c03c1e01e3cf7800, 0x58079861430d0f01861e03c00cc661830c61b0, 0x3e01e60110cc8cc0660198cc3c1e0060cc61b0, 0x5f00f300083c00f23803800f1c01f1f3cf7800, 0x6a015601803c0f0119a198cc33198060cc6000, 0xaa015601803c0f0119a198cc33198060cc6000, 0x1581c08706318303062061c340c6060f0319b0, 0x140e03f00863de00007c07c0f03ce0e03cf7800, 0xc0f0fc00001e00780f80f9e07803e3e1c70000, 0x7c001c3f387e01f00f8f01e07803e3e7df0000, 0x803f1c3ff80001f00f8f01e07803e3e7df0000, 0x1fc00003f007e01f00f8f01e07803e3e7df0000, 0x50b02e1604d3c001626032c048065030361a0, 0xb900c72f01cc0089809a2c04c585801001b0, 0x2f01872c0dc030a60262b01316018c0f4000, 0xf00ec3c00062018bc03c00781e00e0e1c73b80, 0x82b0781c10c73049834604200c186630c41a0, 0x28290781c13073049034184803006780c319b0, 0x1c3800c70601f807be03e000701c7070e073b80, 0x443f243f38014604c000f81f7803e3e7df0000, 0xc03f243f38014604c000f81f7803e3e7df0000, 0x7c00a0c09e0001f00f8f001f87e3e3e7df0000, 0xc03fa03f38014604c000f81f7803e3e7df0000, 0x50c0a0c09e0001f40fbc001f87e3e3e7df0000, 0x443f243f29814604c000fa1f6003e3e7df0000, 0xc03f243f29814604c000fa1f6003e3e7df0000, 0x50c0acc0860001f40fbc001f87e3e3e7df0000, 0xa03f443f29814604c000fa1f6003e3e7df0000, 0x7c00607fc0fe1c00e001f83f0fc7e7efc00000, 0xa06046600c3d00f660187f0fb01801e3cf7800, 0x861f0e1f50c0b30187a078c0301801e3cf7800, 0xb86046600c3d00f060187f0fb01801e3cf7800, 0x233183c13860e787300039806000e0e1c73b80, 0x2cc198c10e60f984cc00380701cc0c01c73b80, 0x173000ce0983c070307f07d806001e1e3cf7800, 0x7e100ff0fc03f003f83f87f03c1e1e0000000, 0x180fc00f1f018383e01e003801c0e70e073b80, 0xf00ecf8000e2038b1c31c00701c7e7efc00000, 0x1300ec38018e2638b1c31c00701c7e7efc00000, 0xc01f07e10fc03f003f83f87f03c1e1e0000000, 0xc3c0fc0000620188c38c39f87e000001c73b80, 0x71c0703fe07e70038038001f07c3e3e7df0000, 0x31312c3170613980039b01e001c0e0e7df0000, 0x32612c6170c0c3c0661019033319866cc001b0, 0x11991c19363158c5218180436c08606c0f7800, 0x1800000fefe0007f83fc3f87f1fcfefe0000000, 0x80ff20ffc00007f7c003f87f1fcfefe0000000, 0x1e00000fe3e0007f83fc3f87f1fcfefe0000000, 0x13000cf0001fe07f83f83f87f1fcfefe0000000, 0x80ff40ffe00078003f83f87f1fcfefe0000000, 0x1f0000f0001fe07f83f83f87f1fcfefe0000000, 0x10700f80001fe07f83f83f87f1fcfefe0000000, 0x80ff40ff8e01c0003f83f87f1fcfefe0000000, 0x3ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0x103c03c007f83fe080f80f81f07c3e3e7df0000, 0x19c116c139806674fc0039182600e0e0003b80, 0x11e11c6136c05bc539806043630860630001b0, 0x214320a944312036000e1a3c7006038a0219b0, 0x814320a944312036000e1a3c7006038a0219b0, 0x814340a944312036000e1a3c7006038a0219b0, 0x274126a14cc13c06000e623303006268cc61b0, 0x258925614b812636000b1a9c401380660c19b0, 0x250b25614a4d2536000a9aac4015880b0361a0, 0x200f0cc145c13c060006990c04c06583036180, 0x200f0cc145c13c060006e10307018460cc1980, 0x208b0cc145c13c060006990c04c065820361a0, 0x82e19861c0004c3586061b0c30d061830f7800, 0x2215208b45c13c0600069b2c04c025820360a0, 0x19e0020668331c30186061cc3b0d8660c0c61b0, 0x2b801d80e3004381038838070e0700f1e73b80, 0x1f01cc0e1805181438438874610e001e7bb80, 0xd141d0a1440d40c4603019304f18038b0319b0, 0x4b30a430b6010070f013c26001c0f0f1c73b80, 0xaa21a98128317804062380031c0d8780c319b0, 0x4bc0a130b1810071b01cc21801c0e0e1e7bb80, 0x405304a958315044603018304818678a021930, 0xac021b0b0603c078001380709c0e4e1d83fc0, 0xe00f601f05604305800783c003c0e1e1cf3800, 0x4063405915814c058006c21809c0e4e1c03180, 0x1cc02c309e000780f00cc00781e0e0e1c73b80, 0xa221a181280d6034062c00701c0c66630c61b0, 0x10780c060403dc0c078181f038f0781e3c31800, 0x2b81178183c180c101a0183c0f0781e3c31800, 0x280701a94ac11e04063c007010c260620c41b0, 0x290301a94ac11e04063c007210c260420c41b0, 0xa40f244f02e12584c022c2276004e0e9c03b80, 0x4f8098608f010304079e000f03e1f1e3cf7800, 0x1278090709b01038403b6010701c700f1e73b80, 0x13c038c0a061360043803b1821c0e301e7bb80, 0xe00fd00f098070050c26002701db04e1d83b80, 0x13c038c0a1e1300043803b1821c0e301e7bb80, 0xd007e0070ac06605062c001300ce68630c61b0, 0x601f121f016053051826000f43d801e1cf3800, 0xe00f121f016053051826000f43d801e1cf3800, 0x224f124f01e051850c26002749d804e1c03b80, 0x604f124f01e051850c26002749d804e1c03b80, 0xe00f124f01e051850c26002749d804e1c03b80, 0x501f221f016053051826000f43d801e1cf3800, 0xd00f221f016053051826000f43d801e1cf3800, 0x504f224f01e051850c26002749d804e1c03b80, 0x604f224f01e051850c26002749d804e1c03b80, 0xd00f224f01e051850c26002749d804e1c03b80, 0xe00f224f01e051850c26002749d804e1c03b80, 0x33028f0a1e1300043a43b0021c0ec01e7bb80, 0xa20f604f01e051850c26002749d804e1c03b80, 0xe00f604f01e051850c26002749d804e1c03b80, 0x2f02980a301318013a13b1809c0e4e1c03fc0, 0xa20f920f016053051826000f43d801e1cf3800, 0x2f02980a361300013a13b1809c0e4e1c03fc0, 0xe00f920f016053051826000f43d801e1cf3800, 0xd00fa20f016053051826000f43d801e1cf3800, 0x3f028f0a1e1300043a43b0021c0e001e7bb80, 0x221f121f096053051826000f41d801e1cf3800, 0x501f121f096053051826000f41d801e1cf3800, 0x601f121f096053051826000f41d801e1cf3800, 0x37002830a0611e0003a039e01e00f0f1c73b80, 0xa20f920f1a0051850c23000741cc0f01c73b80, 0xe00f920f1a0051850c23000741cc0f01c73b80, 0xd00f121f096053051826000f41d801e1cf3800, 0xe00f121f096053051826000f41d801e1cf3800, 0x37002830a661060003a039e01e00f0f1c73b80, 0xd00fa20f1a0051850c23000741cc0f01c73b80, 0x12c02980a361300013a03b1809c0e4e1d83fc0, 0xd00f221f096053051826000f41d801e1cf3800, 0xae002e60a0c13c0007a078c003e1f1e3cf7800, 0x802f8187f00014c0279580b313d6618c0c4000, 0x1e1800a0604cca0c11e099a3c30d9861c2001b0, 0xe015e00b12c06606c003600c63026064c360a0, 0x80b986197000acc1660982c30c1866080319b0, 0x29862e06f00c14c0061580301316018c0c5833, 0xe015e00b14c05c07800298032b01826b0360a0, 0xfe10e1f1c3c70f3f83f8000000001e3cf7800, 0x300fc00f26616600cc33001f07ccece6180000, 0xcc0ef07007021c08e38e39f87e000000073b80, 0x606606670ccef0078000780f301801e3cc6000, 0x186619e0f300033819d8030003c1e1e3cc6000, 0x2a1926190f300fc0781e1ac30c0600000319b0, 0x60670667c0ccf0078000780f301801e3cc6000, 0x2f2a810f0c0cf047999a330301860c0c4000, 0x1e6006660bccc3c47e0018c3031980102001b0, 0x34812a810fc00f305989e23c00c061830001b0, 0x55012a810fc007305989e23c00c061830001b0, 0x802b2a810f800f305999e23c00c061830001a0, 0x1986019e0f30cf05f800630c00e070000f7800, 0x34072a070f0c0cf0660f82f0030180000f7800, 0x66728670ccc30f1861f83c0000001e3cc6000, 0x666061e3c303f07e0019c33800001e3cc6000, 0x798019862f0c03318180630c0c26160c0c61b0, 0x1e0729873c0c30f18606600c3018060c0f7800, 0x4c612a613f001c31618198030301860c0c61b0, 0x6606061e3c300cc606061cc3b018060c0f7800, 0x380729873c0c30f18606600c3018060c0f7800, 0xe023e01919805c0780023807260700e6073180, 0x839e03919805c0780029803230582631301b0, 0x1e6000066300c0cc6060784f0bc1e0060cc61b0, 0x7e0129e1fc0003300186600c3c1e0060cc61b0, 0x2067186730cccf066018030003c1e1e3cc6000, 0x2a8107e10fc00f305999e23c00c061830001b0, 0x2a0707870f0c0cf0661f82f0030180000f7800, 0x2a611f813f003c31618198030301860c0c61b0, 0x61e6066b0cc0cc666180700bc1e0060cc6000, 0x56012e010c3c4334198660cc3c1e0060cc6000, 0xaa012e01083cc334198660cc3c1e0060cc6000, 0xd2012e01083c4334198660cc3c1e0060cc6000, 0x60666067c0cef0078000780f3c1e01e3cc6000, 0x2e01061f0c3cc334198660cc3c1e0060cc6000, 0x1866019ec30cc0ce065e03c003c1e60c0c6000, 0x3819186730cc0cf0619e03c003c1e60c0c6000, 0x61996067c0ccf0078000780f3c1e0060cc6000, 0x6e013e010c3c8330198660cc3c1e0060cc6000, 0xa819381920cc0cf0619e03c003c1e60c0c6000, 0xaa01601f803c0f0078199a3333198060cc6000, 0xa819606780cc3c01e00678c303c1e60c0c6000, 0x60666199c332f0078000780f3c1e0060cc6000, 0xae01061f003cc334198660cc3c1e0060cc6000, 0xb819186700cc0cf0619e03c003c1e60c0c6000, 0x1061e01e00fc0c335998663cc00201060cc6000, 0xb401aa01803c0f0078099a3333198060cc6000, 0xfc0c43037811e060390c01801c0f0f1c73b80, 0x1186607803f000cf66180640c83c1e60c0c6000, 0x6066019ec30cc0ce065e03c003c1e60c0c6000, 0x181e6066b0cc0cc666180700bc1e0060cc6000, 0xd601ae01003c4334198660cc3c1e0060cc6000, 0x15500ab64319030782182cc4cd800208440a0, 0x35100ab64319030782182cc4cc800608441a0, 0x134100ab64319030782082cc4cc800608c41a0, 0x114302a964319030782082cc4cd00040cc41b0, 0x485100ab64319030782182c44cd800608441a0, 0x485102a964319030782182c44cd00060c441b0, 0x1180e67803ce0c38e1c4600c001c0e70e073b80, 0xd190a9913310cc78001e03010d0660c0319b0, 0x1b810b991c3130c66001e0303c060060c319b0, 0x5e010a9913310cc78001e03030d0660c0319b0, 0x59810b991c3130c66001e0303c060060c319b0, 0x38189818c30033c19807833030381060c319b0, 0x840b48a164c190306626022c708186080319a0, 0x38069806c300b3019800630c303811e3cf7800, 0x59811b811c3130c66001e0303c060060c319b0, 0x59811b811c0d303660118030030181e3cf7800, 0x20669866cc00cf066018070083c1e1e3cc6000, 0x895088b15410c36061e02800cc466080c60a0, 0x2067de01433103378000780f3c1e0060cc6000, 0x6199de01433003378000780f3c1e0060cc6000, 0xe198e0663c00f00f8040780f3c1e0060cc6000, 0x987088f0550c0c2618198300fc5678a000000, 0x4187088f0550c0c2618198300fc5678a000000, 0xaa060604c0c0c30660798a33f1580000001f8, 0x418709870550c0c2618198300fc5678a000000, 0x890741870550c0c2618198300fc5678a000000, 0x319e10115403300078798a330c060030c6000, 0x2ae019e000fc1f3141981a030f018183008400, 0x86601e183030f30f98401803301801e3cf7800, 0x2a6119e170c00f3061981a03331980000c61b0, 0x29871f8173003cc18600780c00c0660c0f7800, 0x26611e614cc0f0c606001803301801e3cf7800, 0x8b8101f940f03f01e0199a3303018060c001b0, 0x8e6107994330fc078001e00c00c0660c0319b0, 0x86601e18f030330998401803301801e3cf7800, 0x83300f0e801c6603c3fc3c18060c0c01c73b80, 0x1815500b24c078068612006004c06d84c360a0, 0x1815180b24c078068612006004c06d84c360a0, 0x5015500b24c078068612006004c06d84c360a0, 0x8815500b24c078068612006004c06d84c360a0, 0x18231819268078068c12006001c0eb01c73180, 0x50231819268078068c12006001c0eb01c73180, 0xc0231819268078068c12006001c0eb01c73180, 0x2a183860b0c11031600818c34cd801932c61b0, 0x50235019268078068c12006001c0eb01c73180, 0x88235019268078068c12006001c0eb01c73180, 0x4309005717806605b020381826030061c43a00, 0x51210247163070c58620186038080064d061b0, 0x57420f17806605b0203818260300e1c43a00, 0x79422717806605b020980c23018264c301b0, 0x58210b818c3106064198620c20c06603cf7800, 0x52214381163060c58623000320c06603cf7800, 0x133c0800ef80018700c40c5e078030301c73b80, 0xa81826608cc1403460219ac000d861932c61b0, 0x2f811f813f017c040381c0380e00e0e1c73b80, 0x91e189e1cc004f0478281a0c30c781830319b0, 0x88998619e0001cc0f83019b03c006060cc61b0, 0x180066618f030003801d98330301801e3cf7800, 0x4a0707878c0c0cc6079e02c00301860c0f7800, 0x5807066780cc30c607998330301801e3cc6000, 0x100666618303c033819d98330301801e3cc6000, 0x4a0746078c0c0cc6079e02c00301860c0f7800, 0x5807406780cc30c607998330301801e3cc6000, 0x4067181f80cc30c607998330301801e3cc6000, 0x8619406780cc30c607998330301801e3cc6000, 0x118060798c03ccc05e000630c00e0760c0f7800, 0x54074a078c0c0cc6078e02c00301860c0f7800, 0x58074a078c0c0cc6079e02c00301860c0f7800, 0x100666618303cc03e01d98330301801e3cc6000, 0x865012b0bc09b03d830604100c860430c41a0, 0x2119082b0bc09b039830604200c860630c41a0, 0x118908270b0c9833c1b040600c0e06020c61b0, 0x210708390b3098c3863018600c0e0600c319b0, 0x218908270b0c983381b060600c0e06020c61b0, 0x118909270b0c9833c1b040600c0e04020c61b0, 0x212909270b0c983381b060600c0e04030c41b0, 0x55902b91c308cc1e61818c3040402080319b0, 0x16184c1878318b00818019030cd601efc08400, 0x480b11a10b309883c631004200c860680f7800, 0x314121a10b3098c38630804300c860680f7800, 0x80f31a10b0c983381b10048030981880f7800, 0x216131a10b3098c38631004300c860680f7800, 0x16184c1870f18b00818019030cd601efc08400, 0xab140718f18cc0998981c3700186080001a0, 0x2a9140718f18cc0998981c3700106080001b0, 0x82b15811e31e3002780784200ce66600c4000, 0x67819e0c33033099858630c30180060c319b0, 0x386126610cf0cf006618630c30180060c319b0, 0x67819e003f0333999d8630c30180060c001b0, 0x186706670cf0cf007e18630c30180060c001b0, 0x1f81007f071c1c70e381f83f0fc7070e000000, 0xb801f00100f04331e01818cc0f07866cc001b0, 0x30f030ce7e01e070004004781e0cece0003b80, 0x162115811e0d98c301a0180c030c0603cf7800, 0x2a2115811e0d98c101a0180c030c0603cf7800, 0x402b15811e319a03062060300c08606f0311a0, 0x40a915811e319a03062060300c08606a0319b0, 0x3078879810cc3332619e1b0c0020160c0001b0, 0x1866181e3c30cf07e00004008cc661e3cc6000, 0x2cf08f30019c6670c3bc3800802c0c00003b80, 0x1681d60113310f00878079330cd00060cc6000, 0x2678879810cc3332619e1b0c0020160c0001b0, 0xdc01d60100f10cc0998199c330c1860c0001b0, 0x33c0bcc0061d98700c40c59866000001c73b80, 0x50b02e16300fc038000982c048065030361a0, 0xd601fc0100f00cc0998199c330c1860c0001b0, 0xccc0f0c00662198b0c30c1806000e0e1c73b80, 0x1e000181e3c30cf07e00004008cc661e3cc6000, 0xf800286600cc00f1860783c00ce671e3cc6000, 0x78018067f00000f1860783c00cc661e3cc6000, 0x1f800001e0c300f01e0019c338cc661e3cc6000, 0x3e010a677c0053301980780c3c1801e3cc6000, 0xff00ff01fc07f1f81f83f003c1e1e0000000, 0x381f00ff01fc07f1f81f83f003c1e1e0000000, 0xf80028660ccc30f1861f83c0002011e3cc6000, 0x80673e017c0053301980780c3c1801e3cc6000, 0x1f800018e0ce003f81fc1f83f31d8e70e000000, 0xa066061e0c303f01e0199f33800001e3cc6000, 0x2867066750cc30f1861f83c0000001e3cc6000, 0x57002f070c7031a7a5984c2c06018c044000, 0xa066061e3c303f07e0019c33800001e3cc6000, 0x57022f070c7031a7a5984c2c04018c044000, 0x1229022f070c7031a7a5184c2c04018c0c4000, 0xe01305a722508704e03000d34b026503034130, 0x30070a91255098c0a63000076c0068680f5800, 0x1047240f255098c4a430004f6c0068680c5800, 0x4c0304d1215494c4a1b0007261060e600441a0, 0x412510d1215494c4a1b0007363060c200441a0, 0x4c0310d1215494c4a1b0007263060e600441a0, 0x106302a9460d4434181a133023010e020c41b0, 0x1065042b460d4434181a0b3022018e030c41a0, 0x2449102746c14704019b0303220188630861b0, 0x409304c925408b043630007362046860006130, 0x4095408b25408b0436300073630468600060a0, 0x4491408b25408b0436300073610468600061a0, 0x8055408b25408b0436300073630468600060a0, 0x8451408b25408b0436300073610468600061a0, 0x7019868fe0602600e0380047260700e6073980, 0x8047022b60718230e03800532b05026b1001a0, 0x8047422960718230e03800532b05026b1001b0, 0xb08343f102b180710c2c00787800e061833980, 0x9818a418810ca0c4218982434c09e7ec008400, 0x97104f4d814e04039602070610e304183a00, 0x519104f4d814e04039602070410e206183980, 0x2059104f4d814e04019602070610e306103980, 0x2099104f4d814e04019602070610e304183980, 0x418338091541c020781842083c1401830319b0, 0x2a61c60750c10f01018798c3331980000c61b0, 0x2987c01f53013c00061e630c00c0660c0f7800, 0xa7809780003cccc606001b030321960c0f7800, 0xb9809f80003c3cc186007c0f80c0660c0f7800, 0xc219c01f53012c00079e630c00c0660c0f7800, 0xa86081e02c0c0f31e18663cc0c2610000c61b0, 0xc4072a6154c10f01018798c3331980000c61b0, 0x1e1906674cc1f00007819833301801e3cc6000, 0x68703875701cc0007981a032301860c0f7800, 0xe660fe00003c00f807c19833301801e3cc6000, 0xae00e600003cc034019660cc0c1e0070ef7800, 0xa980e180003cc0340198630c30f8760c0f7800, 0x100668780003c0cf1e1999f338301860c0c6000, 0x667a78180cd3c0007867bc30301860c0c6000, 0x118668780303c0cf1e19e07c08301860c0c6000, 0x286907e10298055181a982c003018122895000, 0x7011060705a0055181a982c0030081e0875000, 0xa1706a305a0055181a982c0030081e0875000, 0x460506a305a0055181a982c0030081e0875000, 0x464506a305a0055181a982c0030081e0855000, 0x4a1506a305a0055181a982c0030081e0875000, 0x4a5106a305a0055181a982c0030081e0875000, 0x501506a305a0055181a982c0030081e0875000, 0x685106a305a0055181a982c0030081e0875000, 0x701106a305a0055181a982c0030081e0875000, 0x15810a610298055181a982c003018122895000, 0x47050a1705a0055181a982c0030081a0875000, 0x94070a1705a0055181a982c0030081e0875000, 0xd4050a1705a0055181a982c0030081e0875000, 0xd5010a1705a0055181a982c0030081e0875000, 0x474521e90298055181a982c003018122895000, 0x4a4521e90298055181a982c003018122895000, 0x158128690298055181a982c003018122895000, 0x4a4528690298055181a982c003018122895000, 0xd4054a1505a0055181a982c0030081e0875000, 0xd5014a1505a0055181a982c0030081e0875000, 0xd5014a5105a0055181a982c0030081e0875000, 0xf1014a5105a0055181a982c0030081e0875000, 0x6a34a5505a0055181a982c0030081e0855000, 0x94074a5505a0055181a982c0030081e0855000, 0x607685105a0055181a982c0030081e0875000, 0xd4054a5505a0055181a982c0030081e0855000, 0xf101685105a0055181a982c0030081e0875000, 0xc41920b915414c058001e02c0cc46668c001b0, 0xa119423915414c058001e02c0cc46668c001b0, 0xa19943e114c140c4181e02c00f018060c319b0, 0xa58143e114c140c4181e02c00f018060c319b0, 0x28232819e1004a01c030c1401800eb01c73180, 0x44232819e1004a01c030c1401800eb01c73180, 0x28238c19e1004a01c030c1401800eb01c73180, 0x3061007f0a6025418630183c080664eac00000, 0x8c238c19e1004a01c030c1401800eb01c73180, 0xe047007f0a6025418630183c080664eac00000, 0xe807007f0a6025418630183c080664eac00000, 0xf041007f0a6025418630183c080664eac00000, 0x3061043f0a6025418630183c080664eac00000, 0x3061047f0a6025418630183c000664eac00000, 0xe807043f0a6025418630183c080664eac00000, 0xf041043f0a6025418630183c080664eac00000, 0x181e1e180f303cc9e64600c000c0660c0f7800, 0xe047047f0a6025418630183c000664eac00000, 0xe807047f0a6025418630183c000664eac00000, 0xf041047f0a6025418630183c000664eac00000, 0x181f0799303cf0c1e60600c000c0660c0f7800, 0x1e190799303cf0c1e60600c000c0660c0f7800, 0x30610c070a6025418630183c080664eac00000, 0xc4710790a6025418630181c000664eac00000, 0x181e1e180f30f0cf864600c000c0660c0f7800, 0xf04110790a6025418630183c080664eac00000, 0xe0320670a6025418630183c080644eac00000, 0x421320670a6025418630183c080644eac00000, 0x505120670a6025418630183c080664eac00000, 0x2381061f01980553018e190c3c060182095000, 0x3079061f01980553018e190c3c060182011000, 0x4885042b08a82151e032188c0001e60c055000, 0x5111042b08a82151e032188c0001e60c055000, 0x115010a83c0190c11800183c30d8628a0319b3, 0xe301061f01980553018e190c3c060182095000, 0x2807059f08a82151e032188c0001e60c055000, 0x3019059f08a82151e032188c0001e60c055000, 0x11190c8708a82151e032188c0001e60c055000, 0x15190c8708a82151e022188c0001e60c055000, 0x30190c8708a82151e032188c0001e60c055000, 0x1c81228901980553018c190c2c060182095000, 0x4c05228901980553018e190c3c060182095000, 0x1c81238101980553018c190c2c060182095000, 0x4c05238101980553018e190c3c060182095000, 0x781201f08a82151e032188c0001e60c055000, 0x2807111908a82151e032188c0001e60c055000, 0x4885280708a82151e032188c0001e60c055000, 0x5111280708a82151e032188c0001e60c055000, 0x181e19e03cc0c0fe07c0000030d861830f7800, 0x1987181f303ccf079800000030d861830f7800, 0x2289e30101980553018e190c3c060182095000, 0x2381e30101980553018e190c3c060182095000, 0x181e19e03cc0cc3e61c0000030d861830f7800, 0x1e191987303ccf079800000030d861830f7800, 0xc10322291541830260181a0c3c140040cc41b0, 0x419807980c3c3301f8187f0f80000060cf7800, 0x1199061f23303cc1879983f000000060cf7800, 0x3b8079802c3030c00781823000c061f3ef7800, 0x8607061f23303cc1879983f000000060cf7800, 0x82e101e7203c03f07999833c30d06183000000, 0x8387019f20f00fc0679e03f003c18000031800, 0x419807980c3cf301f80664cc80000060cf7800, 0x8607119923303cc1879983f000000060cf7800, 0x41fc01f2940f0010780783320198668cc6000, 0xb500ab014ce0311e01e130301986680000a0, 0xc1500ab014ce0311e01e130301986680000a0, 0x599807980c3c3301f8181f0380000060cf7800, 0x82e181e1203c03f07999833c30d06183000000, 0x467801f8033ccc0678007b0c30f87000031800, 0x419e007e0cccc3061e181ac30319861c200000, 0x856182e1203c03f07999833c10d06183000000, 0x1a1858182cc03307818600f033180070e319b0, 0x181980866900d0f02078678c03cfe70000c6000, 0x15600a198840c4f009987990f33d800102c6000, 0x15302a98f0103c0e1b661330cc10208000130, 0x15500ab8f0103c0e1b661330cc182080000a0, 0x65100ab8f0103c0e1b6613304c086080001a0, 0x811302a98d0103c0e1b661330cc10608000130, 0xab0c0788f01c367818790c30060182031000, 0x2a90c0788f01c367818790c30040182031800, 0x42b0b818e3007379806780f108066000c4000, 0x14290b818ec0c4c78185003012018060c319b0, 0x202b0b818e30c4379004600c10c0660c0f5000, 0x20a90b818e30c4379004600c10c066080f5800, 0x1107809868fc0c0f1879e033000201183031800, 0x4c188c18840d03008781f9030cc607ffe00000, 0x2f8057c0500c31818a7ab31316018c044000, 0xc0e300e299d5871302c0060600c0b00183fc0, 0xaf005f061c60714fab389858030c02100000, 0x180b80606300c5335618982c00c1803880c01f8, 0x14f0c0f29e1598133ac3860600c0800003b80, 0x1590c0f2e615e010fa338181800e066100000, 0x5330a3c0207d06730c33000781e0e0e6180000, 0xc00f0c0f2e615e010fa338181800e0e6180000, 0x82b0781390d68c0b98de1200c0000630001a0, 0x781c261390d68c0b98de1300c0000630001b0, 0x7c0ebc70071c1f80e04e05c070000000073b80, 0x55902a7e02840521826030014d5826b0360a0, 0x55902a7302980521806030014d5826b0360a0, 0x145902a7e02840521826030014d5826b0360a0, 0x95902a7302980521806030014d5826b0360a0, 0x145908a7302980521806030014d5826b0360a0, 0x251908a7302980521806030014d5826b0360a0, 0xa50908a7302980521806030014d5826b0360a0, 0x14591227e02840521826030014d5826b0360a0, 0x25191227e02840521826030014d5826b0360a0, 0xa5091827302980521806030014d5826b0360a0, 0x65111227e02840521826030014d5826b0360a0, 0x54513207e02840521826030014d5826b0360a0, 0x1c050202e430d3036000a62b01316018c074183, 0x76017015e02840521826030014d5826b0360a0, 0x74117205e02840521826030014d5826b0360a0, 0x923084b610423121624c3001210ec01823180, 0x8521084b610423121624c3001210ec01823180, 0x84bc90d610423121624c3001210ec01823180, 0x84bc91d610423121624c3001210ec01823080, 0x6015600bb8001507800198cc3c140060cc60a0, 0x8215600bb8001507800198cc3c140060cc60a0, 0xa015600bb8001507800198cc3c140060cc60a0, 0xa015a00bb8001507800198cc3c140060cc60a0, 0x186601186833003307999e0fc30f870000001b0, 0x91998587c0c02c34660198f30f1f80000001b0, 0x95818587c0c02c34660198f30f1f80000001b0, 0x186601186833033307999e0fc303810000001b0, 0x194800b60c2c0303606099a030f0181efc08400, 0x801f6521ca40160610061b0c10d061830f7800, 0x6521601fca40160610061b0c10d061830f7800, 0x4075406b8a40d40618041a0c08c6658f0000a0, 0xae1007f15c00f319e01f80f30d06183000000, 0x6015406b8a40d40618041a0c08c6658f0000a0, 0xd61007f15c00f319e01f80f10d06183000000, 0xa00b406b8a40d40618041a0c08c6658f0001a0, 0xa015406b8a40d40618041a0c08c6658f0000a0, 0x6015600b8a40d40618041a0c08c6658f0000a0, 0x804b600b8a40d40618041a0c08c6658f0001a0, 0x8055600b8a40d40618041a0c08c6658f0000a0, 0xa015600b8a40d40618041a0c08c6658f0000a0, 0x2a60066630f003f067981ac30319861c200000, 0xd610ae115c00f319e01f80f10d06183000000, 0xa015a00b8a40d40618041a0c08c6658f0000a0, 0x2a60066630f003f0678e1a033301861c200000, 0x11460801ec0c0303606081a33030787ffe00000, 0x14600a6000fc33361e081a03030187ffe00000, 0x7fc01f0ac017001f879b3c10d06183000000, 0x40a9005f015c02b0c3b0389858030c02100000, 0x15e00be000fc33361e081a03030181f3e00000, 0x28e014e181d8071302cc06066040806183fc0, 0xacf053f015c02f0c3b0389858030c02100000, 0x4c210683128414522a2079000b10438a021800, 0x801d0683128414522a207b000f10438a021800, 0x22530987128414522a207b000f10438a021800, 0x141902e149044150ca0b83c0048065030341a0, 0x381102e149044150ca0b83c0048065030341a0, 0x51610987128414522a207b000f10418a021800, 0x92a10987128414522a207b000f10438a021800, 0x141903a149044150ca0b83c0048065030341a0, 0x286103a149044150c20b83c0048065030341a0, 0x381103a149044150ca0b83c0048065030341a0, 0xe5065949044150ca0b83c0048065030141a0, 0x8e1070949044150ca0b8380048065030341a0, 0x1419070949044150ca0b83c0048065030341a0, 0x2861070949044150c20b83c0048065030341a0, 0x150b065949044150ca0b83c0048065030341a0, 0xc301070949044150ca0b83c0048065030341a0, 0xd011070949044150ca0b83c0048065030341a0, 0x60c5065949044150ca0b83c0048065030141a0, 0x6832253128414522a207b000f10438a021800, 0x26032253128414522a207b000f10438a021800, 0xc045065949044150ca0b83c0048065030141a0, 0xc301065949044150ca0b83c0048065030341a0, 0x48712253128414522a207b000f10438a021800, 0x49612253128414522a207b000f10418a021800, 0xd105065949044150ca0b83c0048065030341a0, 0x51612253128414522a207b000f10418a021800, 0x71412253128414522a207b000f10438a021800, 0x801d2253128414522a207b000f10438a021800, 0x808d2253128414522a207b000f10438a021800, 0x2e1150b49044150ca0b83c0048065030341a0, 0xe0152253128414522a207b000f10438a021800, 0x8e1150b49044150ca0b8380048065030341a0, 0x4c212603128414522a2079000b10438a021800, 0x801d2603128414522a207b000f10438a021800, 0x4651150b49044150ca0b83c0048065030341a0, 0x46c1150b49044150ca0b83c0048065030341a0, 0x64c1150b49044150ca0b83c0048065030341a0, 0x6834871128414522a207b000f10438a021800, 0xc301150b49044150ca0b83c0048065030341a0, 0x26034871128414522a207b000f10438a021800, 0xd105150b49044150ca0b83c0048065030341a0, 0x9875961128414522a007b000f10418a021800, 0x3a128e149044150c20b8380048065030341a0, 0x3a1465149044150ca0b83c0048065030341a0, 0x46c128e149044150c20b8380048065030341a0, 0x8259465149044150ca0b83c0048065030341a0, 0x8269465149044150ca0b83c0048065030341a0, 0x8e146c149044150ca0b8380048065030341a0, 0x8869465149044150ca0b83c0048065030341a0, 0x141946c149044150ca0b83c0048065030341a0, 0x286146c149044150c20b83c0048065030341a0, 0x381146c149044150ca0b83c0048065030341a0, 0x826946c149044150ca0b83c0048065030341a0, 0x885946c149044150ca0b83c0048065030341a0, 0x886946c149044150ca0b83c0048065030341a0, 0x3a146d149044150ca0b83c0048065010341a0, 0x70946d149044150ca0b83c0048065010341a0, 0x141946d149044150ca0b83c0048065010341a0, 0x3a164c149044150ca0b83c0048065030341a0, 0x70964c149044150ca0b83c0048065030341a0, 0x286146d149044150c20b83c0048065010341a0, 0x381146d149044150ca0b83c0048065010341a0, 0x825946d149044150ca0b83c0048065010341a0, 0x826946d149044150ca0b83c0048065010341a0, 0x885946d149044150ca0b83c0048065010341a0, 0x8a5946d149044150ca0b82c0048065010341a0, 0x8a6946d149044150ca0b82c0048065010341a0, 0x886964c149044150ca0b83c0048065030341a0, 0x3a164d149044150ca0b83c0048065010341a0, 0x70964d149044150ca0b83c0048065010341a0, 0x141964d149044150ca0b83c0048065010341a0, 0x3a166d1490441504a0b83c0048065010341a0, 0x286164d149044150c20b83c0048065010341a0, 0x381164d149044150ca0b83c0048065010341a0, 0x70966d1490441504a0b83c0048065010341a0, 0x825964d149044150ca0b83c0048065010341a0, 0x826964d149044150ca0b83c0048065010341a0, 0x885964d149044150ca0b83c0048065010341a0, 0x8a6964d149044150ca0b82c0048065010341a0, 0x825966d1490441504a0b83c0048065010341a0, 0x826966d1490441504a0b83c0048065010341a0, 0x15900a750c12050853051054c18026b0360a0, 0x25900a750c12050853051054c18026b0360a0, 0xd1100a750c12050853051054c18026b0360a0, 0x318100a750c12050853051054c18026b0360a0, 0x514100a750c12050853051054c18026b0360a0, 0x3181022750c12050853051054c18026b0360a0, 0xd1104a750c12050853051054818026b0360a0, 0x126304a750c12050853051054818026b0260a0, 0xd110ca750c12050853051044818026b0360a0, 0x294104a750c12050853051054818026b0360a0, 0x25090ca750c12050853051044818026b0360a0, 0x25190ca750c12050813051044818026b0360a0, 0x300b04a750c12050853051054818026b0360a0, 0x304b04a750c12050853051054818026b0260a0, 0x306104a750c12050853051054818026b0360a0, 0x306304a750c12050853051054818026b0260a0, 0x2ca30ca750c12050853051044818026b0360a0, 0x318104a750c12050853051054818026b0360a0, 0x2d110ca750c12050813051044818026b0360a0, 0x320b04a750c12050053051054818026b0360a0, 0x31810ca750c12050853051044818026b0360a0, 0x50a104a750c12050853051054818026b0360a0, 0x42250ca750c12050853051044818026b0360a0, 0x42650ca750c12050853051044818026b0160a0, 0x526104a750c12050853051054818026b0360a0, 0x48610ca750c12050853051044818026b0360a0, 0x48650ca750c12050853051044818026b0160a0, 0x49810ca750c12050853051044818026b0360a0, 0x851904a750c12050853051054818026b0360a0, 0x858104a750c12050853051054818026b0360a0, 0xc0850ca750c12050853051044818026b0360a0, 0xd1810ca750c12050853051044818026b0360a0, 0xd18104a750c12050853051054818026b0360a0, 0x2272d8150c12050853051054c18026b0360a0, 0xd112ca750c12050843051044818026b0360a0, 0x12232d8150c12050853051054c18026b0360a0, 0xa1809028108d828209a41b001316618cc441b3, 0x31812ca750c12050843051044818026b0360a0, 0xd1812ca750c12050843051044818026b0360a0, 0x2215318150c12050003051054c18026b0360a0, 0x50a12d8150c12050853051054c18026b0360a0, 0x52612d8150c12050853051054c18026b0360a0, 0xc085318150c12050853051054c18026b0360a0, 0xa7d18150c12050853051054c18026b0360a0, 0x227d18150c12050853051054c18026b0360a0, 0xd1812d8150c12050853051054c18026b0360a0, 0xd2012d8150c12050853051054c18026b0360a0, 0x3181d18150c12050853051054c18026b0360a0, 0xa186902e10a182b20a26030013d6618c044003]

set_option maxRecDepth 9999 in
private def d17_0 : Ds := [
(0xfe1a1c16000f83c000f03c1e1e3cf7800,0x1071078062e40b68072c2876002c03404405401c01400c08600700663a01172d8a494400bd834b50e2044073c6c815a4314074add1621441c1a11301173c41680647b95060c828018f0c5ae001207),
(0x14e1a1c16000f82c000f03c1e1e3cf7800,0xd59070052a78062970e2897800c01401c02c03404408600700660214e3ad8f494e6439454b22b00c8d8302f74402298ee5a5808a9073254e02d91414436902083a2f610437b0106c5c1001107),
(0x1ce1a1c16000f80c000f03c1e1e3cf7800,0x41025c304354018b982de00300500700b00d011015021801c019cc95b8aa6450031ca95a9c88b001101cf1b20569083139a08062f608837b030045cd001105),
(0x2e01b0c13000781e000f03c1e1e3cf7800,0x6b00215b843c00600a00e01601e026043f8300380341d40599ee4c4a54194e3c40982c83641a173e20110438018f0c5ae000e04),
(0x43e1a6016000f833800f03c1e1e3cf7800,0x5a778f08c4105007af28b6802c03401c01400c0440540860070061189ae2418f880222020d1a9cc784407b066815cd1888c7b5c1882063a92502dd17a0c74954b73e280086d20410745ec001207),
(0x4701a46106038c33008701c0ef01c73b80,0x5b803d8103b472c03900600a01201a043f83003803189a8605ee8c00208dae4400f8b0e652e25041e922ca72293071a20189ac0220e8bc221a18f6ba11005643940983a265082d18110745ec000e08),
(0x4531a46106038c33008701d0ec01c73b80,0x4123120dc3d6418018b4c3083821581da01cb9601080300500900d021801c0198eb48150245e5039884906a104a31350c0c5cf80022431e3241c068c4863c2e8440d0880c78dd04a1a5224063b14e8ad6a380a97b8d12148e4a80c3c50b1882f6022d8390a580ee21a2f494436b00883a2f0846d12010745ec00150d),
(0x43e1a1c16000f83c000f03c1e1e3cf7800,0xe10b6897806a02207b050f4076002c03401c01400c04405408600700684ac0733dca894626902c7ba30008017b0696a1c4394c04ad8874543111ec0c5b0700226020d73ca320c448002c6c5cf001307),
(0x5431b06118023c0f02077800e0e1c73b80,0x460f7358b518a41a50209c003c02c09ad8018b5029e31a01ebcc4161dc38201cb8c7c180300500900d011021801c01ac80724ec30505201c659428130e42b8075b10a8980b225c56990c3818e504446956322ca8702264b0e0291c93296c41c620b5ca831f101cc95941074504189a162a0e7c409399052416f8812742cc08122f28c4d0a810745ec01150d),
(0x50e1a1c16000f83c000f03c1e1e3cf7800,0x4bc0315b40394b872000600a00e01601a02202a043003803425472816e8bcc1009cd2258878c821b5cc805f100c447b0316c1c020c4d7060c7c401110106b94c1bd6a4a0e6815f10104d18030745ec001008),
(0x8f01a1c16000f83c000f03c1e1e3cf7800,0x3d5b472001d0393b000600a00e01601a02202a0430038032980a71da85b125380cb4ba2c428826c0011ba2f61cce2a50c54220398ae5a588828041b1a00c1f170909580e67b9512904c180307c5cd001008),
(0xe1fa03d300207b800f03c1e01e3cf7800,0x1ac20e1cb14d005806807809803802801810c00e00c415808353131708241ac0c4c5ca08049711ab5306410d600b931628c5031e874027698e8800ad645ee000e06),
(0x121fa03d300207b000f03c1e01e3cf7800,0x62b7905800c01401c02c03403c0860070066281cf3b2026a0a6039a859c2f60c445302b4c5c03140f721b0530e20906b03131728015a5c4531e311d067b0b0045cd000c07),
(0x161fa03d300207a000f03c1e01e3cf7800,0x7187a46385bc61482c03101601a01e02600e00a006043003803418ef602058b9a110184538655a46222d815022971907801ae2c58f001104),
(0xc0e126016000f833800f03c1e1e3cf7800,0x410008a583d400300500700b00d01101e81c815021801c019cca43c09745650150e59d2f628c2081a41be0a730c75bd2053a282886463c100c5ae001005),
(0x481fa03d300207b800f03c1e01e3cf7800,0x870e28b7906000c01401c02c03403c04c086007006410d6a0b811624220112a62dcd1a0cd3958f7460010483581898b9462818f43a013b4645882053229718e8800ac6c5cf000e07),
(0x501fa03d300207b800f03c1e01e3cf7800,0x3143803972c53400600a00e01601a01e026043003803189640812c8a9c6030a8385e27342072c64328ac108801a92e8b161088044a98b7346629c107b92c4346412c207262c518ed400b0745ec000f08),
(0x1c1fa6016004078381f07c01e1e3cf7800,0x41c38a3103ca41e00b00d011015007005003021801c01802272c65221ec0804e590ac33c663a6002a1f17346412c2062a2e798b03a50f045ae000f05),
(0x5431a1e118023c2c02077800e0e1c73b80,0x460f7358b520e6290620a4003e02861c60f7358b5106941cc2094003d02829ade2dc3501d801cb82018b0c3d640c31a7c180300500900d011021801c01882d041ec5a868010ae4994b620e6010a94316e69cc03950962dcd200a4624ce3a968601ca0888d2986629d2e24568600eb498858391100c4d0b15073e20218a702d888b923105ae5418f880c74ac0483a282886d0a810745ec02140d),
(0x501fa6016004078381f07c01e1e3cf7800,0x778f2807ac4105002c03401c01400c044054086007006729a00445af724220394428ccf6088363c2e5c40a19022029cb8b1e20818f5b8881a8c74c00543e2e6886a2040b745ec000f07),
(0x8c1fa6016004078381f07c01e1e3cf7800,0x1068072e29f06d50e08470c40f2906002c03404405401c01400c0860070063208205397163c20139642b0cf19cc56a5008bdd01040c7adc440d484ba062b1b101ce62b5c98a1f000c825840c545cf001407),
(0xc01f26016004078381f07c01e1e3cf7800,0x1ea1af1e51cc00f40e60a00180280380580680880a810c00e00c062b9a70a04f4802262c6e521e40814f20d6e6b0441898053971784e64b5c083e282904a1802b7458f001106),
(0x198f8f01c0006399c33801c0e70e073b80,0x2183c63403970442401201601e02602e00a0060430038031040e60c874bd05240ca4bc116b841039632a08f394806b94f82cc91890c080ef8b9603a1cc1246a5852a039a53c104318aa800897c5cd001008),
(0x1c1fa1c16004078c01f07c01e1e3cf7800,0x2da3907c1b5438211c3d030a41e00b00d011015007005003021801c0190430ad4e0458f1040c7adc428d45399ae045106248362c0113e2e5250d818ef74405001305),
(0x500783c1300219b980cc33198060cc61b0,0x2307b9ac598a41882a4a0e001f81202cc716e1051a91cb14d00840a40e40640f402401803805807809810fe0c00e00d497c401819ab12c41514d103dc941dc0610cd2c466281ca11c284acc552c41839310256a308100c5e5011506),
(0x501fa1c16004078c01f07c01e1e3cf7800,0xd6460f72d4941cc520c41001000a03ef68022978e40f4076105002c03401c01400c0440540860070065334083adca8242203d834ad0e20c4b2302f74540298e082588745a20818f5b8851a8c72ba080458d48c445802c545cf011107),
(0x418f8f01c0006399c33801c0e70e073b80,0x62079033c03942482c01201601e00a00602602e043003803219a54aa2e7c009501a622207714802b9a60a44f50023120ef4ad8e290c0835cb4a9e21ad000b1d179c074398248d4b098aa800897c5cd001008)]

set_option maxRecDepth 9999 in
private def d17_1 : Ds := [
(0x8c1fa1c16004078c01f07c01e1e3cf7800,0x31639025c3d030a41800b00d011015007005003021801c0194c06b8ea82d8931d300150c8b5c20818f5b8851a88258c017ba2a61cb03250c045cd001005),
(0xc01f21c16004078c01f07c01e1e3cf7800,0xd78e2807a07305000c01401c02c03404405408600700641896c0c54f7006222c0162a2e784406116e515e3398ad702098b101029e41adcd608441840a73e2c5904a1802b7458f000f07),
(0x4cc1b18118013c1cc19801c0e0e1c73b80,0x8c1ee6b16a398a44a062080082050d17844b470401d53c0392b8710830f8300600a01201a022043003803520062a5a40bce05b981119a750d47321c08912b29509228f033e20290c9500ef8b9020b403621cf82c063b924629682a8a6490077c5c81882d7320b7c4054910a040d179d2522147819f10086d60030745eb01120c),
(0xc00f0f01c0006399c33801c0e70e073b80,0x860720b1eb00180298d1c700480580f40780980e40b810c00e00c85035467c16e4886c7a00b744e10058f38d6e6a0431050c5b8f1780623b00143e2e598aa6b8107c524001206),
(0x5861a0f13002199818cc3319866cc001b0,0x2307b9ac598a41882a4a0e00220101ac0240a5e718d2010c90c300b60304e1a91c700e4851c1006401803805807809810c00e00c833b5cc8151103980214c889d635092f2ae21818055980a4b02e8888c1b9a8300b1394067296311121018ae5098b1a42323808619a589d62328012be2e4a82912c102c5e601180a),
(0x383ff00001f1f01f03e007c3e3e7df0000,0x460f7358b525073148310400430401fbdd18358b5250731483104004201c1fc1c01a80abcc01e95e3963c200d00f01101301701900900700500340180182184832b04f6c40b1040b290cd63c642b4620b1f15802010d847acc56906568022645eb021505),
(0x803ff00001f1f01f03e007c3e3e7df0000,0x1ee8c1ac5a928398a4188200228200fc0d5e620b00f40540180280380480680780880980b80c810c00e00ca32096c7822168820594866b1e3215a31058f8ac010086c23d662b4411818d2b9e45906568022645eb011206),
(0x9c1380198022c0138077604e0e1d83b80,0xe78052d6006a57000c014032024087f0607207a007006208e006bd8e328857b90082e293886a8182d7c40e3950b7818e8a48313a007a9b1304627b80182a2d304436b8d0545e0000f07),
(0x11c1380198022c0038277604e0e1d83b80,0x97805257000c014024032087f0607207a00700653a1eb025d1610872bd887022b48c4a684107c5c63950b7818e8a4821ba060a9b103c4373c068362a084436b8d0545e0000d07),
(0x1be1380198023800780f7c01e1e3cf7800,0xf40452d00d5ac1a80ee005806808803802801810c00e00ca64ade063a28398a75810e4c5ec18a0d704808a9e20a9d0201eb68c41038647c0ad510628002e545ed001006),
(0xb8130c1b002460218031cc666630c61b0,0x392386b003502d03d01d00600e016043f8300380301cae6856f324432256f031d152083425607aa2e620895bc6c745402980e685703b0462b607131d1005044bd6353a2c0044e300f06c5e5000e08),
(0x48e1380198023800780f7c01e1e3cf7800,0x41e00881cbd201ebca1de00300500700b00d011021801c0198e55810e4c5ec089e080dca291a41a9ae041f1104e62a5607b22e4086453c30045ae001005),
(0x138130c1b002460018431cc666630c61b0,0xf70658470072e1807a03a00c01c02c087f060070067015ae131e9304c53b5c2642200a0895bc6c745404112f58d4e8b0062ba0712db1004837b92882e2a004466b8107c4a7000e07),
(0x83e1380198023800780f7c01e1e3cf7800,0x41a358008b5039638a1dc00300500700b00d011021801c0194c95bc0c745071054403a0f6ac620b81023da51a8c53ad207322f410436b8307c540001005),
(0x1e713301b0021c00380731d8e70e073b80,0x1ea1af1cb10d1c71ac1cf1e41871c40ce005804807809802801810c00e00c433b9a083e28094c463c0b545c91040e1a1f0234e4315405bd3173022680e37b930408706b828044ef001406),
(0xc0e1380198023800780f7c01e1e3cf7800,0x20b14c18a00440d40e40f5e812f001802803805806808810c00e00d283b1e05b6262882d201f072903280cb49dc853d841a9ae041f1104c74bd6043a2c2886453c30045ae001206),
(0x3313061b0003c043b6021c0ec01c73b80,0x7297805a77006a04207a00c014024034087f0600700620bda80416a70c020adee621a618c4f735105c4201896e6820f8850312da8041f1704627c1016ae207086173410445eb000f07),
(0x2b130c1b00078007bc003c0e1e1cf3800,0x4384bc0350393b802d03d01100600a043f83003803105d020d6d301e110c106b9445bc411c00d731e458c4f8002d5c48e189b02056e881e21bdcd2417108043740815b620788616b8900456f000e08),
(0x48713301b0021c00380731d8e70e073b80,0x29e41e01c81ea1801ab0e00300500900b00f013021801c0180a45196f4b5cc5240f599a50b081101e71ba0443462435c183e27010c55016f4c5cc3154b7818e8a48208e0043cf1734c553d604ba2c20c48800277c5cd001009),
(0x2f13061b0006c013bc009c0e4e1c03b80,0x7b800d3b87202ac03d2b801900600a012043003803105ee30e0b4340439520419517300672de1234a7110e54240e544cc301cb7888d2846312dae341f1080437c0c16ae207082e198106c5eb000e08),
(0x731306198003c1039e01800e0e1c73b80,0x778b2006a01a05a072b60e3057097804a00c01402405203404408600700621b560541d17850903ca76c54c3082f72870599a0189d0505ed881621ac2a041f17340a7b5c242d2118c4f680305c5ca001407),
(0x12c133018181e0003b1809c0e4e1d83b80,0xa7805a97006a07a97803207200c014024087f0600700611016f19a0c734226bd66838830086d580d0745e11896e0060f8b4c3139eb341b1080436bc2683a2b004625bcd0045cd000f07),
(0x14c1306198003c0039e06600e0e1c73b80,0x1681a9dc1de01c81e80e80300501480900d011021fc1801c018823801cf2354b10dab02a0e8bc221b9600c1b17a8626c0017ba2a5886e7ad506c420001105),
(0x86713301b0021c00380731d8e70e073b80,0x20e20d20b1c720c1871c40ce004805802801807809810c00e00cc42bd8a7022b494c463c0b545c93a1c01896d24022081c343e0469c862a80b7a62e60c486b8107c4e1001106),
(0x12c13301b0006c003b1809c0e4e1d83b80,0x2d3b80352bc03d03901900600a012043f830038031040e699035a5e20b40f1adcc818417c0c352da07086d580d0745e1189cb79a0d884021b5e1341d158062740c17b620588235bc10345ae000e08),
(0x12b130c1b00078003bc003c0e1e1cf3800,0x10e00b40d52f00352d1c60ef1e81ea00f40e4ee004401802810c00e00c221ac80815af7082e5be006910310dee6920b884020ba041ada603c626c0815ba2078443041ae5116f1056d70d8f2020313e000b571238625c00d73e24088616b8900456f00130a),
(0xc0713301b0021c00380731d8e70e073b80,0x860a7805ad78f49048072e58a6800c01402402c03c04c0860070065201ec538c15a422680e34b9f0418a97ac8a74580200cf628ad72d242996a4b8117b0c552de463a29008686b8107c4e1001207)]

set_option maxRecDepth 9999 in
private def d17_2 : Ds := [
(0x17e130c1b00078007bc003c1e1e3cf7800,0x1068022658670e28e3887002c03c04c01c01400c0860070068380aa4ba267b041034645c18e79062734100c5eb089ee1900b3b6020b5e4181c95c0415806d73cb021070105cd045eb001007),
(0x1b013c0186018c00387821c0ef01c73b80,0x5a07a00c014024034087f06007006629c8c4c14f880e42a8c08a60f608686b82b8440f390a66260a7c4021bdae041710a0e62a8048262f60c2273410445eb000a07),
(0x186130c1b00078007bc003c1e1e3cf7800,0x10e00a40d401802803805807809810fe0c00e00ce8544057ba0931062734100c5eb20ded0060b8b84a4a0e66400f8944323d6183a2d010628002d7c56e000d06),
(0x1711e0198022c1138271604e0e9c03b80,0x5207206a07a57057803202a00c014024087f060070060105ea31c6e434e4281287add16044a68cd07a5c010ded0060a8b8c313940341b1784625342083e2e30c4f8002e544cd000f07),
(0x1f11e0198021c1238470e08e0e0073b80,0x1490035e41a900a54b1ac00d4ce0cf007406401802804805810c00e00c62540e16be207044d7a8f073060214cc581e88b9221a9c00c1f169ce07b9a2228a11886e81c2f6c40a001306),
(0x42c133018181e0013b1809c0e4e1d83b80,0xa78c6805af20e50978e4007a07200c014024087f060070062005eb6a86e6186232de1742206844d7acd071060189ab0060e8bcca29109040f17b0436bc2683a2b008235bc10345ae001007),
(0x3c1198186028c1438874600e301c73b80,0x1e400d4074af00f40840e401802804806810fe0c00e00d006a9e2338e11886a681107c5c1490a031deb745821aa080b9f1034437b5c082a214044353d10045cd000f06),
(0x4331306186018c043b6021c0ec01c73b80,0x1a61cf1ea1e80ab1ac1e620a14e00d50d00840f401802804806810c00e00d25201477191160c2b120107c5ae2a48061d0a744c04396f091a5488430bd608222d7044d5bd107306031d4c482058bc821a16f6ba11005005b9a323ca1104436b810445eb00140a),
(0x41e130c1b00078007bc003c1e1e3cf7800,0x43c01103902d03503d59453c00600a00e01601e0260430038033a0064a9d12bd820b5641c1cc78041780644adb07044f0408e59c6d20daf0820e8ac421916f0c0116b8646ac0283a2f090628016f0c5cd001108),
(0x9c11e0198022c1138071604e0e1d83b80,0xef00d4ee1ec1e400f406401802804810fe0c00e00ce4281287add163dc020c47814c110d4e3020f8b425231eb041d149c620b9a083e2a3086d8182a7440f000e06),
(0x486130c1b00078007bc003c1e1e3cf7800,0xa401802803805807809810fe0c00e00c2223d6e801b11906d78031741624a1473160c7c40742989040b1798821b5c08062f588647ac30745a0000b06),
(0x4c31306198003c1039e07800e0e1c73b80,0xf48778a6807206af5007ad60770e30e79f0600c014024034044086007006a72c02191e58842053d63408cd7082f6b9505a0601882d72e0a7c4021b5417c5cb80041681e3639705086f505b15ba001046d72a008bd67499804409179527430c08122f2886f6b8105c42a00140b),
(0x1b01198186028c1038074600ef01c73b80,0x681cb1e34c15c01abc801481e80300501080900d021fc1801c0184438014f3390d18948705af8c0021ba080bdb1028435410173e2068c416b910045ea001205),
(0x19811e0198021c1038070e08e0ee073b80,0x16e18f1e400f4034ef00a5c400e40d401802807404805810fe0c00e00cc42ac0c7262f4082f71c70511a0214cc581e88b923089cd040f17a862540e16be2070c227a810745a7001306),
(0x19c11e0198022c1038071604e0e1d83b80,0x2dc1de00681ab523c801e95c29201481cb8815e00300500c809021801c01844f0406651dae100ce6bd63530221b60653dd1005ee010623c0a60886a718107c5a10894d19a0f4b8021ba000bdb1328626a9e683a2100c417a8106c5c6001409),
(0x1be11e0198023810780f1c01e1e3cf7800,0x1cf12a1ec00f5e50ef005806808803802801810c00e00cc501d0b7c5cc4882e792006954329ccc02de88b9220a8106b9eb20c416a9f00390418870205ea045ae000f06),
(0xc301306186018c043b6021c0ef01c73b80,0x357a82ac79803d03901201a00a006043f830038033a9262b1f004482005eb6a86e620c74a8ac7c2202086b434317ba00518e0815ec4c4831356f441d10814522607045cc30c225bd10745a0000e08),
(0xc20730c18c0198007bc003c181e3cf7800,0x2dc3942ca34e3d41962d835801c81eb8a21a3ce21e012c067c180300700b00f021801c01802f734695a8e251d28331f0880a20b80323da98acca49507742206106d58831741e0428e9819ec044a1039eb1a5a2290ca2a0098b20e3a1878254d2c406618b04a16a880e113dcd1a571010646ade18ba02018aa4c0e08b98800180d),
(0xc20f306186018c043b6021d00f01c73b80,0x53c5b86b072c5907a869803903d4b07103b47983bc82002500600a01201a04300380310dc8581ed8a421101097b5cb30c627b9018ad2d01987824ad2440a1040e6ad287b064616093acd1028ea326057b0112086873c2b4c5a0001708),
(0xc18130c1b00078007bc003c1e1e3cf7800,0x881681a81c81eb8a19c00b00f013007005003021fc1801c018c8b684117c1c22086e6ae217c003111cd0ac1183c821b5c18017178c8d100307456f001105),
(0xc4c1306198003c1039e06600e0e1c73b80,0xd6001a05207ae20d40570b2006a05af40979f0600c0140240340440860070066381cc2be2a4114f700433b4d109cc07b10e8a889300ef625cd511020ac6e041ed228435b5c083e2151cc07952e8a88831c0e495f152083105ae041515bc0a7b9a232ce1184625bc10545ae00150b),
(0x4b01198186028c1438074600ef01c73b80,0xf2057006a072f60e2007a00c014024034087f060070061101ea1ba0443524280c77add1624855818e3c5e610daa7820e885031290d0c5ee8008c29c0982e2f308616b8104454f000f07),
(0x48e11e0198023810780f1c01e1e3cf7800,0x440e40f5ec1e50ef001802803805806808810c00e00ce628109731f15844f0406e5148d314eb031c98bd041b541041d1788a63b1607a22e48c4453c30045ae000f06),
(0x13f1b8011c041c0039f87e00e0e1c73b80,0x79062878483c01201601e02202a00a0060430038032988c7a01171d202158f3b90a325a103d63440ea114807b0c2385c83a009299f1691820b40a5bdc780c625c00153e2e688301ad4f045ae000e08),
(0xc301198186028c1438874600ef01c73b80,0x52e5857007207a02403401400c087f0600700692140733d8e8ac626bd418b910015644c0e08b8cc1882d7020f8a9042ace04c59071861135c8801517886d53c1074428000d07),
(0x3381b8011c001c0039f87e00e0e1c73b80,0xc7007207ac50f0907806b021f0600c01402402c03c04405408600700602158f3b90a324430822a7b9b05a4e8301ec2c5a401de8215ac0a4c2185b05022f72c411c00a7ba2d5a12563c066c487001307),
(0xc2071b018c029810780f4c0181e3cf7800,0xc68d78b50f60e5806a07207aa38d38e28670f2867804b019f0600c01c02c03c0860070063081ae51c8c589205b0a609c4e424c05bca889d8e620f001a2b6a4a62818e4a2275bc22700647b5315082f2381153523594c9821c704581039ea1a5a5111662b00989e0e41d0b824ca64405105cf1922d4a80c31509044f07ac646a9e18ba02014cc4c1008bd6700180f)]

set_option maxRecDepth 9999 in
private def d17_3 : Ds := [
(0xc20f198186028c14388746100f01c73b80,0x5383a85b80395187b469852c7b0f837902bc7103b449882002500600a01201a0430038031046d4bd4c438030b840425b17a820729e25b5091b0e6824ad5c4041040e6a9287986c214e9044d07ac62720017b629518eb8248a2c40c001808),
(0xc131198186028c1438874610ec01c73b80,0x18f1c90ed1cb1e90ea00f5ec00e401802804806810c00e00c416806a639f0418ec8a4ad5c004105401b56f74108039ea191a5089242ac0c71e2f3082d53d1071860021cf1888d2a829215805bcd171c62535c883e210082353c10745a800100a),
(0xc0e11e0198023810780f1c01e1e3cf7800,0x1cb18d00940f40e5ec12a001802803805806808810c00e00ce628109731f15a5680458a396065a13129d4c800c2005ea6948e40c821b9aa885f0018a75818e4c5e820daa7820e88442191ae0403153cc72b1607a22e4906253c30045ae00100a),
(0xc2711b018c021c1839070e1800e1c73b80,0x4a870463c00d52452c03553851c7b042800600a01201601e04300380359d112914c800ce4be211114600c4168de08394c494c401d0963a2b025cf08c8d328452198b03cf17200973d43234c11082353c10745a9001308),
(0xcc1b1812180f01cc19801c0e0e1c73b80,0x18d12e00f401802804806808810fe0c00e00ca8490ea801f1324a4428f033e20189b0585ee88183089cd041717b0a92214081a2f3886d60030745eb000c06),
(0x83f1b8011c041c0039f87e00e0e1c73b80,0x41a7c1b8834e19c3143c241800900b00f011015005003021801c01844b6b8717aa00014cf391c90b107425ec234d1015283980f8958d2010f398ad6052410c300362a73d653118f4022e3a4a0231e7725464296e80c2c6c402001209),
(0xb818cc108c6181a1a032301806f0319b0,0x1e120e00f52512d00e40640940840b401803805810fe0c00e00c416c409839ea38c8c301105c5e55a006790b14b06530d89591d040104199e08b0ad5a92e01c4669621598a020dcc4c50c2186b441e5880c55a18048e2e218ac22c10445c300110a),
(0xc07138011c041c0039f87e00e0e1c73b80,0x31c3c23ce0de3da00300500900b01c80f01101e815021801c019d0f498ad64404219853a1cf88124025ec29dcd418c54b1e443a2700c4b6b8307c540001105),
(0x531946126048c243a6001d0ec01c73b80,0x31c01c95601681e9da01080900d005003021fc1801c01b0e68a4af2400a2152031d6c7454110e007b8cb435cb024622c08808c4b8202e7c40d2a4803a9cc5c4c21ada0441f1704430b9a08222f5886d8216f74401000f09),
(0xbc18d81098630183a07260300e1c73b80,0x2dc2de31c39628c01cb9801e9d415a01280300500900d021801c0190a802ced63e26104697b5c85400042ccf21da961485400e66adf16044d0286473e093accc401c58a4831360953dd1004430b9a082a2f48c4d50410745e9001209),
(0x1e718f010387800638c701c0e70e073b80,0x83c03503d72c69033451c42401e01601202602e00a0060430038036840f408b021c6c5a4062b9ea89061140087ba2d384406b90f81067310a0525ab7c58311e000a1f1734e8702034b5411086d81c2f74408001208),
(0xf01946126048c24386001c0ef01c73b80,0x8c1ee6b16a4a0e62904118008c0205381002d6ac5b403903d02900600a01201a043f830038030880b7b48371909290063b98b8a80a31d24695eb618ea6448083d25230a70260a8b8c31342b441cf8802313d688022e6b0c72a8104c5e4010f08),
(0xce191c138043820798003c1e1e3cf7800,0xf60e00d40b54f001802803805806808810c00e00ce6281097297160444801a34396f29c06521d15b122081cf22e0568c432400d7062b790627ac106c5c1000e06),
(0x1701946126048c203a6001c0ef01c73b80,0x63c63803503903d2ac02101201a00a006043f830038032152051dcc5c4ce5808312605404221c00f7196868c4d8002f7450b3a8c0615e96c48312e080b9f10342313d688362e0086b681107c5c1000f08),
(0x17e191c1380438207b8003c1e1e3cf7800,0x41c29e2ca35029a00b00d011013007005003021801c018c447ac306c5c04a80829df16b0c1134105bdc820c225820373ca468c82734100c5eb000f05),
(0x2e0194c12c04182078c003c1e1e3cf7800,0xb00880f01c81ea5c01681aa9e007005003021fc1801c01882073c8b815a3430e6502098bca64954062d1171c441b9a082e2f088647ac306c5c0001005),
(0x4b818f01038660183a070e0700e1c73b80,0x2307b9ac5a928398a4188200238156054700e40658e00856f00f60a20c12d3e0c01802804805807810c00e00c416820f4b1432380a4b0e3588281040f50d905b9ab3a006638a9890c5621e48acf0010c579d915b5001046d725ea84403105ae5412f8810b380c5491d1610a6041e70a18d315ec202078b5656188b4400f89c436a82083a2f4b08532c10445e701130e),
(0x5e018f010387800638c701c0e70e073b80,0x1eb18f00e4cd00d50900a54700180280480580780980b810c00e00c04299496ade761c2d0206472e0229880525ac7c5621b5000c1d179c862bd4c82db100443041ae21d0f184500222d7b8e62bc8c5c12d880c42bd2b8820a60c47800287c5cd00120a),
(0x48e191c1380438207b8003c1e1e3cf7800,0x63803973003d02953400600a00e01601a0220260430038035250f3b2066c4a72980c5392b8a0821b5cb805f1010626b8305be200886083568711ea4b01079da68a149430e6815f100c8d10030745eb001008),
(0x53819b0103856020383841c700e1c73b80,0x6e12f00640e60a00f4cd12d009401802804805807810c00e00d076292032ca4710c50310d3be2a218a03a1ec6c54312d216c5ee80061135cb825f10082d02c6473e09290ca602078bd0740184524ae598436ac0983a2f08c4d08130745eb00110a),
(0x50e191c1380438207b8003c1e1e3cf7800,0x7a06b040072022c7905800c01401c02c03404404c086007006629d88039315a844684038ba0f5a50a030ef2b62629cc04a96874583111eb0c5b0700225820d73ca3210438002b6c5cf001107),
(0xa01f83c180c1e0219bcc0cc66060cc6000,0xc56f20b00a5a50cd1c11ac1c900848714e1050045030c7003805801807809810c00e00c0323cec6a428501e47342a5a462105a02988e1c5683a410730c4514c570041434f15a80943c6e21c2c191e0524276c587401cc516061a46403d0a0b1a749d0a60130245c300180a),
(0x223f1c01c0017008f81f07dc03e7df0000,0x4a84ac79883c01a01e01200e00a0060430038033a20a799608b1c2005e51b8864b5063c00a7ae2e614441bc090c5ae000d04),
(0x423f1c01c0017008f81f07dc03e7df0000,0xaa542563cc41e00d00f009007005003021801c019d065418e581f1089a0225ee61462005e51b8864b5073400a7b22e588a3205e9045ae000e05),
(0xc03f1c01c0017008f81f07dc03e7df0000,0xa4c60f7358b41cc520c41001201807e02ae50d60e3106803403c02401c01400c08600700663a1516016e7c022039af4914519cca639107ae201040d2912f5b868398105b98f8a8400bca3710c9690451802d4c5ee010e07),
(0x607fcf00c0060001f83f0fc7e7efc00000,0x41e00cbd629a00f01101301700b00900700500301b4018018219d0a4b16d8b81031482685ee8806a3a4104396d8b0020b5e3718e4290662880e0c5af001105),
(0x807fcf00c0060001f83f0fc7e7efc00000,0x197ac01e02202602e83403601601200e00a0060430038032144f704c38b402081cf1b4a7311285400772e2d610662880e0c5af001004)]

set_option maxRecDepth 9999 in
private def d17_4 : Ds := [
(0x303fa1816000f03c001f07c3e3e7df0000,0xf4002ae41070072c3107804403405402401c01400c08600700652098f0b9b100d093020b3bdd150c457b824435801002c791cd31465191a01303173c02685857b94320ca22040f645ae001107),
(0x503fa1816000f03c001f07c3e3e7df0000,0xe4107802af4076007ad5106804403405402401c01400c0860070065111ae03d9108d283020a3bdd158c457b82443580009a1615ee50c85191a01303173c400b1e4734c518c4473425645e0001207),
(0x207f83c1c001e001f83f0fc7e1e3c00000,0x83c7040397246ac41483831c01601e02602e00e00a0060430038034a90082cef74580315a121c4870c20115a448dcf329288016e7c4ec1888e784c92b404195a2019f170464688a67ba210292c800ef74568001208),
(0xc03f21816000f03c001f07c3e3e7df0000,0xd6460f72d4941cc520c41001241807e06a02ad5106804403405402401c01400c08600700684ac11329cf81d093822b33dd05082d030af72864209a3080ae8b1e008985239a678c400bd837350521443201ae0c5ec010e07),
(0x407f83c1c001e001f83f0fc7e1e3c00000,0x478023f06072e48d5882906863802c03c04c05c01c01400c086007006d004c3130ab791493820b43dd160861200af745a620cad100cf8b823111cf09925681494020c73cf15ad907a151034e9190c20b5cf894001342433dcb19483135c079a21294ce00c476a02400130b),
(0x283f938130047020fb0007c3e3e7df0000,0x1ec00560e00e56620f007806809804803802801810c00e00d073022973170514432002b6c5cf0044b795c3311a63a01052d8e8a422035c5791235946412c0f0c5ae001006),
(0x483f938130047020fb0007c3e3e7df0000,0x18b8c1ee6a928398a4188200250120fdab0055a920d007806809804803802801810c00e00cc74020a5b1d1480226b86f5a885209a3080ae8bd663a0105392b8b00112de570cc468c442b42e0456f010e06),
(0xa03f938130047020fb0007c3e3e7df0000,0x3d800aacc41600f00d013009007005003021801c01a0ec040c95aa2e0044b795c3311a741a0062d3172822035c5791235946412c0f0c5ae000e05),
(0xc03f138130047020fb0007c3e3e7df0000,0xabd801ebd241601cb5238c41a00f00d013009007005003021801c01a0e60452b63a0a28de20808b8b9a0089642b8667b4c74400c5a62e50ca4581cd0c5e2001305),
(0xa01f83c1c001e001f83f0fc7e1e3c00000,0x31a38200881ebd235629c40a00b00f007005003013017021801c0188607348a0a5e63a20e628a0345274241072ccc5152a602077b97141065688067c5c141e0e5a62033142204602bdd1698a6700623b50120c86105ae7c4a0001209),
(0xc01f03c1c001e001f83f0fc7e1e3c00000,0xe6c60f62d4941cc520c410012c1803e032e28870e4802207a07302800c01401c02c03c04c05c0860070069530113adcf82041039a679123290626b80f34425009a1219ee58ca5019cd19c8808882184a079a2e6886433c056c5c1011207),
(0x607ff0003c01e001f83f0fc7e7efc00000,0x8c1ee6b16a4a0e62906208009a0807f83e2e6b16a4a0e6290620800980607f03983c01903d79c63401e02202602e01601200e00a00603680300304328c46685ee880830880e6bc87298020b5e471566190662880e0c5af021304),
(0x807ff0003c01e001f83f0fc7e7efc00000,0x83e2e6b16a4a0e62906208009c0807f01903979c01e02202602e83403601601200e00a00604300380320ccf680418b8a0105af238ab30c61101cd790e5310662880e0c5af011104),
(0x341f380198023803800f7c01e1e3cf7800,0x3d4ac5a85b023870478423c01601a02200e00a00604300380308803531f173486281e93ba015a04408d407b62e61ccb800a97c50e001104),
(0x441f380198023803800f7c01e1e3cf7800,0x1cad841e01ebc211e00300500700b00d011021801c0184401a98f8b9a4081af10d0e4b086281e93ba015a04408d407b62e618e95bc1074505000f05),
(0x381f30c1b000780603c003c1e1e3cf7800,0x1078f68a60e08f09f06e28d48670b28f48a7802c03c04c01c01400c0860070067426002c5cf51862231c16ae2f025460410c79627298074a9707310839a004b9f12a8441b9a05862c788017308f19dab001507),
(0x481f30c1b000780603c003c1e1e3cf7800,0x3561183021982ca35241a41e00b00700500300f013021801c01a9268010c7c4a71106b7818e8b4220348f0b1cb48d2a440067b22728c827b02e6c560001105),
(0xa01f380198023803800f7c01e1e3cf7800,0x8e1c100f5ee20c20e1cb001802803805806808810c00e00c64105a072a2f618a07216f805271040a1b5c45bd84189ec0383153462231c16aa2f018eb494107c5c8001006),
(0xc01f380198023803800f7c01e1e3cf7800,0x8300357a06a00318288347b46bc00600a00e01601a022043003803101ac1912143d421a9ae231f1004c502d097414f3882050dae22dec0082f60dc42a9a2191cd0283163c821bd416822c718e95bc1074505001208),
(0xc01f30c1b000780603c003c1e1e3cf7800,0x1ab08c0cc18114c1651a920b20d005803802801807809810c00e00c64005827c5cd5b42060c89129eb4aa0c39a206a0a208dcc5bca4680a64020a730f148c827b02e6c560001206),
(0x71f380198010780798f1c0e0e03cf7800,0xf71f06f69070e28a5807af40f2907802c03404401c01400c0860070065341ae3c40c7ac221912072a2f4002f1250e51883101414a1cf58c863ae002b1f16b801521c34bd841086453c290450e001307),
(0x2e13301b00069809b130b0185830361b0,0x460f7358b5250731483104005100285c60e7ad8d41d4931483104005000245c60f7358b5250731483104005000185c60f7358b5250731483104004f0014580499c01099e00a81c81e81880e80c812803007021fc1801c01a9280082c79e25105cf3960a8a005125e70a9d140045439203be2a0802a11d0973d850292778582434a8089c93c0b1500227a80581e2e4944943c2774540041109),
(0x78f3301b00063803b070e07070e073b80,0x1078f28f68a60e20d48870b38f48a7802c02403c04c01400c086007006208c114bcee520c56c00463a2b78c414292e3c5e041c014a96373045201ec33a015b4434bd0153a27014d0591ae045ec001307),
(0x441f380198010780798f1c0e0e03cf7800,0xe58968022073078f2897807af4004b04000c01401c02c03404408600700663adae2c1ec880a76ade663a300004f0a46e5148831cb002ded8b982191c90283143c01521c34bd8411069100287454f001407),
(0x831f380198010780798f1c0e0e03cf7800,0x454b14c20e1ee1c51a81e520a005806808803802801810c00e00ca75b5c663e30018e50418f6ba2b009e148dca29106396006b9717b0207a1c44a9a310c4453c290450e001206),
(0xc01f380198010780798f1c0e0e03cf7800,0x16a8c1ee6b128398a41882002903007dcb14e00440e60a1e512f00f5e8009608001802803805806808810c00e00ca63820b731f16804f0a46e51488298e0831eb745a2191c90283143c01521c34bd841086920408745ea011406),
(0x418f3301b00063803b070e07070e073b80,0x1ed14c10b1cf00f5e41871e900a609004805802801807809810c00e00ca622e0d045cf614807b1ae8056618828525c08bce0524283b46f608c56bd6083a2c20c494040a745e7001306)]

set_option maxRecDepth 9999 in
private def d17_5 : Ds := [
(0xe1f30c1b002078078c03c1e01e3cf7800,0x460f7358b525073148310400540600fc60f7358b525073148310400530430f814b8a008ad841c3da38e3522ca3ce41e00b00f013007005003021801c018462201514b96f1002e491e33a967441a533c11730014bd63539a410883501eb4c5c1021405),
(0xc00f3301b00063803b070e07070e073b80,0x62e307b9aa4a0e6290620800ac0c00f8c1ee6b16a4a0e4198412800aa0029371043871c00d53042c81c79003d0397a4029824f8300600a01201601e026043003803290095b5f0099862b41122dcc83c43439413be29008017286f3912831480831ed74561009095398379c620a14971e2f008684b80a7c4e1021708),
(0x481f30c1b002078078c03c1e01e3cf7800,0x460f7358b525073148310400570600fbdc2d8008c1e2ca016814c1200b00700500300f013021801c019d0d880d073d858362c3a12553cc31116f4b951004400b92458caa7904f1854e5c4090052f58d4e69042005c923c6752c231100973e2b508834b82a0456f011109),
(0xc3f7801e0000f80f9e07803e3e7df0000,0x6a87882b802a03202201e01a03a01200e00a006043003803290235a9f17004733810405827a4a3208017ae2e52127800cd7458f001004),
(0xd1f2e01e000478079701c01ee03cf7800,0xd50478940b60d58c40f6887002c03401c01400c08600700641856e1281143c811bd42702285804158d0f235ca2980f61dd00a5a220d0b038317a8e6831c56822f480285b86a7b082001007),
(0x4f0167c187030030000f03c1e1e3cf7800,0x41e008b5025800300500700b00d011015019021801c0198e54b59102e0810c24635d1782011101063cae1b4a76992082e2c408838002f645cd000f05),
(0x503f78016000f00f001f07c3e3e7df0000,0x41a38c01c80ab1441e01100f00d015009007005003021801c01a1270454f33a0b28984181af885c1009cd23d8628c851880c7862e6a127800cf545cb001105),
(0xc03f7801e0000f80f9e07803e3e7df0000,0x16c1e612e00a80c80880780680e804803802801810c00e00ce648208731f16a5063b58f8b810009612918f6a8600b84329d46791283820d7b1d130ca22040b7454f001006),
(0xe1810c1cf007800638c70e07070e073b80,0x460f52507315cd20d820ac005903049c60f62d4941cc520dcd10400580300bc083d6312006a96388014c0201080300500900b00f01c81301701b021801c019c430a80e5b509011ab7944c0b8c810467035317280209dae4a1441a0e2184096c54e020e2525c36bc2623e2b2b60e030624052a71db1000e1135c91a8887340f19c91289053116e7c00c8b44341c017262d50c2a11c106c52802150d),
(0x158186318303062061c340c6060f0319b0,0x107001296006a04a44807ac2807281886803a04205206200c01c02c087f06007006203428395cf6258703d21508a86a50073423111870898801dae8bd29401cc38c24688645456674100281ac7a0e51192129951591f06006713121035d17a1220b98881e2d034417a1903c52000160b),
(0x411f2e01e000478079701c01ee03cf7800,0x5b40114a842443082c83c00600a00e01601a04300380329da97998e8c00629c106a56e63cc74c0058bd8e688645802f445ca0044f50dc42a16410dca43c3158043410015be2a71cc58012f645cd000f08),
(0xc3f81e1e0000f80f9e07803e3e1c70000,0x107107807af40e40f08720d50530b6003404402405406401400c086007006941c10699ee8b041039457910b18c22514915bdc0425a081d4e7b0c733810495a48a041039434950f2040b1148c73d43635e0825665450c681e742a0b324625942053a2f221278018e7c4cd00140b),
(0xc01f2e01e000478079701c01ee03cf7800,0x4a2307b9ac5a8e6290620800b40c01f0110216a85b04245b402982082c00600a00e01601a043003803121400918e4ac6220d6e0283143ce62820c7a5d16888342c0e0c5ea314e0825cd7c582081ca43c8558c821b9487862b008682002b7c54e011108),
(0x403f81e1e0000f80f9e07803e3e1c70000,0xf0897802a072b61f0672053105002403404401400c054064086007006d600c84ae0a79c41039434950f20c4b080af74544215c010cea3442c6c1e74a80b8a1283820d73cd1631b07991102ce9081622918e7a86311161015f17280a5bca3605a413588041e75992a00130b),
(0x500780f03c0267a6633003c1e60c031800,0x8c1ee6b168398a41882a4800b80a8038c1ee6b168398a41882a4800b60680321451c30c02903902101103d00900e00601601e026043f830038033140e53471225883bc020a46a8ad2a6c00f320ac38963400247c5c75a0ef18a014900b0a04403dd138c8342c41838f101d0b200500c5e3021208),
(0x131fa1c07804c7b0000f03ce0e03cf7800,0x23070072062f69f06b40c2907895002c03404405401c01400c086007006629c116b94c82c20430434b8af20c891040f7450c1002c7a5c32910729810531ae8ac23208097222c7a1207b08a12c23001407),
(0x501fa1c07804c7b0000f03ce0e03cf7800,0x359183dcb5250731483104005e0280f808b0a3da1d8310018c1000b00d007005003011015021801c0190691040f7450c82d458b5064bcea5c1a533c1141ce53020a635d15880163d2e19488394c0829cd64563110294381163d0903d84509611886820029745ec011109),
(0xc00f01e1e0000f80f9e07803e3e1c70000,0xf7460d62d4941cc520c410017c1801f183dc62b58b51069408270017400a26530e4055002af4001af6102007a07205b051f0600c01402403404405406408600700642b802199678856a78062615b108041728af1a1640816f20d4e61443088ab53811790a403963308ea08c4b2840a745e4021707),
(0x831fa1c07804c7b0000f03ce0e03cf7800,0xd70072062c40f69f06b40c2906095002c03404405401c01400c08600700601858f43845224c501d6a641c869cd02a96c03a2d4bd0020d415c447336002a9915b823208097222c7a1207b08a12c23001407),
(0xc01f21c07804c7b0000f03ce0e03cf7800,0xf68b78c28960022c4006207304002c03401c01400c0440540860070067314116b16e8284323c297022c414c76c6005b98a0044e411832a5e220c290391163d0903d8450961188644b828645e0001307),
(0x1c3ff80001f00f8f01e07803e3e7df0000,0x2307b9ac5a928398a4188200308200fe0f8b9ac5a928398a4188200300070fe0f00c5e600540f40e5ca18d00680780880a80b80480380280180da00c00c10d6a03041691c618c452280f5c42c399a08256f539030880a5bca6230835942063e2a1018b5144d23823021506),
(0x803ff80001f00f8f01e07803e3e7df0000,0x41f17358b525073148310400620401fb1a00a818c1400300500700900d00f01101501701b021801c01a9606146d0b8445a80c105a4718630880a5bca623062291407ae216106b2840c7c542011105),
(0x2e1604d3c001626032c04c065830361b0,0x460f7358b5250731483104006300285c1001095c15801e81481ca5a30201aa5001880e80a812803007021fc1801c01a0e0489af8a96568448016095b0ea480e43346863c226b16083a28284a2020ec6ba2b525e6180ec8a0841bdc93419150149780c4430f1185a2400b03c58b011509),
(0x23c16261360003a30307260300e1c73b80,0x29a41828c01e9d43083d63140189de01280300500900d021801c01a0a46ac0c345c769cc02154b4c50313dc90c191500226394303c8980823801ec5a92e2916e6822c81d0312a000bdd14b0625400163a29788237b010545c9001209),
(0x298f601d3c001c26033801c0e70e073b80,0x7a05bc53053470463842401201601e02600a0060430038032994f6120e8a40d3a00312969884c5831e97022450443020ee6b22b21580829cf0992429a004b95163d2a03d853c104314ca800897458f001008),
(0x33016261360003a30307260300e1c73b80,0xe78750a30a6803a778c2006204a00c014024034087f060070061101ca1b2044bc85400e67359159ccd0452b7950a69cc02154b4c5021bdc904191504a82356061a2e388237b010545c9001107)]

set_option maxRecDepth 9999 in
private def d17_6 : Ds := [
(0xc72f01cc0089809a2c04c585831061b0,0x8c1ee6b16a4a0e6290620800c8000b95b07b483883c7ac3305243a83b403103902d03d02903501900901d00600e043f8300380349d001154164561114074396f8a4085a5a7128256250b614f1540206b0072197140d475a0022b42c8a50758022625b12b54c21c113410320d4e69a0f8b00941c011296c895ac0208a3c16618c8d7a8d07458001180c),
(0xb92f01cc0089809a2c04c585881301b0,0x2307b9686a54c394c20906003200031d2c0471a81eb0084ea0ed00c54e1af00940b4e1005404401803807410fe0c00e00c450810772df14a0eb008ad4b221628e0191064c5ab424403c031614414b96083e282882b7a41074505011606),
(0x1e12cc1c300a1821a8c10d180630c61b0,0x1183dcd62d4941c413148300194000d7008f5906095004a05a06287087806a05207207a03a04200c03201c02c087f0600700650194c684695a0e2080a672df1494c05a9878a50d280cc12d0951c2d6222351a05010c02a56161d4d131aa19910292201914e6822f83109298071296c884225bd278ba0602ca6008ed0b22901170b),
(0xb812cc1c300a1821a0c10c186630c61b0,0xf58860022a2906001265066805203206a03a07207a06205a04a04200c01c02c087f060070063229cd045f06214062488338ad1906d7a9107458029960125816c4e5324023a82c8ad6530047685914b5802914b81903001907),
(0xb8f2f01cc0083803a3801c7070e073b80,0x5345bc7b44b04b80290355245b00316ac51c42869c43401201601e00a00604300380342d2089c4d08d883a56a60da1880a43398a825ed004434816e445e7315b00118e8a9e5341cc23c116a8a403d867402a690c5801ae545ec001708),
(0x10e12f01cc0089801a2c04c585830361b0,0x60c2300090210393a852002503d02d03562462c01d01503100600e043f830038033810c12c69504a03a58228d0a0aceb030451a1a14a980390c98a06d088a03a1cb7c525488083b9818adac01c8a4456332ca201d0f606295a4483960c0c409089050417171c415bd2583a280256241cb06442000160c),
(0x11e12cc1c300a1801a8c10d180630c61b0,0x14e1af00940a6090c100b40d58320a12c1451a51491ab0ca0cd00c407408406401803805810c00e00d853296940da700921580f02c5c620da08bd4e6410b3812208ccc794e11240b71a2f2b50c88065799446b006228b158d0209c0533d2e8acc5621276854b01406609634a027530062213128da1125cb3c5f0300c5634eb50509018ac51d2d0a1600896f49e2e81805030c93b44858567100a67b031494cc49c0a1450b001b12),
(0x231f3e0178043800780f03ce0e03cf7800,0x83c03d6387046a87b44b001601a02202a00e00a006043003803188897862d4380410da103d117242278083320ae6906d104097450f4a00d1056453063090406b9317a0a66020743d4b71ccc800ab7c54e001108),
(0x27813b016c041c08390701c7070e073b80,0x7a678f68072042971058c38861009f0600c01402402c03c08600700652180b638ef828430bce9835d1020076882b4a9832140e599307a988381a90ac6a608a66020e53d71220ed00d2a0ae221a44d005e88b8e248c27439af880c5640045be2a7046f124103c5cd00130b),
(0x441f3e015804380078701c01e1e3cf7800,0x6aa68458b08f28022f68a60072a4107805200c01401c02c0340440860070064185ae1440b53c83134017aa2e5802a1b84b7b5844312081d65544c84b0103a8ab89801535c35bd04110620a80f5c5cd001507),
(0x431f3e0160043800780f03ce0e03cf7800,0x8c1e25835401cc1a38a2d0012a5400b00d011015007005003021801c01a96c040c82a6274a1a01914e5c44729a0063d5172c22039a87a4a4188646852f045c8001405),
(0x1b812f01cc0083803a3801c7070e073b80,0x3d03169c0394b85bc828834804f8300600a01201601e0430038031882b481e78b904281ae3320753da062cc543cea21d005852d1b14241d60189a96442041d2b0b06a688221a40b7222f398aa8008d7c58e001208),
(0x1bc12d81c600cc00c2072600e0e1c73b80,0x25435e2da29c3d028c39234c3903d60189d41da40800500300900d021801c01816c49cc1209a82140b720f1325e2081cd5220f60ce04ad46434a461c064ac8c429a559cc0215a8645254112b038d179c221820f6114d70c4d8002a7458f001509),
(0xa01f3e0178043800780f03ce0e03cf7800,0x48803d6a870479473002583882001601a00e00a00602202a0430038032980a71c3013d8a62c103a4a8898612080d7262f418e50416f63a2a5a80c315104b4e9401a20ac8a60d8b828e6481112906d100297450f001308),
(0xc01f3e0178043800780f03ce0e03cf7800,0x6ac6bc79402562073083401601a00e00a00602202a04300380318444035c98bd01101cd1b1e5411a0404825bd491ad40618a8825a7005e220ca8339a6394105bd8e8a98b828e6481112888d180297450f001108),
(0xc031601c1e03c03c00781e00e0e1c73b80,0xf7460d62d4941cc520c410019818062e5106005a06a07a07202a02403401400c044054064087f060070066394084b1ed890e6291e9601b1414e43250c7b6207a50029d66544840150d63cc971ce5219e96a19100c41839aa8ac0c011207),
(0x6181b0e000719c1e03c001c0e70e073b80,0x360f1cb00a40c40d40e40840480580280180780980b810fe0c00e00de8381a350931094868014c7adc91844f036078ad0d1882f430eb880ef4004353531094c48396a8a40c001306),
(0x433161e06603c03c000701cc0c01c73b80,0x414006b4801681c81a95800a80300500901280d011015019021801c01b90900de5092226b1d110c9028029021e17284b20c6113c0e8a60d43d2800c4b72a215a8054a0d13bc8110dc84b5ec880043156a6a5874212073c2411543001309),
(0xe1f7c01f000078078f03c1e01e3cf7800,0x20f1a916c00980a80780680580c80e803802801810c00e00d073400563a2d7a56a0106c13621299a08214e4b0e62bc10405a271c831056a7a5d101907800af6c5cc001006),
(0x59811c1c30759c0038383018070e073b80,0xd03d8345a402962403902d03100600a02101201601e02604300380301d682384f1b5842b12f3020a744430822a6acf049d006b1c28856f188294020b534e110d67425aa880085b5871bc4172920098ab8098431591229f0701283816d0b86c788411b56081e2940562034ea7246800130c),
(0x670171c0c700079c038003c1e1e3cf7800,0x7a062052072d5907800c01401c02c03404404c05c086007006531da952d0c8804103d84441cb188230416f2b88c2082362df170209428063bcae8b5a7315496217100c828002f5c5cc001107),
(0x3e017c01f000078078f03c1e01e3cf7800,0xf60100440980a80c80780680580e803802801810c00e00d6a4806468591110620bdca8a4102990083d8169dc4188100adca8bc831056a825f1020e6041ed73225001006),
(0x601f7c00f0007800780f3c1e01e3cf7800,0x440e5ab20f00580680780380280180980b810c00e00c20708642a8cf69d0532d8e8bc10314085b1d07b4e531c105bd2e430436900153e2971d06800af645cb000f06),
(0x461f7c01c0007800780f3c1e01e3cf7800,0x8c1e41a01cb8a31229600b00d00f013017007005003021801c019d0532d8f8b8102980862dd07a4e1009cd23d251a864509c06be2909cc8800af5c5cc001205),
(0x781c10c73049834604300c186630c61b0,0x8c1ee6b16a4a0e6288241800d0028238c1ee6b16a4a0e6290620800ce0082b68439481463c83c4ac0195b40296a80396ac03d53401d02500600e016043f83003803104e0499cc6c4a9315423bc2b6000a7ac682b4c9224a63818a0c5e252de04112d2c4641b568041f1728cc2892081e2f0b04131c102c5c9021708)]

set_option maxRecDepth 9999 in
private def d17_7 : Ds := [
(0x671c70063841c3039c03000e0e1c73b80,0x2ca01ca5a41641e3d801ab4e21a01499600c80300500900b00f021801c0190c56013143d4702d4f684c229065310083ad8f8a4430bda082e2e5086d8282e7c40b1056080d4e23da52180943cea8b0e8480a6691d160c4b8002f7454d001409),
(0xc01f7c01f000078078f03c1e01e3cf7800,0x3ca01ead841200b00d00f01301500700500301901d021801c01b5850292759a0120c40585ea74527414cc6be2e040022052b731e3520e6040af6ba2c5a920191a16444629c106392f434831056a7a5d1020e6041af63a25001109),
(0xb00f87006383e03e000701c7070e073b80,0x7ba306b16a4a0e6290620800d20b00f19c7300250196900358387a803d00d01201601e02200a00602a032043003803315e45a9b060223105c70352c7a18d78043338910a4e800c4b72a2110460634e44b9e941d431402b70062705ac4bcf10046201dcd43d89011508),
(0x138fc01c7c04e031c00701c7070e073b80,0x32d51071078b68e60f2036806ad08b3895002402c03c04405401400c086007006110c074b50e8b0a4335ea72c208296f040c76a2243a5001b1e25c4293a00312d8a884a62400b72a2d7a9607b4a782486001607),
(0x2701c2607604303038980600e0e1c73b80,0x2117b9ac52ca3324871050003400214e0416900b5a41ec00d4ea1ab00f40754600a408409401802804806810fe0c00e00deb3284138d3003d6151cc348a0061487402098b8c522120634f1718e9300857b151418e95311102c8f4148031dc96c587498082ac8a8b16a780623b4d10b0e628130445e401160a),
(0x243f38014604c000f81f7803e3e7df0000,0x1183dcd62d4941cc520c41001ac1807f183dcd62d4941cc520c41001a80887e052e78f30a6002ad59070f4107803404402401c01400c0860070069432003c5ee598832bd4068a217082e03c6a6b0a44a20f59dc08b0c10384553da820c026bd440b8c51886a200257c5ae021207),
(0xa03f38014604c000f81f7803e3e7df0000,0x1183dcd62d4941cc520c41001b41807eb5460f7358941cc520c41001b01407f08bdae5b1473250520c41001ac0887e07a02ae60072e4107003404402401c01400c0860070069445863b8107ac41701e3535852040e1154f6a0832086e684a08bd420054e1b48b794026bd440b8c519444181cd0c54f030f07),
(0x8f81c01c7c04e031c00701c7070e073b80,0x3d33c8107b002d6a80351b468400600a01201601e02202a0430038033a40d60d415a0483818a2a4835bc61131ae445208148d041cb628c1315a45aa0f744070202962c4a78d831052881dd100c41725103b580189808392d3c42208c1072087634c5235eb829d100c41625103ba2000130c),
(0x243f29814604c000fa1f6003e3e7df0000,0x2307b9ac5a928398a4188200380300fe3073d4b63528398a4188200378280fe307b9ac5a928398a4188200378110fd6a8c1ee6b128398a4188200370090fc0a4055cc00e5c820e20f006808804803802801810c00e00c41728830358f2840e1154f6a0832086e684a08bd42005ea2346b2b8205088e6bcc5188a32380d7c541041006),
(0x443f29814604c000fa1f6003e3e7df0000,0x2116a9ec5b8e64a0a4188200378300fe307b9ac5a928398a4188200390280fd6a8c1ee6b128398a4188200388110fe117b9ac5a928398a4188200378090fc0a4055cc00e5c820d20f006808804803802801810c00e00c41728830358f2840e1154f6a0832086e684a08bd42005ea2346b2b8205088e6bcc5188a32380d7c541041006),
(0x9381c01c7c04e031c00701c7070e073b80,0xf52a16d00e60116700b46d00180280480580780880a810c00e00c0b23c2a2a0cd3ad407b489320e5104604b1c76c5074a00363c4b884c5241eb6c5c051486041af0a96e08860425a77458629200545ae7ace9400627b151094cd580907c5ca00120a),
(0x607ff8001c00e001f83f0fc7e7efc00000,0x41f17358b525073148310400730303fc1e00cbce31a00f01101501700b00900700500301b4018018218c82338af0442d180416b9e5490cc52c104b90d89c400b5e371146294643044e045af011105),
(0x807ff8001c00e001f83f0fc7e7efc00000,0x39601cbce00f01101501741a01b00b009007005003021801c01806173ccd128a43146f708818b40b62a084b62e01c22181a5790e6714643044e045af001105),
(0xe1f50c0b30187a078c0301801e3cf7800,0x2307b9ac5a928398a41882003a82187d8b8c1ee6a928398a41882003a00387d4520e0045c700e5ec16d1e900f5e720f0c9005807809803802801810c00e00c4103d64424ee188811a40e545eb2b0c08214d4c4ea0256f098856084450c2f5ba290012a5bc8519822021506),
(0x481f50c0b30187a078c0301801e3cf7800,0xe69078b2802205aa78f4805304802c01c01400c03c04c08600700604a96f214660884408d2072a2f5b0d029d0a0262d5012b784c42b04113c0953967190a60250c5c14d39062538290456f001207),
(0x861f50c0b30187a078c0301801e3cf7800,0xc5c60f7354941cc520c41001d810c3f08bdcd62d4941cc520c41001d401c3ea29070022052e38f60e6807af3905864802c03c04c01c01400c086007006a0256f09885609853020752131688811a40e545eb089e04a9cb38c80105635392d7904450c2f5ba290012a5bc8519822021407),
(0xc01f50c0b30187a078c0301801e3cf7800,0xe68878b2802205aa78f4805304802c01c01400c03c04c08600700604a96f214660884408d2072a2f5b0d029d0a0262d005ea70d2b6104113c0953967190a60250c5c14d38864538295c5e0001207),
(0x303f63818e038038001f07c3e3e7df0000,0x1a610c1e920e00980a80c80780680e804803802801810c00e00c82194207b22e699070416c53629105a0190ee330a00b8442a58a78d4b82507781d1314641002d7458f001106),
(0x9981c01cf0078001c03831d8e70e073b80,0x460f4a0e67358b18825228007800d41c60f5a928734e61882c290007700d03c1231201881c810c0200300500900b00f01301701b021801c01882700d096ad8e184486ba20640e2080ed72d0c20c43081cd49d7040c417310d3c16041c0e60de26ac2810dcb3c42d6006241c2072e2d61c014316d139235b00f1a131508e53120f5362e024683882063a2b6844e19d10645a002110d),
(0x1c1f78017800078f80701c01e1e3cf7800,0x1069070072d60f4007af08478b4095002c03404405401c01400c0860070068481af2aa0b0986112dc08b14f214c07b50e804e931e05425c08bda41b04102df153928035e754165318e9800ad7450f001407),
(0x503f63810e038038001f07c3e3e7df0000,0xe58d00540c58620f00680780980a804803802801810c00e00d2a5820679dd140c4c2380d7c425320e082d8a6c521101af1b0a671022039ac78d25210a31018f0c5cd001106),
(0x8c1fa6006707078381806001e1e3cf7800,0x1ac8c1ee5a928398a41882003c82307c0448e1881cd16500760c0ea00580680880a803802801810c00e00c64589817ba2a01cc5041af42a291002c7a9c34116408c405b95163ca7302095b5f142c0f50c8561822011206),
(0xff0fc03f003f83f87f03c1e1e0000000,0x2307b9ac5a928398a41882003d001f85e11eb00740a40f5450e800580680880980b80c80e803802801810c00e00d6d6020a725f142408504cd3b16520c20888af31dc731403220298880629c2448d4e1250a041a559a2c5b1a04a9c57c107314020a88940c83104e6795d1035905a92f03a2801140a),
(0xc071601c7c031c31c00701c7e7efc00000,0x1ee8c1ac5a928398a41882003e0301c6307b9496b0c520c4141d6003d8011cd6400b40d4ca20120a00e40f40180280640480580780880a80c810c00e00ca43056a71c4f0008531de158dca1046e315846c405200c20a86f638e84816a611b0798a450c4f0adc010c2d2022e8198941e0f5322d02dc3104c569191018a400c4b72a2102140a),
(0x4c71e01c1c031c31c00701c7e7efc00000,0x3dd18358b5250731483104007d026388068c801c81a81680c80900b00f011005003015019021801c018c4e0b5858101118820315846c5c0218ab504e273d6a780c54b8f1214c020c4b8bdc13148e0816353c44280ce0ac6f50886280435b9f10b88600c4b628a1011109),
(0x7e10fc03f003f83f87f03c1e1e0000000,0x460f7358b5250731483104007e0600f81e80881480e80300500700b00d01101301701901d021801c019cc50082a2250320c227b8d1282011101079d651b883104a081dee3104309cd003a25011105)]

set_option maxRecDepth 9999 in
private def d17_8 : Ds := [
(0xc0310781e000c38c39f87e000001c73b80,0xf7460d62d4941cc520c41001fc18062f0806a01a07a02a02403404401400c072054064087f060070066394084b1cd89085019c7645a8488235b8105452f4b90029c460c4831060f5a229028e5201286b99130c4042d4e825e1011107),
(0xa181801cf0019c07c0f831d8e000073b80,0xe58f0035eb00640c40d40f40180280480580780840980b810fe0c00e00c430ad0081d8e6b90700da6092221844e036078ad05310ea4b80883ca603944440ef49d0e0086669221001406),
(0x703fe38070038038001f07c3e3e7df0000,0x20f8b9ac5a928398a41882004001c0fe0f0055e91c600850c00680780980a80c80d804803802801a00c00c10ce86996a641c04906e2880d7c581184022156d53dc520c4d03dd10b1063820b729914b80d614461a024011306),
(0x803fe38070038038001f07c3e3e7df0000,0x1e80a81081cc1800300500700900d00f01301501901b021801c0194221b58f74404031cd194c4384463a2004b14e6ace8819cd581516106e2880d7c581001205),
(0x601f71c0c701c01c038003c1e1e3cf7800,0x390018c1e41600300500700b00d011013017021801c018c811340f5c5cc100615b1e5711a20b803225687b4a601d286c18e52149040ee33e256356020ce12c44729a004314b6a4641340172e2f618f02a54c02e28000f09),
(0x581f71c10701c01c038003c1e1e3cf7800,0x34211e00881cb9041a1d600b00d011013017007005003021801c01a149040ee33e25314e0829a9645041844b63c1173464609c06be2b0ac0c6b86521822001205),
(0xc01f0fc03f003f83f87f03c1e1e0000000,0x2117b9ac5a928398a41882003f001f840a4e200440740180280380580680880980b80c80e810c00e00d28500e6605702a54882d878940d4a1406acee2c182204672ba2f019095400b330e56a93041ccd03225011106),
(0xb00f80e07c00fc0fc03f0fc0e0e1c00000,0x1298218e00cc1c006bce01e80900b00f011005003015019021801c01b58f0082b72a234a0f07a8b1301683a60432a2b014400b8a36918f318a40a50e38a0008c40239a67b0ae188262b48c8810938204595ea32510394cb02a24001309),
(0xb814cc10bc0219b9a33230180630001b0,0x2050ef00f4c71aa1e800e40d4c310f0e5008407406409401803805810fe0c00e00d041b5ec344a05a809338ed11561191a55820f331062a1a74914388064435eb300b161945101300c5a7001606),
(0x2cc171812780039cc19801ccece0003b80,0x1183dcd62d473148940c4100204061a2b70708e40c6805a01a06b060a7872053003a00c014024034044086007006a2808941e266bd4d014c74452b21cc05b02d1a8820886e3022c79d67301620b58a20ca4681093bcd152cc700c4a0b62c089c060de74416c188263c00e8ac8a2b5e93a0d10086e604103c5eb01140b),
(0x28f171812780039cc38001ccece0003b80,0x63400d8303845b801d1bc03d5188287902bc78401200a00601a022043003803034aa5992c410e5690115190b3a545011283c4cd790057292b785a8215aa5992744405234084ade78a822180e67add162ce620c4d0958010dcc082078bd6d2a8063a568890a06910a3bd664882c181703c5c600150c),
(0x2cc17180c780cc103807660cece0003b80,0x1183dcd62d48398a4188290020806186d70f20c69060a7870900872053003a00c014024034044086007006c019055852d390e60354160d6410d42098ef6ba2010d4d005c68bce63b4031314b88402504cd7b1c339cc06882c52c8308860399ea745aa1b44101df1338a4602095bcd140c4e0a810345ed01120b),
(0x131f27c11f0407b0018f63c00003cf7800,0x83823c6a07b40314b40256143b001601a02202a00e00a0060430038031904c081c88bd2d394cb522290412803041310ad190221b00f4c5c831ca082d8d4454c0a402195c6410e6695288315101cc02a9ac8250b001308),
(0x1cc131e14785038c0007660cece0003b80,0x8c1ee6b16a314834a041380106010d38106bc7b400d7204b82b00316103848046983b401d00600a01201a0220430038033980c104aa234673018d58c81515642b58688127430e620c4b0954050c4c081c68bce601c2a6104558d86380622a97108c4a63dc701a211882f62a2e8180b291ac3a4c8880ab690c74b1110082e1a810345ec01160c),
(0x831f21c11f0407b0018f63c00003cf7800,0x20e00758e20c1ea1250094e800580680880a803802801810c00e00c831050073e2c4a12c89ca3690064240c790a238467334aa5a6280402203d887254418883721ec0c520001206),
(0x1c3f3f80e1f70f8000000003e3e7df0000,0x83c0157b46180254a801a01e02202a02e03601200e00a006803003043424c76b971602052086c5bd51081064820763551731605086621c25001304),
(0x20ffc00007f7c003f87f1fcfefe0000000,0x2307b9ac5a928398a4188200428203fdcd8c1ec5a928398a4188200420083fc0f4ef1e300740180280380480580680880980a80ba00c00c10c43080a7799046906730825045ed021102),
(0x80ffc00007f7c003f87f1fcfefe0000000,0xe6c60f62d4941cc520c4100218101ff08bdcd62d4941cc520c4100214041fe07a03a00c01401c02402c03404404c05405d006006086008c442b5ee31c43080a779904698e518444045af020f03),
(0x40ffe00078003f83f87f1fcfefe0000000,0x1183dcd62d4941cc520c4100220101fef7460d62d4941cc520c410021c081fe03a04404c05407a03402c02401c01400c06500600608621840e2bce8218430808f7198538c8538026745e2020f03),
(0x80ffe00078003f83f87f1fcfefe0000000,0xf7460d62d4941cc520c4100224101ff08bdcd62d4941cc520c4100220081fe03a04404c05407a03402c02401c01400c06500600608621840e2bce8218430808f719853986520447045ee020f03),
(0x40ff8e01c0003f83f87f1fcfefe0000000,0x1183dcd62d4941cc520c410022c101fef7460d62d4941cc520c4100228081fe07a03a00c01401c02402c03404404c05c0650060060862180277b8c829060784e41396629c66204457c5c0020f03),
(0x3fc18781e0000f80f81f07c3e3e7df0000,0x7ba306b16a4a0e62906208011a03fc1838025035f837187a86bc02201e01a02a02e03201200e00a00680300304362da8502274bccb5018733d2d0a0063a1ac72c2952507618115b5ca31c0a4242b139ac5a80943ce16998a6acc97a2203a5073314e5c40d011408),
(0x3ff07fc1ff0ff8ff9ff7fc00000000000,0x2307b9ac5a928398a418820046000ffc09600c0180280380480580680780880a80b80c80d80e800c10ca0208660a547420e530c2924402011102),
(0x17813b006f84e381c10701c70000073b80,0x2307b9ac5a92730c412910004700660dcd00c60b12f0c7101104001802804805808407810c00e00d070052c2096a180a43b4c15a1ea3148b41e0a6c40533564041117a8617092081e2f6196522810445a7011006),
(0x1f0136605f85c38300071e000001c73b80,0x2307b9ac5a8c520d28104e0047804c4dcd1ae2060054e820400c4ef12100b584126002801804806809408810c00e00c016386a23ca811ca6225100362b08c4c501c98bd084818758483314611392a831f1014e622c10445a9011506),
(0x20a944312036000e1a3c7006078a0319b0,0x1183dcd62d4941cc520c410024410287183dcd62d4941cc520c410024004287030d40868b60770f30578052e48c5806a66807a03a07200c087f06007006c339e32c151200c4628a38362e014c35380d7c48c41c49781ae885653306a039b1790415a5008362f3a1627a41074427021407),
(0x40a944312036000e1a3c7006078a0319b0,0x8c1ee6b16a4a0e62906208012408143845cf6ad89514c7408241801220214333c0293b47a87982b42bc00903503d01d039006043f83003803020e97ac616b8453306a039b17910b3bd21742201204981d6d7c4012986a701af891820a560441f169c480bd278022d5890b484f06c5e0021108)]

set_option maxRecDepth 9999 in
private def d17_9 : Ds := [
(0x150f42612606000bc2874610ec01c73b80,0x1ab5238828c3167c1a083cc34241a41c41e00500300900d021801c0180c97b42752c82188287b0116a9c731600491f15b4411a1ec6822a72d3071c8f044c5290f0025ae89961189e8029916b88582da77022931ccb810af6c409001309),
(0xc0a1440d20c6000e623370060668cc61b0,0x41601a8188923cc39015a3d401c81e803007021fc1801c019109180f07c5ab2984a731af8840441d6d4be1100ce8225e06ba2358445634ce8440a20d2b3820f8b5020a8c02c1d16b0c25300183a2d2910959c707c5a0001009),
(0x250f42612606000bc2874610ec01c73b80,0x1ee1c81e906e1c11a900e4ea1c41461e118b00f5041e60ef20c002801804806810c00e00c2313d005322d70868504117b5cc4949001a2773569581e433a0129d272ae2603c8d808237b40c3390a08c4a701af8a18939600311f16ac62621417362f01ccb2a4106c5e400180a),
(0x510f42612606000bc2874610ec01c73b80,0x73c5b06841b403d71051841079882883c00a00601201a04300380339960815ed62487324105954d23cc7594098362f208237b54e3310018988081cd8bd431214e635f1004855820773531318f07952a045ab001208),
(0xd00f42612606000bc2874610ec01c73b80,0x39241638828c01ab522d87c1b420da2083cc41041400500300900d021801c01912b298ee6c4100806e6a1857a8421a141045ed730415006c339af41cc9041af2ae243980d595f052483131400bdb1720e65a4b07b411210ad81d285c406001509),
(0xe00f02602606000bc2874610ec01c73b80,0xf48e58d20b78f30c58d41051060e20d3007207a00c01402403406a08600700663b4af0456452527598a48b5f0008685382c7822d0058f429cd58c400bd4363506708c72ada083e24488685382c7c40d001507),
(0x60a1c40c20c6000e623370060668cc61b0,0x10f1a81a300240948a1211c81a60491cb00180e40380d410fe0c00e00c883a5eb6c220190687a4f15c1a0309855062d740020b14e041b1315045a4038362f38826538b00458d001306),
(0x610fc2602606000bc2874610ec01c73b80,0x1c91e918e06f00e5aa18b1040a81a620c00d401802804806810c00e00c22639401b62f418e904161235e53a4d00122b7b4a4494105b8ed8980873583228a11004c1b82f6a9681890a031af8b820234a63a16e52462531a17ba20414875b410744c900130a),
(0x226142312136000c9a6c60098c04c361b0,0xf38250678e4002206a07203207a00c01c087f0600700663b08a039b178ce4329cc6c220194497b42b54500089ea4820d8aca5125af0a15158064740c742a2061d84538107c466000f07),
(0x826142312136000c9a6c60098c04c361b0,0xd48f50440f3866805202206a07203207a00c01c087f06007006438e0662a2d03864839474022d6044d524107c5052892f6856a8a005125af0a15158067239468022d610ea60c10745a6001107),
(0x18a14cc13c06000c622303006668cc61b0,0x3461921d415a15c1de0128149da01a80a80e803007021fc1801c01906b01d2f6ba2820de802e098b8e2099ca040b16b0460a9cc6c6002a4ed010655aa284112359e0f6c4020a8cc2c1cd880ca68805832290a12d200f05c543001209),
(0x21614a3130c6000b629318126804c361b0,0x40631634e01c9dc2d820601e81489a010b4201a80c803007021fc1801c0198eb0106e6be294906b69a00544e920dab3aa20818a24300153e2d714226354f43a201900d59951424ec0b845041517a0a2405806be2a724645b4103c546001409),
(0x26a14cc13c06000e623303006668cc61b0,0x8c1ee6b16a4a0e6290620801260274178470c33413c0290254280355b03bc8181348206842b868cf8300600e0430038034012b3914f33469020e6690ab1a8833822b6b9097a0076ac811a9e93014c2892e434201916d4b90f31d0458d27835f10340550d22404c701d2820daf5156a034a1125874184660545835d10082672811641a5089c0331ea1c0a93b4041956a8a18113945819f10106f401704c5c722de8182098b8e60898d540ae8804c7180182a2f28c8b400f06c5e9011614),
(0x25614b8126c6000b629340126184c361b0,0x1183dcd62d4941cc5104830025004b06968870c58f1874097004206a268e49038578d08052a60a18451009f0600c01c086007006a2818d41043304c7029246350b19c8932c71536006980a190b1424e05342828d87308a103d021b12d704086b0a951dc21002e5152c7b5004354129d86708032254d79d6131069034cf52e27429a0104ec344a5121800a9f16b84173105829f10142253811635e820d674820d8bcc44ace01c1b17988349cc082a2b6b04e09410545e8011813),
(0x25614a4d2536000a9aac4015880b0361b0,0x2307b9ac5a928398a41882004a80942d8b0ef12d00d40848d04800a5a30ea1c91011e720114c10e2033e0c01803810c00e00dcc7c4665a20020068710c17b54c00c8e5192c7b50209e206c10b4a80a404ad61c66100224a8ae6ad072844d5a5075440600d8d53cae221a0520e2324850988860c0a7c5ae190ce522207b5822b4e00a971424226940742e2a48c883018d7c54e6106f41a2e8280111549045a859ce24840582a2b68d8e21810545e8011712),
(0xcc145c13c060006990c04c065830361b0,0x1183dcd62d4941cc520c410026004117183dcd62d4941cc5104830025c04037183dcd62d4941cc520c41002580401eb60668a69068022a7804a02ad18548268670d0806a03a05203205a00c01c087f0600700603b4c20a56a415000a8ad7a5623a0ad11c115c121680a83242a10ce9034ca19d85410280092d5c1e72ac087944a730e16a4ca29c881c4024056d2be2081c224356081e2f28c8c480d06c5ca03180b),
(0x2781f0000c701c1e03c001c0e70e073b80,0x35c3d240241e01eb563c20de01a81480300500900b00f013017021801c018c220458f69e0b4a9e02990e3c485218105a42f7302313da081e2b414ce0418a5a624001405),
(0x6781f00000701c1e03c001c0e70e073b80,0x18e18d00340a40c40d5e41e106f1cb00840e40480580780280180980b810c00e00d2a038863c50f28c220458f69e0b4a80e3a0912bda1189ed040f15a020135e7625634254073c882b4e6001606),
(0x1a8145c13c0600049a2c04c065830361b0,0x2b868c2344a00090190293983a803501502103101d02500600e043f8300380310568015ed8b8e1289ab0411171c835358081a2f4a8c46b13038e200890d582058bce4199ca041f16b1051356782431028c46b1303c460001508),
(0x8b81c0c03436460398332f0780630001b0,0x12d00660c20a1ae0e500940b50508f1e11e300740840f401803805810c00e00c68239ec2acd103441044aa3a6061a0045b0b1339e2385af514068a4074bda25990a088276bd2551a2003d6c3a4612214953c07131ab8840f3a90b0b0434810373d864948b314036891021c2f02548584623b103239eb330b101c4d0a9267962000c8862ca9339e0389af519650a4837310083e265844d500f07c4a9001512),
(0x8781f0000c719c1e03c001c0e70e073b80,0xd02181078401903d33c790f8300600a01201601e02602e0430038031882d79e00645030b44b62227040626850783d71004401b16f8208d31480839ec4c5620806b6a20f3b1a21820c404f1594c40418a5be2e001308),
(0x200f45c13c0600069b2c04c06583036180,0x8c1ee390ad62d0a48cc20800c803811845ee6ad883a9253106208012e01321845ee6b16a4a0e62906208012c00cc142401d62c5b002d29871442833823453c0250391a403d01902900900d035006043f83003803080457b9ac38d6541d6d0405148422582257b50e3a4cd01147616237818358542221ca2018730e0f6a5076804152d312a540390cd8206c4a8cc6820489c653b4020a5668a18453cc383a2903086728107c52303190c),
(0x9e01c0004334660198cc3c1e0060cc61b0,0x8c1ee6b166290620a9283801320860b33c50450c73478478c03113c79479c00600e01602901e02603d0430038030880b524d12bda903d4208dac2ac4b680c553d31094cf008276a22b589aa2862f4980463869521e788022335eb8262500c8873c104c4ec011408),
(0x208b45c13c0600069b2c04c065820361a0,0x460f7358b5250731483104009a0110ac22f7358b5250731483104009800660b163d42ce11a4122d834814c2140128dc0de3441d601880a81080c81c81481e80e80681a821fc1801c01b40a320e428c49499a0190ac3c5420aca8039b179c0d328a7220624a924334703b2201a880335e7645253b4020a5668a1076802252d31294ed005065a6224994c68e2481c04629e6041d148c8c3394383e29028c4480703c58d021c0d)]

set_option maxRecDepth 9999 in
private def d17_10 : Ds := [
(0x260ff0000c701c183b073018070e073b80,0x32c5106b800d03d79c79083c6ac03502901201601e00a00602602e04300380308c023a131535ea481ed09464708430b5e0426275040a7b465391223148e62d315020313429521e788149780c51b831218a45a8104b1ee001508),
(0x4331d8008600c3b03998660c0c01c73b80,0x3b07806201af3037807af0804a07202a00c014024034044054086007006029107639e969909039841c44f2b0a47b4e9322200804e7a56450d08481cf090656082303d6a4412e108617b8104c568001407),
(0x228b45c13c0600069b2c04c045820361a0,0x2061891ea16c1e816720a18b2050055a21a40084a91470c710920804d0a610a06e06f0074eb12c00940140340d410c00e00c22595007362f3882b400af6c5c71a880699e76452d49cc828c8a0800d50d07204c24a8640352f3b226284406a1c95c4e22ad01041b171d84339438be09034e9304aa10d001a80c398917b52d3a4650a8464012d398602922152c4879431740e00044b69de9720a01918d4bcee519622b9008be0709da94040a14465002112),
(0x860ff0000c719c183b073018070e073b80,0x1b400d02979c6b803d79033c01201601e00a00602602e0430038034814f71025188ca4bc04289c1898e8680435bd91094860418f7262b2980e22d504bd8008c47429697b5c52198b4c540808617b5098a80762e07315a04388533889541ec880a67112063e0b514c40418a5a62e00120c),
(0x9187cc0043346621830c30d8660c0c61b0,0x62e307b9aa4a0e62906208013609187f831340210096b803d78c79423c03162482c00e01600601e02604300380370d844a9103822f02c4839586185801b9e8485443840b7b4a752046315a00894f4c5641b9883a9e9881e041c411948c580417b5682b0e61056041dac2c5e8030e17916e188e8780645b8516018839062485ee01140c),
(0xe00f150038070009c08711c0e70e073b80,0x83c60f7358b524c520c41002701c01eb70770f50d20e20c7001a03207286874806af40f60758f2103807a00c01402402c0860070065301c923e2d52c85302297a9cd58467138087c5ac104677a1c08b58103da21b8e4620c52020a7a5d1584086346f72847011907),
(0x1187c10c38070009808f03c1e6030f7800,0x72c69483480c03d4348384243b443c02103100601d00e016043003803105cd20ce88b001038e31310b23420735843a0a2198ab724f06c540191cd6062880806495e7041516ac411b1a021e287380d3904561861001308),
(0x2187c10c3807000b808f03c1e6030f7800,0x39841c31c25a00cb1611e35201a99a1dc40634a00e81080300700b021801c0198ab79c106a9c919188705ed88040088676912c72022735843a2201a4c5041ed51e2b594cf382098b94d038e411506184c53a40b6be2e50d84720100c5e2001509),
(0x604fc0e03807000ac0a709c4eb09c03b80,0x107801ad38e38c70c5007a868620f38d48850e59f0653104106000c014024086007006759010495ee8a862621c67b6210044373d865b500301cd088882b0621b0c00a1b17b8620b90061a2f684026b107339e3390a0825aa745653ad2e241aa880231358041a2f700ce6b0644142200170b),
(0x6029c10c3807000b808f03c1ee030f5800,0x679008940062e3023801ae5801203a67070807a06a07200c087f0600700602310e13daa18420709843a1ab1acc72c14e782292218200e2d83c2b314ef4ba008a8414106d8399100824438101c58d209036062e6c00b314ef4ba1102824121c3801916882c438706c48000140b),
(0xe00f00e03807000ac0a709c4eb09c03b80,0x39a307b9ac5a9282906208013a0e00f71000d62c69c79c6386a40394288207a88306900357ac31081803d00600a01204300380359c808a8af7412f101c86ac6c484017b468718ec10861635c87c4c0395697120d544072a56d241ca88001699e27308340c4e634264440f011808),
(0xa00b05c14c058021601334d065830361a0,0x7b86905302b47087140b801501903102d01d02503903503d043f83003803008ad604cf3b90a238c3045707a44c2b9014be070204c380316c1e5021af2856c21c4322de9035d1328222b5808bcee428895b8107c4c3499701a8ee8808933a03515710108a32dc083e29188ac404106c5c700140c),
(0xd99480d4304603061034c19866ccc61b0,0x73c78c7a472443070c03d61c03959483883c79450470468c23400e00601601e043003803324ad602018bc403bc6e4154b610414c00571a2c6a4468002d744ac41dee5918a880641a96e435f101cc5640297b6201082c324106c5c5001808),
(0x1d81480d4304600061034c19866ccc61b0,0xf60a08c49071078e48f48f70e08042f28468c7807207a05205a00c06201c02c03c0860070067021837a92b238490b5808162e3106b53ced74408191cf3a22b8280929a000bc51635607b0872a8c341d0b53c047446c001907),
(0x4599480d4304603061034c19866ccc61b0,0x860e48c3807aa09079058e08b28f28d1846801c00c02c03c08600700603bc6e4154b610224b1b071811280645b9053b5ea20d4b721af880e83b9ea2316088cc583c295822d618ac101306c5e1001307),
(0x5581480d4304602061034c19866ccc61b0,0x3d63ca41e2823860da2ca39201e81cb1e38209c018c067c180300700b00f021801c01a441634d12ba0001c6f5396c29103229cb045e869d077288362e2f0106a5b8ed7c4081052c81811734ae02984405e219d220820673591291637a810445a7001709),
(0x44a1470140340636013048c18668cc61b0,0x970012578062c18460e30f5807a02a07200c01c087f060070066126050b5f1030417c0a65a620624cc288316ba00031ee11869204a6105ac040b17a4647adc08222c5184c494306c5e0001107),
(0xc199480d4304603061034c19866ccc61b0,0x8307a4f8368c59470403961c23403d50479482882c00e00601601e04300380348830032266b8a03bc6e4154b61041034a97414c318ad0244b63e0120d4b721af880e5336020ad91025077b96462a201882d8152a64406001508),
(0xc281480d40c418360103431601e3cf7800,0x25a28230a11e018b8219800c816814bc600e81c81e80300700b021fc1801c01940e7a90c598273150b71e00545e11101160dcd82568518078be0d2990b29df072a20089b048d4c880862ad40445d079c64608098b60f0990553cf074560001509),
(0xe019080c4304603061034c19866ccc61b0,0x14d20b00c5c91e520a1e91ab1c11ec00380580e40180f40d407810c00e00c833a9e04362e594c1634107c449499851062d7c0041ad403b5d17a10752dc38be040016f6a085518e31814e221af0ace0191c77b58a5a08352dc043e276a44663430744a000140a),
(0xc481440d40c4183019c06306066ccc61b0,0x4b80351247207ac03903d00600e016043f8300380341d240322f6b861129712820d7180c7b8872a4c34106c3a5116be0040d243820f8b58112cc0541d169588225e083a23398a25b8107c42a000e08),
(0xc4a1440d40c4603019304b18078b0319b0,0x678f18b18c38e0897090806204ac41060e30248a68f5802a07207a00c01c08600700670390a13d6c2854703c4b744a141d0e0082c5be2a20d8549a2d7c0002b06931daf710415a14083a2d39060634cf82ca9601ee2150938cce3a14c788a1880646c0a65b220499844bcb07446000170b),
(0xd00744314304603061034cd8066ccc61b0,0x315385bc03513443002561c03d48c72432c03900600e01601e04300380320d4e681093ac23200ea5a60e6a1483820b791d119d0372d447c600381cf2282b60d0c03dc611d282842013da572d89320e45b8107c46a104c97b1ae8940450e0e3ae2d02041619207b62e28c8b42810745a700140c),
(0xd0a1440d40c4603019304f18078b0319b0,0x2307b9ac5a928398a41882004f0345052c14f1e620812112e1e30491ea1c60ad1eb00e40f401803810c00e00ca07b886524e36018e7a4c819c2530189215cd43c67039e24156c0a8a030dcc21da979069330b07b6202986f4808e8b5885096e3c1e18816a021a17c0e3118ac4808e6c5e3089685020e8b4ec03dc42a127198644980583e2d629025b8f07c42001130e)]

set_option maxRecDepth 9999 in
private def d17_11 : Ds := [
(0xe0f24614985802038603e1c00e1c73b80,0x2982de2d001ab8c2c801681eb420da2483cc41c41e00500300900d021801c01886f5b80d4c42a03c2d508e3339631016e4be2d50485035865c0283a0856341134167005eb70da940948396006b1f1218627b9600a62d51cc4801057c58d001509),
(0x2a0f24614985002038603e1c00e1c73b80,0x71800d52c49003d83c0255a002d6bc5305903b869882803500600a01201a04300380308c4e5812a8b5e74181123d8d814014adc36bc82501ab4bc24115031844f4a9a08adc52218d044d059c20525637358f10c4f7342a4c560001708),
(0x460f24614985802038603e1c00e1c73b80,0x31401ab8c2c801681eb420da2483cc41641e00500300900d021801c019ccc0208f6ba05081e250da932dcd401672be013104352c2f4b62e01cd04148f045ac08163525ae79045236003ad91418627b9600a62d514878010c5c4cd001309),
(0x620f24604985002038603e1c00e1c73b80,0x5ae30c7004af4092107807a01af58d20d78a60d3105002401400c03406a086007006102da24bdc850d063b1a08162f20c414bdaa745600816910dae23d442a1b03822b6180173d226acc350c4a7a40b6c42e001707),
(0x8c0f24614985802038603e1c00e1c73b80,0x6bd001ab8c2c82987c1a483cc41234241a41c00500300900d021801c019ccd0408f63905081e250da932dc7321a42822f6404352c2f4b62e028014bdc412cc308c4e581ea8b52208d6e53531780e6640a4736204148c820e96c406001409),
(0xa80f24614985802038603e1c00e1c73b80,0x94460f7358b51cc520c410027c1501e01ab40b50558b4804a072e3005ab20770a6007a920f3077905001400c02403408600700621816e4be2d504625bd408b9a90a0a4040eb3362c10d41581cd8a5e1581aa110654bce830205791b16040f1286d4996e1844f481ae8ad400ade91b5c81284352c014b62e790a86c0c08ad8701180b),
(0x2a0f25814385002038c03e1300e1c73b80,0x4b87a002d59869c7906bc0256a053083c5902ac82803500600a012043003803215a60216c8bce82918d040f1798221a5ea6ba2b0044f00d6e4a14d214c0831676c5000bdae12d2450ca443cc082e27688695356e7c401001508),
(0x620f25804385002038c03e1300e1c73b80,0xe40b21058d4004ad78a60d2105001400c02406a08600700631054d039317ac85440067b22d388235b9aa4c5e00056d189ee229206a1e62396139505231a081e2f30c4f52c2e4c5a0001007),
(0xa98128c178041822180c10ce66630c61b0,0x460f7358b5250720c4131400a005501a1840229611e3d229a01a89a1943c611c2d23dc34201681e80300700b021801c01ac013a5a54094f3816f2890e6982102de6125cd29da07ac893a8234248353d106b22009c4b701a68bca06bd64485471a0695110083e2c6882672cf07c4a0011609),
(0xa80f25814385802038c03e1300e1c73b80,0x1cd183dcd62d494148310400a105407ac800699621e2983dc38e24c2d27c1b9034e1563c815e414003005009021801c01886a5840f6c5c931d910120d4a0af5b4021914588423139608a92d78c4a0ac0e6c52f215067820b3b1a20ac0a1b5c67a4c52020c5a1b1384437a54d74560215a60216c8bce8290103bccd8b0017adc36a4825086a580296c5cf01160d),
(0x4a9583150c4603018304818678a0319b0,0x2307b9ac5a928398a41882005101014e0420c1ca12f14e14410c1a11e900240d40e4ae0ad00c40b40f40a407405401810fe0c00e00d0e78022329903ad4069c2488d027b9008b025140e20a1cb53db0380c5600697b5d12140c791276b866439e201e2a8302773c01131458a1a44aca082a26188287a8f00456e191a54814c8acc20b90a3c16f88102704ea82df10202e11c105c5ea01190e),
(0x14a158c153046020180c4318678b0319b0,0x9a004a5e25601681ea8c31029c29a014818803007021fc1801c0195206b0811ade6299a01916c54523225ac044b07980e7b0481a881398a06b08b8a923105c851e0b7c4014096e3c15178126690058322b1b9027a8f064420001209),
(0x181f05614305800783c003c0e1e1cf3800,0x428470e40468f30072f4007ae38c48f5107106907800c01408600700683a410329ae89422191eb7022c6a0e9800ce6c545189847056d8bc0010dae7ad04604c8828e57822d4840223d8d19d6e3a0b0029ae899221b0805b9b178401591836b8af10c4b2300d745e100130b),
(0x281f05614305800783c003c0e1e1cf3800,0x1a820e1c808700f5e63e0dc718a1e80cb00e5891ea20c20f001802810c00e00c0163d627354418c4172c04645af0046d73d682304741410499cd8a8625b02023a2d784047344c7a56342a0649de08b8a00ac8c1b5c5788207adc3690c26086123c0d7456c00150a),
(0x601f05604305800783c003c0e1e1cf3800,0x1183dcd62d4941cc520c41002901c01e52460f7358b5250730c410028c0c03ee38d4001ad39078022e40d28e48d30e5105906006a07200c014086007006742411329ae814e828229339b05002e689e459d8318961031ae8bc8208d8d5b8917800173c826ad036002d20c4b615ee005ed13964330600b9837916968801638827b54b188615b80c245ed02140b),
(0x405915814c058006c21809c0e4e1d03980,0x2307b9ac5a928398a41882005281018dc510b08f00b40c48d00340f40940d40e406404401810fe0c00e00c6263d6173626010aa3bd096ba20104cc1816f8b5c1135601c1917980163d63735461148a3bc096c5c86044f302038adc2199ae0adf1600417b5c081a2c1886c3040e6c5eb01120a),
(0xd00f49814184c003c1e06600e0e1c73b80,0xc4005236806ab6005af20a30961f06b20e3105105802401400c03404408600700694008733e0c7140a139a119d8b3082372d5163da00056d608832bd463a4102b9a8890221adcc6be2a008237b56e231401898b081ed8b945220103a5af898620b9605322d7b00e7a8485a42300160b),
(0xe00f09804184c003c1e06600e0e1c73b80,0x5aa307b9ac4a0e62906208014c0e00f03169000d72059082c5186208288306987a003903503d00600a01201a0220430038032140f321b159d23129ac0adf1038e6038a86c54449cc06a48e8a90508d6c509ee8b4000b9421b5667b0411b1ab72a2f0002b78c4d7114c011708),
(0x216129816604062c001304ce68630c61b0,0x3063da15e3c201cade21c008816b5201e81481081a803007021fc1801c01a56853c86834034a16f181ae8a886381ac2ae2a0880b534883bcc34a56853c8d8440320d704254e881e923e081b95102c834a9e882e2e02d247a8106c468001409),
(0xa181283160c4182c004310c9e1ec0f7800,0x1183dcd62d4941c83104c50029c14406458870278052032660f08d4807af5806a00c01c02c087f06007006b029a648de42a0c55a5e8839510106d008ea62e214a16f299ae8a809315cb441f150169329e8836250044c200f06c5c3011207),
(0x1581e0c060c0e18818730cc787830001b0,0x1058d7005af38012478f1807277872807a03204205203a06200c01c02c087f06007006943c023a9cb884a0330471a0817106d045667b20a1919102caf33541138a8041e649cc560e2d3c00e21c2202505519cf634032997153881389cf494068a0c5709808860d388293b8af32200315a08b86724187105cf41925880c56b02e19c900082e49c107c4a800170f),
(0x10f1f8001e000f8038781e03e3e1c70000,0x18818e00360f1e818a00e40540b52f00c40180280480680880a810c00e00d6a038226c1881b1a059d0e8a8c9291e010cce3c42310545241cb78020708a45bd4c185c3041646944a300ec4a08a2bda3105ee04091515ca58203605b110c4e041655122100140a),
(0x1581e0c060c0e18819c340c606030c61b0,0x60c7205bc79c73443832853c03903d51401101902902101d03100600e016043f83003803089c93822f819041810d53e295b0223b9e92a0d10106b7b010445aa601433150b21da5339a704151130e27052833cb1018a77298268620001808),
(0xcf1f8001e003c03c00701c3e3e1c70000,0x107807204ab7001a06ad50b6002a05a02403404401400c054064086007006b51c11411a53258e6820250d71098e0514888a5eb1882f702048b0a0291cf0a84b30d6a020a461d2e305c01358481543001407)]

set_option maxRecDepth 9999 in
private def d17_12 : Ds := [
(0x1581e0c060c0c60861c340c6060f0319b0,0xe41078e2804b06801206ab7807a07287081803a05204206200c01c02c087f06007006111c084b46c73d8e68047320b10acc5230101c5aa20d7051531780c1121c03a5b17b0e20b9e96a19101c087b84a48d81089c83818f8b523229e6582082c528780e223871098aa8ac8d83003104e86b1ee4c4070a04073db14b0477202063e2d4882e6a0f06452000170f),
(0x16078f01830207a060f00f0781e3c31800,0x460f7358b41cc520c4152400a901701b17183dcd525073148310400a800b03bc241a35e3d640e30a00cc1c41600881cbda38e01ea1c018804814fc180300700b00f013021801c0181a7099897a9055240c3a031139a62b60043c7161c83780412b8d15a9207310b885a75240c708f142c225b803225ea88549039a71456c4254c40411734470096f5248c1b8241bc0b119c5884400b9e34ad4c2044e0106a7a62b299f063488182295018b12227704c56c00f410ec1812a61d02285cd021b11),
(0x5431e60046000f80398761c30307df0000,0x29e35c00e8069de39a25801281cb1001480a81880300500900d011021801c01948f0086a72e215a80f618912b4e943a231320d004a403dc158d4c110a072d43889ec501843adcf2b4c1009cf2a548190430bdc0816292140473c2a13163001509),
(0x50f1f80018000f8038781e03e3e1c70000,0xa8dc39a006ad8016818bd025e39400e81c80300500900d011015021801c019cc0625048b9ed5a9d1189b060024281ec38623718c703d88244ad49ccc045c92a1a4081c22916f53063105ee04091515806b906511693948073c27130c3001509),
(0x4c31f8001e003c03c00701c3e3e1c70000,0x2060094035aa00e40740d56c00b40180280540480680880a80c810c00e00d8d744435c140094807b827199421882f702048b0a730145222297ac0a42ce6695892100573c2b1a8c2001406),
(0x5607ec000f0207a060f00f0781e3c31800,0x1e708508e0084c316900a5e10025cd10f00c58520b003805801807809810c00e00c22700644bd915882e6106a7a5600880e78d8b49482005cf5b06a491496002242db17106f004467162b50181724eb4344012c2e4918f1a8c503da70c06c418b07b50301227089604a9ec1c5c25b8241a9e9880e86820653d91294c7041ec2350300160e),
(0x14b4ac11e04063c007310c260430861a0,0x1843843c441205a39441a30c11028a012814b5624e00ea0805e05c0d801a81c81e80c806802810821fc1801c01882c014ce6be2709c0c418517b4ab229c91c5f040027101a67a1912a5003106d89d6a6990501d428a42b225ea1c5d0401495b46881a24008ac384106c5c6001e09),
(0x1a94ac11e04063c007310c260620c41b0,0x2307b9ac5a928398a41882005580a40e307b9ac5a928398a41882005500a01d4620620d0ef1260ae1861841ab00246c00d40c40f40940e40a408407405403401810fe0c00e00c41031a7219c82a8082ac867352301c2c694827a0cc01de5125c3305404148b6b8c91ac837a92e801111058e315ed81c03201c95be2c4284163ca7835c6019a72a5025062042543682272196b229c91c5f0401802b8e253c660a92b6911134060301a53854c424473340512588884c069ca14b10a1082c314106c5c7021a12),
(0x10594ac11e04063c007310c260630061b0,0x230540740f38570a2802a650a7003a04a60806a02200c01c032087f06007006942d441c0cd881485a483819b102928598901b62029da23020c8a021115c7041f16b0413bca083a2d6250a59810245a3001507),
(0x130f4a6119843030c18741cc0c01c73b80,0x1e106e10a1eb1a11ca1ab3e0d240a918620d20f002801804806810c00e00caa2020b419b139d70710d103caa399c0829847c5631058d4b90f880a4034eb4c106510ad041693a22a0880f40d6c7352312581021d16bd663c00a7922e2a9678008e6c4c500140a),
(0x11494ac11e040638007310c260630861b0,0x5b47a47285384bc61001503903d01d03541441c009025029019031021006043f83003803301a811d6c504a3201e84ba2c52c8b539238be08029003112d89563104ae3820f8b58111de5041d16b0e5135868203101ca26b0d044420001808),
(0x510f4a6111843030c18741cc0c01c73b80,0x1d839625a2143d624841241e00500300900d021801c0180286b84958d8a1890c0052f8b5c523600524f142c85034eb441265002943c4d7106c2a88081d0b6c4cb31e0053c9171423139204322d7b00f7244641c23000f09),
(0x600f4a6019843030c18741cc0c01c73b80,0x21431035641030c41824841241e01a81cfc180300500900d021801c01886043d8d885c93996a8c1c503c81025af1a1c46088a2820742db130c496bc28745807b1c0188c93c42732c102b88f8a820639027b4c9184626b00e4c5e8001309),
(0x610f4a6011843030c18741cc0c01c73b80,0x314100356ac6200214bc72800d61872c83049071882403900600a01201a043003803105cd60d6853c0b31d518388079462625c87b6200a885040e85b62659cc0829c57c481039ed1312640c234880c6ba28784084b86d7904c001708),
(0x28074ac11e04063c007010c260630c61b0,0x8c1ee394ca6b168490620800c803019845ee6b16a4a0e629062080154001a93a041460c79c5a02a87a42b84bc23003503103902902503d01d01102102d00900600e043f830038034240b3347121d4e7b0810457010ce6680414b1112906f724105458b315a00894c444e41b94f0453062d28018836c0eb510697a8107450b021b08),
(0x29094ac11e0401bc007813038100c319b0,0x2117b9ac5a928398a20906005580068da40ef00d54504c00f44800940e40c46e06f005501006408403401810fe0c00e00d480344b344a1498a43b470432203988568e0864409401a251e260ac85618038362e39ca433470432201052f52e2e8200c21de51c1d130041729e08262c59cc428c104458d01160a),
(0x244f02e12584c022c2276004e0e9c03b80,0x460f7358b525073148310400ac05207a88006a8e3dc35e018b1001c80cb9631215418841841e003005009021801c01a61142cec239e5009e30b9a652d82185ca019916bce42820b6a151494e40410a5b6291882f329c08b1aa019ac111e508c2053d826b8e61886a7b00d744c1011509),
(0x604f02e02584c022c2276004e0e9c03b80,0x35cb1c820f0c41c91a714414720a1af1891a420c00d401802804810c00e00ce42822b521b048462635e60454e009a670d4c23c2a034cf0958438c872c00b5262d4086e785ac544c0001506),
(0xa40f02e12584c022c2276004e0e9c03b80,0x422f7358b525073148310400ac01227a88006a8e3dc190018b1001c80cb9631215418840c418003005009021801c01c1114948e3b0cb009e30b9a652d81189ca019916bce52020b6a551414e40410a5b6291882f329c08b1aa034cf1118508c2053d826b8e61886f5382d3440c011509),
(0xe00f02e02584c022c2276004e0e9c03b80,0xce1c90035cb12f1a70c400e40f5c814f20a1a61891a420c00d401802804810c00e00ce52022b525b0408236354e345e0501a6784ac21c64396005a9316a001329826bc8e18c4a7980c7442d001706),
(0xa41f270133046021820f3001e1e3cf7800,0x293183dcd62d073148310400ad0520fa5a008b4a39625839e29201aada1943d619e00b00f007005003021801c01840268d497ad84209ea701ac884653012b3aa0d7a0a6582077a1b1498a90410a5b6271904f005ca8b1a1101cd1b1e751043091e062a2e6802f5384d61483011409),
(0xa40f93012384c021c2076008e0ee073b80,0x20f183dcd62d493148310400ae052078068dc01cb142881d03123567c199440e41800300500900b021801c0184077286b121ac6a9e010c872c425310105bd0a8a48628208525b15814f684643958231480825486c5620b06a039b13bcc45a5a583d110014f6b06439422011309),
(0xd00f098070050c26002701db04e1d83b80,0x1183dcd62d4941cc520c41002c01c01e73460f7358b5250520c41002bc1a01e670e41f06d40f5801ad38770f40e21068638d58d7006af48072f68650f2103007a00c0140240860070063105ac0193173c417b5237190c020a4040ee5be2a29100829e7745600b98313d24698014984d6394f188664b80c7c42d021c07),
(0xe00f098070050c26002701db04e1d83b80,0x73460f7358b5250520c41002c41c01f08bdcd62d4941cc520c41002c01a01e978f40e3801ae40f58e2007304806af60650f2103007a00c01402408600700600bdc9134c81b1052020772df1520850416f3ba2a005cc189e9234c00bda3124cb63862099ee4822c6840c4b8466a86f021507)]

set_option maxRecDepth 9999 in
private def d17_13 : Ds := [
(0xe00f13002384c021c2076008e0ee073b80,0xd72072481c79072c51082803900600a012016043003803214c08ad496c10119dca009f16b0862c00b5262d4040f5398d39062001004),
(0x461fa0c10c0187987bf0000001e3cf7800,0x51c82c72c0115b40297300397a471483c42401601e02600e00a00604300380341ccd515898440831cad6262a040c8382256a5905014973c8519822188814816a8b9e20056a23c6d4b8441bdc0506295812a7b86722022001508),
(0x103f02b06185302c000701c3e267d30000,0x638410514f831a07ac30c6186a461c6906ac6b86286bc035834006043003803088af1b58e8900110d8d011f12b8c8582092395139d2b040ca73e280044f215cb60da20b1e42b9b1180206b8837b125125707994d04507001508),
(0x500f02b06185302c000701c3e267d30000,0x6146a46ac61073c7347ac1a022861c22c83483c02981001902d01103103503903df83006043003803089857008d88de1038486bc8c48d6a82488381f13082c180ae6c5e44ae0f329a08a0e0089e42b96c1b568810ea6822932d47800cf24528001b08),
(0xd00702b06185302c000701c3e267d30000,0xd40c30340558c38d20c50820b2101902804205306803205a02206206a07207bf0600c08600700620b0602b9b179022615c0236237802578c4c7288d322044ae2019d420b5c41bd912814b38208791313082c790ae6c4605a2043a9a08a4c00b46f111882b80113c8572d83688251bc047458d001a0b),
(0x4c0fa181180303b038180603e3e7df0000,0xe6056801ab3004b020f69078f4007af50b7805a02403401400c04405408600700683a4cd62a2b040221b9e022a25584627b8055c48a52c0e784e332046424103ad8a8b4430b9e05922a2a80b7b829120c3001607),
(0xd0070ac06605062c001300ce68630c61b0,0x108bdcd62d4941cc520c41002c81c00e83087002a570d48f58540c31069028c18012f38550d58f6806207207a06a00c01c08600700604ade821dcd50c891a22b7280f8220b5362428d26081af309cc494e20b0ee019b12bc416b8c57b227011230414e5be28104ae3818f899a1031c613da33940129dc253ccc6882d3940f645c601190b),
(0xe0070ac06605062c001300ce68630c61b0,0x1183dcd62d4941cc520c41002c81a00e830f1801203a778052b78e40b30c70d48c30e29038c18750d59060c5006207207a06a00c01c08600700603958d0a9e3309508a08332cac4bc0e6342438d224810e590af6a8620b0af019b13b9241820a7add1400253b84a7998d105a6700ec8bca1031c62bda3389232020b721f15044d29c0e645e6011c0b),
(0x121f016053051826000f43d801e1cf3800,0x2307b9ac5a928398a41882005a03803e307b9ac5a928398a41882005981807de61a80035e81ab12d00d5ca00e5af1e91850871eb20d20e20f00f401802810c00e00c411a5cd6122f02147801717b8a6005af209cc40d20091c21b5e74b16881d466822f2840d4b88f62c4310c247b5808b92102583111c56bc204bda3638c410c4f4b02d245c002170a),
(0x124f01e051850c26002749d804e1c03b80,0x1183dcd62d4941cc520c41002dc1c01f1839af328ec42d2520c41002d81a01f1839ed61d4642d2520c41002d81441f1835ee49d664298520c41002d41241f183dcd62d4941cc520c41002d80c09f183dae4a96c41cc520c41002d40a09f183dcd62d4941cc520c41002d40449ed40062d3801af4066867006af5007207af58920c2107106907800c014024086007006881d4d895e45b823135803262e788234b9ac345e0005cc189e9534c1035e91398830c620bcc97022c6802f68c4932d8e10c267b5808b921030c3125a47b8013346273cec48c4e3302d4c5e007170b),
(0x221f016053051826000f43d801e1cf3800,0x1183dcd62d4941cc520c41002e41a01f183dcd62d4941cc520c41002e00a03ef40f60f3001ad40c30d58c50e50072d78f48c28438f5906107107807a00c0140860070068540e65b811794207b1a9711421844323d8d0452e0812c1888e2b5ea340ab4301179c204bda3638c410c4f4b02d245c0021807),
(0x224f01e051850c26002749d804e1c03b80,0x1183dcd62d4941cc520c41002f41c01f183dcd62d4941cc520c41002f01a01f1839ed61d4642d2520c41002ec1441f1839ed61d4642d2520c41002e81241f183dcd62d4941cc520c41002ec0c09f183dcd62d4941cc520c41002e80a09f08bdcd62d4941cc520c41002d40249ed40062d3801af40c5067006af5007207af58920c2107106107800c014024086007006a845042b96f61c23135803262e788234b9ac345e0005cc189e9534c1035e91398830c6273cc00a62c6802f68c4932d8e10c267b5808b921030c3125a47b8013346273cec48c4e680264c58f07170b),
(0x604f01e051850c26002749d804e1c03b80,0x2307b9ac5a928398a41882006003803e307b5c952d88398a41882005f83403e307b9ac5a928398a41882005f82883e116bdc93acc8530a41882005e02483ce68c1ee6b16a4a0a41882005f01813e117b5c952d88398a41882005d81413e117b9ac5a928398a41882005d80893e117b9ac5a928398a41882005b00493da800c5a70035e818a12b00d5ea00e40f5eb12418420c20920f001802804810c00e00c23135803262e788234b9ac345e0005cc189e9534c1035e91398830c6273cc00a62c6802f68c4932d8e10c267b5808b921030c3125a47b8013346273cec48c4d73c266452008170a),
(0x920f016053051826000f43d801e1cf3800,0x8c1ee6b16a4a0e6290620801880e00f8c1ed7254b620e6290620801840d00f8c1ee6b16a4a0e6290620801840a20f292307b9ac5a928398620801820920f845ec4b96a698a8390620801680601f0117986a000d7a06ac4b40357280396bc71c61421c7ac83883481003d00600a04300380352227599c083ca208d2e6b091780012346273cec4ad07881507b4a6005af209cc40d211888f634114b8207b1a971142184097886d72c8c10c247b5808b9200912e131e51b4204bda3638c410c4f4b02d245c005180c),
(0xa20f016053051826000f43d801e1cf3800,0x845ec4b96a698a8390620801840e00f8c1ee6b16a4a0e62906208018a0d00f292307b9ac5a928398620801860a20f845ee6b16a4a0e6290620801840920f845ed7254b620e6290620801720501f7b07b879803900d7286286180257207a003171c7a861421c7ac83883081003d00600a04300380308183709ed4a88a41e20341ee2ac43091ed6022e49945881707b0e80812f68d8e310400b5e4139881a4411a5cd6122f00c227258d7c4800812f10dae591800912e131e51b4012346273cec48864684097c58e051a0c),
(0xe00f01e051850c26002749d804e1c03b80,0xe68c1ee6b16a4a0a41882006303803e11735e651d885a4a41882006003403e1173dac3a8c85a4a41882006002883e116bdc93acc8530a41882005e82483e117b9ac5a928398a41882006001813e117b5c952d88398a41882005e81413e117b9ac5a928398a41882005e80893e117b9ac5a928398a41882005b80493da800c5a70035e80cd0ce00d5ea00e40f5eb12418420920620c001802804810c00e00c23135803262e788234b9ac345e0005cc189e9534c1035e91398830c6273cc00a62c6802f68c4932d8e10c267b5808b921030c3125a47b8013346273cec48c4d73c266452008170a),
(0x121f096053051826000f41d801e1cf3800,0x2307b9ac5a928398a41882006703803e307b9ac5a928398a41882006683403e3073dac398885a8a91882006482883e3073dac398885a8a91882006402483e307b9ac5a928398a41882006481807e307b9ac5a928398a41882006401407e307b9ac5a928398a41882006380887dee1eb0035ab1c700448500c40e5851c81860871ca20e20d20f001802810c00e00c43091ed6022e4840e2346c4a9e24416a6c4ce2bce0091a3139e762423111ec682297002d7904e6206910469735848bc01025ed1b1c6208204bc436b96460c497918d7440107160a),
(0x920f1a0051850c23000741cc0f01c73b80,0x8c1ee6b16a4a0e6290620801980e00f8c1ed7254b620e6290620801960d00f8c1ee6b16a4a0e6290620801960a20f4a2307b9ac5a8e6290620801940920ff8383402172861000d7908387307184280250317b47b842c79882003d00600a01201a043003803089ee681888a461101a373e2962061600484b5f17002f48c4c411cd2140f59d914a8c1035221a18b73c017b443720cc4886d4b8286440f041a08),
(0xa20f1a0051850c23000741cc0f01c73b80,0x845ec4b96a6a0a4398620801960e00f8c1ee6b16a4a0e6290620801a00d00f4a2307b9ac5a8e62906208019e0a20f845ee6b16a4a0e6290620801960920f71800d0216104908380257906288300317b842c79882003d00600a01201a043003803105a3021ec8b920125881bdc4684221bd007322d494807a8e98b166188287b9208b1a1031c3121aa4bc017b443720cc48c4e680284c58f041708),
(0x221f096053051826000f41d801e1cf3800,0x108a48c698ef2a96870c41003341c01f183dcd62d4941cc520c41003481a01f08b1e97150432d4768c410031c1441f08a5af218ec5a0aa70c41003341241f08bd8972d4d3150720c410031c0c03f08b48e4a0af3a96660c41003340a03e52460f7358b5250730c41003440443f08bdcd62d4941cc520c410031c0243ed40e4001ac2806af30d58072e38f4007ad38e50f5907106107800c014086007006110de4039b1624027b4697110c088236352e245e00048d189cf3b121025e21b5cb2304148c047ba2c6840e2346c4a9e2088647b1a08a5c1025ed1b1c620801225c263ca368c4c484046c5cf08160b),
(0x121f540053051826000f43d801e3cf7800,0x18a20e08f00c40e5e718520d00f5e120f001802803805807810c00e00c201388c68ce9788834b80c0c5ed601e51894933822191c903c31634e83400a2ba2b790434bd8d045c1001306),
(0x221f540053051826000f43d801e3cf7800,0xe50062072c28e38f0847906007b07000c01401c02c03c0860070065540c74440c5bce83400a2ba2b788647300d0c52f601e5189493382220d2e030317b4c54400f5b227510434bd8d045c1001207)]

set_option maxRecDepth 9999 in
private def d17_14 : Ds := [
(0xd01f540053051826000f43d801e3cf7800,0x526307b9ac5a0e6290620801a60d01f7a801182473433c438f8369c61403d33049479c43c01601e00e00a006043003803428e0815c67c56410d2f63411704411a5ec6948e0086460409745af514c082d887c4e11012f2346b73062238206be296002e6344f4a864011608),
(0xe00b12c06606c003600c63026064c361a0,0x8c1ee6b16a4a0e6290620801ac0e01562072451869c3340ac2b88106242983a880801d4bc79c3ac00d6940257204ac7b003503903d0430038031018e5052d7aca4035c71952233ca20b22a7400d5840e6b0a353d0239880821ab1c531820cc59d444944073585229e8090076a4667290f4a08081dcb1c4c0115ac099ea5b9a07b941214671044c728056c56f3a480819eb1c504024ee7a1a660c20695ee3314313c0d3b8624a8240894c6816e895e0190e84bd6d718834bcc07362839c864b4707a220011c14),
(0x81e1f0001430399460bc1cd780630001b0,0x83c60f7358b524c520c4100354103c3183dcd62d4941c413148300350100d603ab5001205a07a758c70e58062072a78c68c29009018660e28671f0603200c01c02c0860070066281ec390434042061ca65bd2e118a07b0e410dc100caf7104a099020b0e62ade9880413b1e059a29298a063ce3139011058931d6f81408015ed2194770c83728a883db101c4c098ab7a62020d4e7a2066c40209dec024d1594a67802223111394c03910c885cf021a0f),
(0xe00b14c05c07800298032b01826b0361a0,0x2307b9ac5a928398a41882006c838054418c1ee6b16a4a0e62906006c03802d4f0eb18f0ab18e1a71a80ad0cd1ea1ec0c50a620220402906b1e71e818900a40c54b00d40e40f410c00e00dc023cad60466101cf10c8a3058d20d0f3018e8adaf00dc76b044404a7102096ac31528e20412f58625039ed508851b021115c7029f14b48063903535eb3340f71c2428d0200c8c321c97b563219ac021f15b804435833b9eb30807794287352a4308082c697c4c7508104856f894c82020c6a47159ca20414d58629021d12),
(0x83919805c0780029803230582631301b0,0x106857806206a03a07205204a07a05a02200c01c02a087f0600700632218d02dd133c640396c7c4a830c04735e60b10520daf300ac8b9032190e02df163441538e0836292882f4b8b0545a0001207),
(0x87817000acc166081a3c00c7860c0319b0,0x1183dcd62d4920c4141cc50035c10316023008c58968c38c68670052668808818e79018f08f2886007a04200c01c02c03c08600700603bd0a2058928d43231e041a2729c097b1011896a1056e401af81d283bc04185828a9446010733cb1185227ac0e445a7489677022f4342801d6f4b043504415b8e08be084906663d503c4a001190b),
(0xe1f1c3c70f3f83f8000000001e3cf7800,0x2307b9ac5a928398a41882006d003f840840440b40980a80780680580c80e803802801810c00e00c241812b68991520e533dca8a4105a92031468104e62a010729893bd07299207aa0e5a0e62ad504ba20011006),
(0xc381181d8380e38e39f87e000000073b80,0x1ee8c1ac5a928398a41882006e030e06307b96a4a06209ccd2918006d800e4c0340640d4c712220106700f40e40180280480580940780880a80c810c00e00c0531109605af398a46250d3c1e01882a4a16783802185c84ac0a89cc57910969d91020e900c4671621021506),
(0x206730cccf066018030003c1e1e3cc6000,0x8c1ee6a0ec598a41882a4801be02263736307b16a4a0e6290620801bc0206768c6bc03103903d02101182c02900901903500600e01601e02602e04300380328126735023a8220806b6362e3112a03cc76c5c5418a061d018892b4a80d415f171cc11016530e246b12a021cf2c0cd380a733d4b6b109300ab52428634e2080662916e6b022035862446b298a00a0ed6092b02150c),
(0x667c0ccf0078000780f301801e3cc6000,0x2307b9ac5a928398a41882007001819e0f8b9ac5a928398a41882006e80199d4f00840e5c500f40240c4cd00a40640180380580780980b80d810c00e00d491022433ca1180c558828531c90880d190d12a9ca49411585e2330a6682270b04e4082d49066515c0088066b93150ca05b0a7425aa7980629c415b589708051852d238ca02140a),
(0x2a810fc00f305999e23c00c061830001b0,0x8c1ee6b16a4a0e6290620801ca0802b8c1ee6b16a4a0e6290620801c8055018c1ec5b9a83a926288241801c604b018c1ee6b16a4a0e6290620801c60348141e307b9ac5a926290620801c402a818c1ee6b16a4a0e2098a41801c20006b51c4284240215203a803d01100901903502d01d02500600e016043f83003803014c911c6b505041c54f71406834223c40c2bcc85a540338878a1a319131519d0680a11450f6140682c6450225725b031d02044ac4ac26105808a1e65c0ea299241a1a78010531c4153130018a882541208f13a002519656242048d462b4ee220e8009465c5892a8a64906871e00061510),
(0x2a070f0c0cf0661f82f0030180000f7800,0x460f7358b525073148310400e701a03a93183dcd62d073148310400e601503c22f7358b52507104c520c00df01303b5e00881e99e01481c81880cb4a010a8209401681280481a80300700b00f021801c018828880695a8e42a92e4181069e2208d2c5a1a72004100ce85c5892040b139a450d8962c0d209f170c21009a41a9693b0013ad42234684a8a64a0ee0b600080491a16769142005883b48b50c41011475c589414ce028ef4360903170d),
(0x28670ccc30f1861f83c0000001e3cc6000,0x62e307b9aa4a0e6290620801d2028678c1ee6b16a4a0e6290620801d00066702903902102d01900903500e01600601e026043003803014266352e5096d701e642e2c29c0112cc523869684402356988ccc301a9714470ad0530128386226a841028832c4cb4b5606182e8bca20044d20cab329820a5641998550160689ec30cae088206292d22ca30880552571690c2095691988d500c53b521409ca018092a0e16894e020f10),
(0x2a613f003c31618198030301860c0c61b0,0x1183dcd62d4941cc520c41003b0098c2a4c60f7358b41cc520c41003a8054c2c49050d78a58013070a60022052062b5085804206ab3804a03205a00c01c02c03c08600700641b22069de85b949020415c5853a8e84882c2ae00105510190f824aa0256131dc8114a0335497b1c2598a07ada28852e5012b1050661ca20a62a39a0502107005844c04b1b160228ed88d284814b098ed608ac3a1641a9c9800a033d6d08c49720ec0282412e0902190f),
(0x29873c0c30f18606600c3018060c0f7800,0x1183dcd62d4941cc520c41003b80700ec5c60f7354941cc520c41003b40530f183dcd62d4941cc520c41003ac03c0e678032d28062a58b4806a052042012c0826005a00c01c02c03c04c08600700606b988398257ad6c4b4a01382a320ed8804e23d611040341d514ac8e681ec29e2859841024645c58852c0c139aa3a4c11056941d835340c2996a4b82d8004102d2a445a3600235a84861c891040b1a50c391401888d3a5ea0a00c5b5261382a2b40b2a0ec7982e03150f),
(0xe01919805c0780023807260700e6073980,0x460f7358b525073148310400ef07011a5e1161da34221a3d000aa0e38201ea1e01aa12008b8c39839429c01c99a014b1e00c810818c0a4027c1803021801c01802a71c4c699232808873d61331a2184114b8ed7a9c07b585198412100f6b10333925200a67b563621d1828ec58901498046bd65730664040f4b46c3a1c2681cf3146810488280c9636047ac413a9a38393100086438ab79d8d011cd599e81b0a0321ac21dc1594c5431a483971014046accf3b988215867816d8a1c4039ac30d0f5144151dc383531001af7208130865015867916d521c40158d7986b438047b96569868614887980c7456d012019),
(0xe03119805c0780023807260700e6073b80,0xd0250294ac8045387048187846240350156a07a403963803d62869c63c031830f8300600a012043003803081e968d8743845221ac345cf58080299ee4056c69005439ab0b0cf201ae4182c7aca4039ab33d0161422182077a9d14c60a3b16340926201ed5a1c60b0a20806b4ba0d51c06435843b82b2900c33cab6a90e10d477052d844040158d7202b33c8563cc04362b7100c798a86a56e2918e400cd8ade311d4d0c1c9880042b56679dcc410a86b0067456f001d14),
(0xe03919805c0780029813230582631301b0,0x2307b9ac5a928398a4188200780020e54b00d40f5cc0e512f08b1451070cd10f1253e0ced14e1c61091a818a1ec18f004401803810c00e00c836b9062b1eb008255262e801e700dec6b966414832218d02dd133c64321c05be2c6882551e20839a9081ca6898733cb1828ec5890149860419e43b96d60c866340b7c50e181ed620a6724841b9ab33d0560064731a07a22530c8f4380d344ac181cd618a87a8820a8ee2c1a988064699e07322540c0d72081615e6011b12),
(0x29e1fc0003300186600c3c1e0060cc61b0,0x1183dcd62d4941cc520c41003c80fc02c5c60f7354941cc520c41003c4053c2032b50e58c70072062042d60052d48a6805a06a00c01c02c03c04c086007006a0392b61043684226440553e0b314c0620e1689eb02dac1b8ca2a12a4b811611a382c0d71d8b2186a2a0e07b886895a37254d20d875c007401eb28e24698e0694885bcce1940b388cd7a18102150b),
(0x320f0781898130230307260300e1c73b80,0x2dc308298006818a5035601abdc24c01ebc828c41441e00500300900d021801c0188237300f4c5aa1046f6b1c45240b290113bd0d819807b462224aa0a9c900c4779a21031af484832a04522010330ed8ac221bd2a6ba2c0002a48c4e699ec001609),
(0x6067c0ccf0078000780f3c1e01e3cc6000,0x1183d8b41d4920c41734c5004181c313183d8b52507734c520c41004181c133183d4941cc57348362c41004141c113183dcd41d4920c4162cc50040c14313183dcd5250762cc520c410040c14133183dcd41cc562c83524410040814113183dcd62d4941cc520c41003fc0c333183d8b41d4920c41734c5003f80c313183d8b52507734c520c41003f80c133183d4941cc57348362c41003f00c11307c5cd62d4941cc520c41003ec0c0cf08bd4941cc520dcd1058b003c803c4708bd4941dcd20c413158b003ac034c7183d07315cd1054920d8b003d80344708bdcd5258b20c4141cc500380030cf08bd49735073158b20c41003ac01c4f183d07734c520d8b10549003d801c4708bd497358b41cc520c41003a0014cf183d0762dcd20c4131549003d4014c7183d077358b3154920c41003d40144f183cc57358b20d4910507003d001447183d8b7354920c4141cc5003cc010cf08bdcd62d4941cc520c410038000ccf183d8b525cd41cc520c41003cc004ce04206203202205201207202c03c04c01c00c05c06c08600700662ac0a4a0476058b024c5789470882d49066515c041c0f73584594641804a4ba2d78441744032a4cd214c069d028856e525e0891825c062081c4196264b5ae004c51c487139a50082821cc3299008b98259da7400ac5b62e7998b78228519303b9a1018a3410474a86083c2c1116b63c07428c98156c3820f2a8c8494cd020e1609cb181113)]

set_option maxRecDepth 9999 in
private def d17_15 : Ds := [
(0x2e010c3cc334198660cc3c1e0060cc6000,0x2307b9ac5a928398a41882007d034806307b9ac5a928398a41882007c82a806307b9ac5a928398a41882007c0158058b8c1ee6a928398a41882007b80b80611798a41882e6b16a4a0e00708002ae0320c20120e08100840440240644300f40b40d40a403801805807809810fe0c00e00c8e6c46754120418a0789678a02c1b9a441d504822323a20520506a4418c16c2146a3106e425b13c1403a1d003c861b4aa4808c13623584c56400f0a04b3844902d833114505170a),
(0x381930cc0cf0619e03c003c1e60c0c6000,0x8c1ee6b16a4a0e6290620802020a8198c1ee6a928398a41b16208020007809736307b16a4a0e6290620801fa0381923c6a400903902180403d03102930401901103500600e01601e02602e043003803525d0015e78b4c62816d706224b022602232a0cb2340e7b16a224a3734d10298f595241804742e2c784a0599ae1282c498ae0316a125a162c02314911b42c581a22162608d8b2b423311c2010605a0ed131e103160c),
(0x6199c0ccf0078000780f3c1e0060cc6000,0x107c5cd62d4941cc520c41004100c33308bdcd62d4941cc520c41003fc0c0ce03207260806207a05201222802204201c02c03c04c00c05c06c086007006c5c5e54400931d498bc24801621a0e07b9ac22ca36b8063a05108cad700620a227291cd008c524467090606a927121e16b80441c31114674140e6ac8c30dae0202521c623340e29d015888602140b),
(0x620f0780898130230307260300e1c73b80,0x96001af70f20f5006207ae30c20f58941f07061078d20a3105006a00c01402403408600700620b5e90394b1b165202277a1b0308237b58e229202ac90021e78b4c4416005b0d169c62524017362f604097304a7986d001907),
(0x940f07818981b0230307260300e1c73b80,0x1af58f7006a062e58c2007a941f06f20a3106904907001400c024034086007006103dcc1ad2a68965202276a1f030443730117a5aa101ec705a91ad4a4b80219987884a4582067a1b13840c7a54d71043291687820c399a8214103b16d89823789406a62c7280e4bc6661c2200160b),
(0xaa01803c0f0078199a3333198060cc6000,0x460f7358b5250731483104010805a00a93183dcd62d0731483104010705500c22f525ae5b1073148310400fa03a00c22f525cd62d073148310400f903500c22f31483105cd62d4941c00e50005581c88600c81080480881281681e80700301a80b00f021fc1801c01918b88cee834083140f124f14054e191a20b12b800418c12a2146e3044d7106a82411508266a6008b8ae005a32298912c415440e312096844e8014430da570c8d1058a5c00b6010e23e2768dc113483531300006e23161409a705120d),
(0xa81980cc3c01e00678c303c1e60c0c6000,0x62e307b9aa4a0e6290620802140a819845ec5b9aa4a0e6290620802020681903911403102102900930403d01901102d03500600e01601e026043003803190023a1b173c206b984199e50ac0d72cc522461639a03104b8b0616b80b104a4618653380c4854d82c6403dcd3c5025b5c0130a488566039ab0986c208a4181a83ac4e785c53344160d700004e09065419a702140c),
(0xb00f07818981b0230307260300e1c73b80,0x94460f7358b51cc520c41004241601eb7801a06ac48f50860c20062a60f70940578a3105001400c024034086007006a4b802199878844063d011ad49688236394d4c5e021560819e86c4e110dcc045e96a8a44020661db15844a1b00e6c52f501c978ccc384442a0103b4cc8ac221bd2a6ba2c0040c7a54d7104301150b),
(0xae01003cc334198660cc3c1e0060cc6000,0x8c1ee6b16a4a0e62906208021a0d60162e307b9aa4a0e6290620802180ae0179c7b079403520483002183801900901102d10c03d00600e02901601e0260430038034806c6b82f1114b600253262a789cd00ce85452f23160788a98a8265246b7344f0900d038895202778d2a02c816c5e3129201388b8b1a30242a2b06f209641b80a4a047685ae03c8a3c5034b40978dca42c8702170c),
(0xb81900cc0cf0619e03c003c1e60c0c6000,0x736307b16a4a0e6290620802160b819845ee6b16a4a0e62906208020c0186779c73c5340190357a401130411403d03100e01601e00602602e043003803080626ad063918c02c8e6886133c83009075c58f08c807890c8b4277340f329915952b6004e29223698c57018b5092d0b160118a488da120d6f09d8868804181e2622270ad8b69483704cf0340b799cc510a902140c),
(0xab64319030782182cc4cd800608c41a0,0x460e7b52a5b0c541c4120c011204282c60f7358b5250731483104011202428c60f7358b52507314831040110009a0c60e7b52a5b0c541c4120c010f008a2c60f7358b5250731483104010f001a8c60f7358b5250731483104010e000aab9641c41e30424a1cc3d401a91224c3102dc15205e1d801e9500dc01c80a80680280e821fc1801c01980e3aca40a12f038af1a16a310e532c2f044e97090773c8a2b0c300522881a51996c191803a9ae4c50b126262b5f0005624980183e2d2b90a78c102c487299e0089093c56453103041d169ce870d402b22f23cce59cb00c500061b0d),
(0x2a964319030782182cc4cd00060cc41b0,0x1183dcd62d4941cc520c410044c090a3183dcd62d4941cc520c41004440228708bdcd62d493a0a6190410043c002a6638648e58a79020f50052c08b7007ac4092083054004276007277802a04a03a00c087f0600700662ad2f044e2705007954708ccc7044b7a411341a5599e5106297400453103041d169c602292c70507694cf0082849e2b3a1c3500ac8bc88538803c19178c6461d404ba2d4196f114104c5c1031a0b),
(0x5871b01c3c079c0600c001c0e70e073b80,0x736307b16a4a0e629062080228058716bc7b401903960462403152c1ac82401201601e00a00602602e04300380362dc029069104c1188106b8ec8a12a780a63ad11204620410c6ba275818e514261a4842980952cee63d4903d853990b218ac5100b7c5c9011408),
(0x6031981c1e07c00338601800e0e6183b80,0x1d2006c1824c2c241401280a80300500901680d011015021fc1801c0190a05bd2e8a9881880a399d05b4221860d32e2a01c430c1cb344e052969610b074500001305),
(0x12a164319030782102cc4cd00060cc61b0,0x2117b9ac5a927414c41882008800052e012031261880085810c900d5232081cb00f6060ef1ea10c00e40940c405407401803810fe0c00e00ca07b162424e6098a07a56811dc11052502d8f8b4c8538803c19178d66788058262e08c8c3a809745a8011b06),
(0xa9913310cc78001e03030d0660c0319b0,0x8c1ee6b16a4a0e62906208022e05e018c1ee6b16a4a0e62906208022a00d1982813462453000901903d0296288204b00394bc52c5b803101102502d00600e01604300380320c0d499113a8aa4981178d842b860491e65b4ea28c806ace6895285012b28dc8618811310f82da074464035453c509330225bdc851e004a80b7b891195830248c5990551dcc03d025412b09c086b04478d61524ab7b88c19803200ea4b6282ad2052ca471d86180eb1890969181021910),
(0xb991c3130c66001e0303c060060c319b0,0x2307b9ac5a928398a41882008c016606307b9ac5a928398a41882008b006e05a91af04d20a00940440f5cb00b40252d00c40e58710c1e710f008403801805807810c00e00e307b582328ae0844a6b1317c1603a00e2997160de3201ab49a2542822025cc6c54f5806823165518e93140820df1734ec089c95c0ef501071b92b330a4000e870cab3308f190093a1b151560190a95b50651d0702ca3725862240b2054869d8302190e),
(0x48a164c190306626022c70c186080319b0,0x2307b9ac5a928398a41882008d02102e117b9ac5a92530c8838820089800d26117b9ac5a92530c883882008900052ca316d12600760304c12718108820f0a91ea00f40e40c404405401803810fe0c00e00c603bcae0a9062106e398af621406a5822822b81824519cc1c5e58004142d897b4f001d0f0096e48e21089285820f8b4e41b8aa01d917986453ca081e26728cc200b0745a303170a),
(0x1b811c3130c66001e0303c060060c319b0,0x8c1ee6b16a4a0e62906208023805981526307b9ac5a0e62906208023201b818286bc01980c83803d72c03158c0394b401143c02d00902502100600e01601e0430038034a80b088911b5841b411519658240963d413b50b120e372566614803a00e2997160de0190a95b50651c646822552130310604292589dab01d032996d4b888381651b92c311201adaa408e409060518ab824ed02180c),
(0x1b811c0d303660118030030181e3cf7800,0x8c1ee6b16a4a0e62906208023a05981526307b9ac5a0e62906208023601b8122c49483858c82802952c0190350090397b463c5b802d02503102100600e01601e04300380341cca7162b4bc02081246362a1ac22035835452b218a04254f8b9a73810e49965629e70214c5982572483009cc6c42f580ee53106495eb105a08a86b241203a1ea331ae494c5029c76c52f41d00331ca8a56f601cb20d023bc283958a4bd6e3000c1adee12024390617ad9073440021910),
(0x5e0110cd0337800780c003c1e1e3cc6000,0xc5c60f7354941cc520c41004780bc0308bdcd62d073154920c410047403c4308bdcd62d0731483105490047003c0708bdcd62d4931483105070045c014c6b18012032062073078f6807ab2802205a053f0600c01c02c03c04c086007006a49d862bd6e400a04998b408ea084406b065899640058f10d2d52c862b411121678052a038e85c5857844d010665960c1040b20cd12b58a481683b8ac798c568228128303a40e3ad4f321855240b415d161cc04a8e5339af5a0411ada521990014c7041a91290104150f),
(0xd60110cd0337800780c003c1e1e3cc6000,0x42072062012b18022052b70032f68b28b4905805b039f0600c01c02c03c04c0860070061101ac21a2558d620c184344a0188305b48601623315608094d4c426281ab0a2074892a038e85c5857a40e3ad4f32185105608198d244a53016d0a60a388411ada521990018ad0404859e2100180b)]

set_option maxRecDepth 9999 in
private def d17_16 : Ds := [
(0xc1e164319030782182cc4cd80060cc61b0,0x29a4144162da29e7c1a4624a1922dc30230e21800700300b00f021801c01940f3356849dc1105315958f800c4530683c1cd8806462907839b10044b041af61a2920d40835c93c583230106a1675242202d8d7c0ca4ac49098b07b62063609510400c46b1052f340ad881441b1c881db103064041a70a14900140d),
(0x61f1541033606181a033c1401e3cc6000,0x106822802b070560f68f30938c28f40959f06608230c1846107800c01c08600700620bc041992d8a864480415bdd1520e6041657362c0102960c4e53d63201e913a2c5046473d2060a2b520f02b9660362c1040978caa698841b92f02c516280323d6e0a149619106acaf0458700160b),
(0x88b15410c36061e02800cc466080c61a0,0x460f7358b5250731483104011f0044a94e2561183522c41c805e0de0048500d801881280a81a81081c80e81680680281e821fc1801c01b160704c488c45089af2810c89cc8381a350a21224c263ca18b60b008a66ac103c581191cf481888ad41119ab03cf1614834a1c03be2b504456340b7c4e6011a09),
(0x22b55413300078798a330d041830c4000,0xa812c1cc1ec00840c46216e14f1e61c70890450a21240044aa0ab00d42400740b40e40640a40f405403401409410fe0c00e00d6a634698162401cc8684b04c44030101695e9128e029ccb68542424e5024466c5680a047718317c0a0120cf3822e8142c22dca1c5f04818453d638ba0902d202914d89d8300220a),
(0x2067433103378000780f3c1e0060cc6000,0x83c01962403903d02121c00902901103140c52cf8300600e01601e02602e04300380362c0f415d149cc041dab610a37194973c61809640292078c4e8ac8120c0d508f14242a4808b70a0178d0770224635701ad80725e7820aa62de0828c92c5cb7818951a050b8e87018b218702a9d04b1e400e2b00170c),
(0x4199433103378000780f3c1e0060cc6000,0x8c00881cc1a01081481eb120048189822967c180300700b00f013017021801c01a9207b44e830815240e091f15886b601c643e2929cc56820143cf1118a00b16d808ef0880f6955048ccc5be0e49a25028c503da164167108307b4ca02625001609),
(0xde01433103378000780f3c1e0060cc6000,0x1cd8c1ec5a928398a4188200910378063073dac5a9262a0e20906009082819e307b9ac5a928398a4188200908186663073dac5a9262a0e209060090008666307b9ac5a928398a41882009000819cc73e0d0e0cf00a40c40e40f4024064c100840450304508700380580780180980b810c00e00d2a03c617456412d807190f8a8a7581e1728a333121134112194580cc56822243cf00a0ed044867160320c0d525023b82110c106a8c9214a63820d6096809d006b163291c605190a),
(0x710155403300078398a330d061830c6000,0x1e604312716e1651230890eb14f00840940f40b40640440a40240c40e40d401803810fe0c00e00c2270e2f040e822d2a044a33920d29cd10344b82122099e7441d1280640392c7c42a5ad202914d81d8339409119b05a0220a0d13820f7148353d6c838290106a7ad9074520001a0a),
(0x88f0550c0c2618198300fc5678a000000,0x23073da93a988598851882009202241e307b9ac5a928398a41882009201061e307b9ac5a928398a41882009180261deb20818700540852312b1e11250a71c108b1c718410104804e04f00e40740f40b403402401810c00e00e116bd2a220cc7254c3c22072da86292b8440f3b50c4aa205c06d41c4138dc059a28284453906e5c4c04014b71d827a4220b9e7019712a02222ca079e261844e398081c5e5031c0a),
(0x9870550c0c2618198300fc5678a000000,0x460e7b5275310b310a3104012604483c60f7358b52507314831040126020c3907183dcd62d4941cc51040125004c3c22f7358b5250731483104012300447c0641401ab8e3d6306010b0e25600cb823c241c24a0c241e3082d2008bda09c08609e01c80e81e816806804803021801c01ad007a582884ea3ac035243112188381cc50a215a56801d4c1442f488271b80b34505080ce195e7690411116503cf130c4129c8072e261882e79c065c4a8042109),
(0x41870550c0c2618198300fc5678a000000,0x2307b9ac5a928398a41882009382241e117b9ac5a928398a41882009300261e117b9ac5a928398a41882009200223da320a16a1871eb1ee1e112306120f0084ec1c912518416106c04b04304f00e40740f40b403402401810c00e00e11230a37a5666b1690454379e0830083105876bcac5a8114bc6881d6062067509e909d007314188969104a7201cb89862090af00dd15984173ce032e25404445940f3c4c3031e0a),
(0xe10115403300078798a330d061830c6000,0x8c1ee6b16a4a0e629062080250003196b032828448c02103111422401502501100901902901d02d03d03903500600e043f8300380360c80829e974567314111250d80569502042b1b119ca0488cd82d01088e67020f28d0b480a41b6076284131de0838a3430640412e5be2a011908),
(0xf10115403300078398a330d061830c6000,0xc58c1ee6b16a4a0e41882009483c404a80e912c1230a11461670ee0cf00c4084891ea1cb00644500440240744300f40e40d401803810c00e00d2052ccd21c6c2a92b881a434185298e94022a809a729a0d48961045205a8ed2186c2a0077182b7b4a24a960890ac6c0607b903130cd204835a9cc83d310380f604885b443104e67220f2c402098ef441c5880e5024466c1680ad202914d81d83011c0e),
(0xa392540c303860460c03c140060c319b0,0x4104143923d641830c30e018bc601a81281c91e11411c01681e808803007021801c019cc5431a381011200cb38de9520a323d6e01931428833b8c84be250282272d301bd8073c0a684901a04321cc902171714225400e636297b9ea0404468e21001709),
(0xe192540c303860460c03c140060c319b0,0x2b04001306003af58f30042f69078032c39070b28569028478e1807247005a07a02200c01c0860070062081ec5ba2d4a8e62a18d1c4808100659c6f4a9051040e629f16ad295016110e24730a63a18d24460810602bd6989d46190e9301cb8a0a41acaf02511518035902a338af48c8e79c0a34528001c0b),
(0x46192540c303860460c03c140060c319b0,0x1040052c50b30b18f18e38f3004202a033038d7107804a07245847805a07a02200c01c08600700673150c68e240412a02c221c48e6082c881307356a394c8634911820321cc902171714647adc032628510674980e5c505191cf381468a5001ac81519c57a4644ace051a2e2844b7a4107458a001a0b),
(0x1e614cc0f0c606001803301801e3cf7800,0x1183dcd525073148362c41004bc13313183dcd41cc562c8352441004b813113183dcd62d4941cc520c41004b404cc3183dcd525073158b20c41004b004c4f183dcd41cc520d8b10549004ac04c46e6c60f62d4941cc520c41004a803cc2f08d38a1807a013068f70042a0803206ad48f58c7805206201c02c03c00c04c05c086007006743a202c16f6994903483308ab090604882b8b1ea20c0f5303112565301a742a29638a63b589429cb00c804b161889ea3140d5a14e4b0e53010a6362e4ac032258b0944f50169604857994306190b),
(0xc4192540c303860460c03c140060c319b0,0x1ae00552516516f00a4ec1c70ad12e00e5e608b20812314c00948900b40f404401803810c00e00ce62a18d244608100659c6f4a9058b20b104ca2b5220a9714820f73083038a77a1464a80972c2379182394c863491182001ac81519c57a50031de42b9ab19068714ef4c4c0105697aa0e64409580a261203504c54020d2307138c8959c0a345c5001a0e),
(0x2a6170c00f3061981a03331980000c61b0,0x83832823c5b801161482843c03103963803559c33031c02102d01900600e01601e0430038036016810465238e530811521a70a4a60822753122400e54244b7b0c141de08104c0c4641b200439f159ce8004832c04c7a0f07b08200623001908),
(0x26614cc0f0c606001803301801e3cf7800,0x1cd8c1ec5a928398a418820098009985c100860b18700240d40440640f58f18914b00a40c40180380580780980b810c00e00c8302c4154189798a06a0ea8a56e20c09089915bd401912c584a27a8a6644075352b418a04a0ed629cb62de08a0861c0e0298eb635ee520830098a7c42b4ad87041e52190301170a),
(0x8b8140f03f01e0199a3303018060c001b0,0x913c2144305b482883002501133441431c01902100600e01601e04300380341c0962cd1511e742c89044ac78c6458107695cc318aa00c824060720db05b0b1301c74012432e2f194642b0e86ae06000e54052478cca08940819ed4c4a7400cc2262a58ca60048354128698ad0404450e2100150c),
(0x8e614330fc078001e00c00c0660c0319b0,0x845ee6b16a4a0e62906208025e0079973c7b842c83040c01121c69401933402d43451c02102942400e01600601e0260430038035006b4990f390a902963418e52312051c835b58541d0c0404a6a6214a80b3151138de83b60111183045a32022e414f03016c388296a9e85812f385422a18a4810322e2c29d493958023c6859d00188298118d01180c)]

set_option maxRecDepth 9999 in
private def d17_17 : Ds := [
(0xf0f4660787403b30018060c0c01c73b80,0x6b2307b96a4a0e62906208026200f0f49061000d8305bc7985b47b802d5982a03a801a01202202a00a0060430038031882c5a5e88a80d39810229cb894620ad287aa2c004025a50f68d8a291a081d26445c00a9e91ad86408611254b6222f0040862c4979143011508),
(0x130f4660787403b30018060c0c01c73b80,0x7b883c00d5b42a00354a859802549002d5a082801201a00a00602202a043003803334f171170500aa5bc02199278856a035e644121384025a50f68d8a1882f429808a565690103a4c88b843431604be2a0840862c4979143001608),
(0x88710b078068c13000001c0ef01033980,0x1de00300a81081480881a80681881e80c81281c80e816821fc1801c01bc07289ca625a12a9263822b83c842a586801cb544411b58043e2b714895017134187105ed600e38b90208d8d02df14382273c603a22d610c5500f05c5c9001309),
(0x900f4660787403b30018060c0c01c73b80,0x7a01a02a03b05006ab3095104004ab4005a00c014024034044054086007006a5bc0219927885096006122cb110c2262d0f4c5400804b4a1ed1b1442b4103a4c88b8084a981689641ad2850c500b620001507),
(0x80f18c07806b010600800c26d84c36180,0x83c1b401503501d03103901902902503d00902d00600d043f83003803005c57b4c860c4103dc811ca3634222b58043e2b7082f6b0032c5c80804f6b984414620958d02df143822431a05ba25790e6724107c543001308),
(0x180b24c078068612006004c06d84c361a0,0x21173dab619253a90320440099022056117b9ac5a928398a320440099014056307b9ac5a928398a4188200998060560e20f1aa14d18406e06f00440740540940840d40640a40140b40c40e40340f410fe0c00e00d8b024451c481431604850488c45510ef48e2b81808115ab0c5f0600022b56173ccc41066538097c587100ab6858f4b90419de953971300833314072e2748c8a5980f644e903190a),
(0x500b24c078068612006004c06d84c361a0,0x8c1ee6b16a4a0e62906208026a088158c1ee6b16a4a0e629062080268050158c1ee6b16a4a0e6290620802640181569852082c4308082a45346102b81bc01101d01502502103501902900502d03103900d03d043f83003803200ef4a9cb1186812de50c5b06018b0242824462288a86b010745612254b30e0c89c0419de953971300833314972e270106a7980b74527031c08),
(0x1819268078068c12006001c0eb01c73980,0x8c1ee6b16a4a0e6290620802700c0238c1cf6ad864a0ea2906208026e088238c1ee6b16a4a0e62906208026e050238c1ee6b16a4a0e62906208026c018238044247a81b461853463801582423c03102102500d79401d03501903902903d02d011006043f83003803280ce5118f0a4e11818f7222b68841435838ba0b01cc02a14e811a92152c3996e8a80e780e2092051b4c53b9248322a028a77a4905c4c0041c08),
(0x5019268078068c12006001c0eb01c73980,0x422b621cf51da9310a110c013706011c60f7358b5250731483104013b04411c60f7358b5250731483104013a02811c22f7358b52507310a110c013700c11a9a11e2de41e3ca38c2d440241600e81280a81081a80681881c81481e816808803021fc1801c0194067288c785270152c3916e0a8c20a1ac041d158c8553cc05ba2939ca6538097c184290ca600eb8b92a2a567241f1300a43314972e270044f5b810645a3041a09),
(0xa99153073059822188010c06e600c61b0,0x20f183dcd62d493148310401390054cb0a35011a01481ab5e012c1a31c35600499818e2d401681c9ca00e80c80880300700b021801c018c0451d682b1a920c0d620f15a5c052568215a660c830352b445ca38c805b12d89d0a00c8e524e86ad8111c062b9ed8aca603d2a0c44b6082079da68956e03127410ce2a8600896e6986579cc502c415452f3882572cf06bcc020c09721713b5853002a62e074bdae020411c08778c04729877b528011a11),
(0x5717807605b0203818260300e1c43a00,0x11835cf4296961cc520c41004f00a413183dcd62d4941cc520c41004f008612531049050270e08c70908b4106801b070c48720a60870f5086824805a06a05207a07243804206203202201200c087f06007006d70081122251bc063a1492848c5a5460082c19e2b7008d0bd032b04a4980111c6c8ac411ac0a69a2f4b5c4004481962f4acc0129033c42f73464040312892a018613c58b139a4008251a22f02220b),
(0x247163070c58620986038080264d061b0,0x2307b9ac5a928398a41882009e8144850e20f08620a18e1ec0074cf1a800e4045ab0cd00f4c300840c409402401803806410fe0c00e00dee30022614f16b9a6008272a22f7b9a53020289c232216c0455032588390c08262e18c8c520105c4e9011a06),
(0x25917807605b0203818260200e1c33980,0x18a40e3984142d029800c81a8dc09201e81481681c91e11a242006812808803021fc1801c01bdc0194818898d320092b0275b88033125204ea7214901843644e15a085030ed4ba264008549dcb6b0c82b1c7245b0301ee6888080e250808541d8e4b5e6220a0399a9745846140733d2e8a0227a9a082e2e1844d5bc10545c300190d),
(0x45917807605b0203818240300e1c33980,0x81c8245a07a86384346ac03963c1b853002503103d02d03502101900d029011006043f830038037b80329031131aa480c21b2270aca4031ae3c4cf418074308b7254573da2202218146732089045455b0ec4248082a253150c71c116c0c4105ed50e0b744011356f1c151701ee0144124183698ec520045c4a9001a0c),
(0xc71166071858c203840300c00e1c73b80,0xb0853890805266807267104106007b04806a67804205a03200c014024086007006b0292620d020940641c2d23cab714865200c4c4eb2910b61a2a49c04280c959e2c428805992a6b10128085430cb725472014b618284bca523126021713a9ee68203308f108c41801e96c54e00160b),
(0x138116c073059820180c2301806f0319b0,0x422a4ad8d7b90539883104013d02013c0a4143981dc31c41c21c21a31e00480880c81681a81481e81281c81881080300e80700b021fc1801c0198ac428045c4690896a4820f8b4e04ad4829d8209883431a033e2571c227a54d6396020d88780cd895c20b56f0415171c227a9a082e2e3b5c018828810ef011c09),
(0xc10f19805604f020381861c30301c73b80,0x7906247286386ac4304bc02141882483400a00601201a0430038030050b70d2d3bc4c39810524a88902043c624b58b710aa6b0107c4ce08c4973d688b40c214103bcce8a861139206a22b7802f6a44e59103001208),
(0xe00f19805e04f020381861c30301c73b80,0xf60c71020568d5096004ac40a5807af20f4097802401400c0340440860070062184116a5c85bce68316850091484085bc4669d232918a7820d31dc461410538ef898411adcd4a90f0086f0250e5b6212a88081da67458c214103b90f518cc380a44b9105212b040e360a2600150b),
(0x420f17806605b0203818260300e1c73b80,0x460a4ad8d7b90419cc2094013f00069c60f7358b5250731062094013f00039c60f7358b5250731483104013e0002b94c2da2d039000ab1e39841641a01881281cfc180300500900d021801c01948033102805c739804620500a4a73018522a090a0204b94243d8b198ec825445a011610a0399e974106400e56260b71184014c77c1ca400c762d250910a618e08152f5208e035e820d82094a46400879e2e308605bda98a9c14100531db072d842a1ac041f13b906382054b56c21cc85b010544a9031411),
(0xb818cc104364619823010c066630c61b0,0xe504b1cb18e00a40c5c50ec20c0045af00e40f56e16100840740940b401803805810fe0c00e00c6b039ec29121419a5124100c547191cb4012f8a98b4300321d217b8417822d61970388278b4cc82c0562de04104e0c4641a12c5c5ca7808872c604be2a60dc4625100454b001a0a),
(0x4261163060c58620986038080264c361b0,0x4916d1cc00b40a5c80cf0084cd00c52100440640180e403809410fe0c00e00d80398647a5ca418074306d4b9e41918a4020b89d220bd4e2c1316808342d8082a274b1043a41074466001506),
(0xb818cc10436461982302301806f0319b0,0x1183dcd62d4941c83104c5005000b006909008f68062e58970032e6007ab7087803a04204a05a00c01c02c087f06007006802dcf6248538dc8219638a4ac00c888b8cf8300520d0e7aca0345811012c3b62a7acc5028834c1a873168045e31388720d88715e65c0082380b619e588c647300883e255882f6acf04c58001160b),
(0x438116c063059822180c2301806f0319b0,0x460f7358b5250720c41314014102901c22f7358b52503398a4104013c00017a423824022da39801e81480880c816a1621a00e81081281c80300700b021fc1801c01812b520a1608e660c86702092bd062b069041645212052d85120e130c8043dc58998d20d857020d33d0c29889041c3520a6445835c1202106c7a0116c0ce3140a231704a064181e663a0d414a66290082e234844b6a4f07454002170d)]

set_option maxRecDepth 9999 in
private def d17_18 : Ds := [
(0xe0fb30100719c19c038301800e1c73b80,0x1ec1a2dc01cb9229c014ace41e01680900b00500300f013021801c01802b1a54c7b5c21882b7822a6352052483139e6584c5010ee7c14940c4b534317a580438e081964644a4700a74260a598a433dc082a284b88504109628c7001309),
(0x1e0f8f0100761c0600c00e0700e1c73b80,0x20d20f10900e40a58414700c4cb00780580480980b802801810c00e00c2363d405b6291082353c095c5ac219c541d71602005b1cf228a90986113d406ae29628090ad871b5c2001306),
(0x5c0187810183038339e07800e0e6183b80,0x422f734ac5a924198e20a001400028980e80a81ec1e01cb9001680900500300d011015021fc1801c01802273d481988b6a120214ca3c1842b2286ae0f02509010e6640ae68c417b97051a205a9e0188ae244231382b51de6881286c185344e0208237b8105c4ea011109),
(0x4c3187818003038339e07800e0e6183b80,0x18c1e006b9000e81681c80a80300500900d011015021801c01886e0a96679e205a9e01888e644252314943dcb6816a039851442f214806ad49621cf010ae7a9214316b029cf094646086203ce65c14e08c417b810544cb001109),
(0x8a718b0100761c1e02c001c0e70e073b80,0xca16100652d06b12720c009401802804805807810c00e00d0d38203485511016f610c1709253148962d4f8b80308a006b0f17a0855992062a2f7016c7b8a148886001006),
(0x980f8f0100761c1e03c00e0700e1c73b80,0x1900d8100296bc63872c01201601e00a00602602e0430038035240d71c5018504301c82b20b79c231022f52d2d61885040ef732283a00e6a490305483c1a62a809710e8838a650131218ae2317079e20315c402d0f81d895341040dc189c8e302085a585398a40410c3be2e00110c),
(0x9e0183c140358606183c3c1e01830319b0,0x6bc03903d02901971c72453880480cf8300600e01601e0260430038031056d482287a8e62b8103b1a38a0c5839a720071411801a545899cf3a20d714400c4c62ba0038da4621076c161344a0114ce040ec6906841db00142e12cc533a0c21e2800ce868205139613350782c258980200130c),
(0x960783c140358626003c3c1e01830319b0,0x9334f836bc02971c72453803161482c00e01600601e026043003803299c081c6d245062b8103b1a38a0a6740081b48c39d0d040a172e26031e920c2e115462c1cd4100389c415812a431b17a40f5306272c24299d0610f14006a4bc0322dc18b0ae300833a510614ce040ec6906800130c),
(0x98718f0100761c1e03c00e0700e1c73b80,0xd840201881081cb923da39641c00900b00f005003013017021801c0198ae2316879e205240d72030190ea481a20a20770d6c780a61b8312292d004675a202184408298d5c52743810519a58a52a68207138614355048c4801e21001309),
(0xa03187810077000c39e078030301c73b80,0x1ac8c1ee5a928398a4188200a10280c56e0095c812e00f40340b40d40540180280480680880a810fe0c00e00cac7014b33cf1218e06b0898a1c5291cc5a8ef3440031dc42a1496b0620216a6c12f08c4183d688a40a011306),
(0xa9954304f0478281a004cd00060cc61b0,0x20f183dcd62d493148310401430054cb5439e35629a014b0a01081881e998016b1c1922d041a24a1de00c81280e80880300700b021801c018064720e95356c381042ad8951865301e90a22c5880c3a544338a818820494ce8b5eb20c0c6b8f14254629de90a04c580a60058f5c047418a07ad2c120e13142083d68489862be0760a21020412b969835e60006472d2a0b0ed011b0d),
(0x1f813f017c040381c0380e00e0e1c73b80,0x460f7358b52507314831040144017c0816ac224801a812b5e41a00c80300500900b00f011015021801c0198856b9e88a4104a00d61cab3114d02124328eb79485035c64c1077a96c02503686274a1a75a8cc244074240b518256b1006a5472b0c4598a46a5103be20011209),
(0x23f13f017c040381c0380e00e0e1c73b80,0x16120f00e5ed1aa16d00b58712c00480580780880a802801810c00e00d4b60127134714250d01ccb2aa240b16080d0e3a84208e0063d71729283b58a32c91018850250f6ba273a5002998d5448110c0c53cee82c628056a781d162009391ac2ad4600130a),
(0x2f813f017c040381c0380e00e0e1c73b80,0x2117b9ac5a928398a4188200a2007e052400640956100b40c58e1af3e0d8720c00180280480580780880a810c00e00c61131ee5456080c220458f53a0b310a04a1ed744e9401ac39566228c42b4e07a62e4296c0212368a273a1205a8c12b589434e432a2b0152869d6a3309102009391ac2ad4601150a),
(0x89e1cc004f0478281a0c30c781830319b0,0x460f7358b52507314831040145048f0810a1200880c81881eb1c2da7c1a543c23c611e30e41800700300b00f021801c019143635c5898103158f41c8b1c40503cc36214b390c5780645a8f1620e058826895e9280cf5310359c841818d73e050a8224ac076be2e40449020ee7b62b400eb63d25104c041de95984c2858450cc583dd10010f3ac2c498a201160d),
(0x8661e0001330e1b061c330c1860c0c61b0,0x2307b9ac5a926290620a0e00a302218e0b1cc00460118d0085eb0095e708f1e300640f401803805807810c00e00c49004a6444ef608201b0ef82d286ad511b8d0280824b02531de8880c5780225b1514814b7b886415a341de01046c24520191ed5a0a77296053dc331cad201227b0c752025018af605425b52323a0a6a22702c083bd811888e4844863c102c4e901140e),
(0x89e1c80c4f0478281a0c700781830319b0,0x218246385b4f834bc50451432861c83000e00601601e0430038037360a488801c4241a9862c1ee88107584c54b04f00829041c752e2d315e060d6a41c8742c05305828bca6780645a8f16140661067721ea2980c5bd4820ce41b01073da68a8224820d5a8f172864041c60958d00120c),
(0x130fa060187703830198660c0c01c73b80,0x82c59c7b481000d7a003d63802d03161079862883c01201a00a00602202a0430038031040f1a1715312102dec11d2650d6053d81388ce195a4041c93a22610d8b4022f5242e3c0c522c0a8b4e6028ae7c16d2296f040e370a26001708),
(0x6007c00c30c606198330301801e3cf7800,0x1cd8c1ec5a928398a4188200a381801e0918f00440d40e40640840f40240a40c40380580180780980b810fe0c00e00c831440c53d215906f6243012d40014cf7212b534e30102a4b1ab788c50212f6c1ca3a920198a1811af011506),
(0x150fa060187703830198460c0c01c73b80,0x48400d41063803d7a0029434518f8361079882c82483c00a00601201a0430038033b8d169145582031058f5241142cad2020e49d113086a0a00b4c5ec291a081d0e4c4c94018f09464688617a5401322b4040c42c697904a001608),
(0x1c0fa060187703830198660c0c01c73b80,0x3d42cc3da39431c018fc181ebcc3083d041e00900d005003011015021801c018c2263c0a4c5681040f1a171531210218f1116548cce3820d511712840b7b047499435814f604e2338656c08e3a40889861131e04ae285012863c24195a2001509),
(0x8a61c00c3301e01e1ac30301860c0c61b0,0x7b001123c03513402579c5b882800902103d01900600e01601e0430038036b1711b8d028082081ca3960d4a0c502d496c5817a4025342829dc620dc089d8f5c109029e22a167098c5024415c5ed50c047b56829dcc41c0e50470224483b81110d248048372d076bd900106e82da78a00c20dcc41daf5c0083c1ca11003885070820e491421844a0410672627001410),
(0x8999c00ccc078001e0303319860c0319b0,0x69400911c43470c52c83001902901123803d6847a453c00e01600601e026043003803718a08b5444c068381af2062258c225022c71d305a0e0590628b1af20c0d5a0b133ce4181ee2a22b69841039893c1ab51d006b04488d615242083966608aa4b81011985885670212c2086f0a0eb1882f6918000170c),
(0x5616180e0c3060c01e050026064c361b0,0x18308f0075871e30ce10f00e40d40a40c40f404406405408401803810fe0c00e00c60219ea620eb4806a7988b4858820d2f3220a89c0419d88041514996a600a223c7108c8851c0f64526001606),
(0x61f80cc30c607998330301801e3cc6000,0x20f1e91ed20500c44e00a40e5810064450024c104b00380580780180980b810c00e00d49004a61c48d108230454b3308971c0831570605ae3a0102adac899a62820851d3171060131698a9e17140b69c301190c5bc10411c389c4102d49711851ad8073ce28046800170a)]

set_option maxRecDepth 9999 in
private def d17_19 : Ds := [
(0x66780cc30c607998330301801e3cc6000,0x108bd8e52441315ab20d07004b00b04f183dcd62d4941cc520c41005240b00f183dcd62d073154920c41005200904ef59068f38d78f4804206206a072052032e08270c0801225801c02c03c00c04c05c0860070060315c96890151d6c782081b891384440452c32c6a00c8162d4e4bc4e41c116b0cb81483031427c56908c807894b8b02962dc08204f0c4e2004662ad44724835bc2962a0202d83041e24048703190b),
(0x181f80cc30c607998330301801e3cc6000,0x8c1ee6b16a4a0e62906208029a0406783c7a403d13831c02142c01903103930400911400e01601e00602602e0430038031900f0ad514898533a2d38502040830052a6456f108202912e8986a720e083566644ae381062b20b0b441482252386a338a0320e18096d315ae486023a805341a7428098b94901483688cf098a0725a28054701160c),
(0x406780cc30c607998330301801e3cc6000,0x2307b9ac5a928398a4188200a7021866307b9ac5a928398a4188200a601601e307b9ac5a0e62a924188200a581209dcd8c1ec5a928398a4188200a501019c0460918100840d40e54f00a40644b00c40240180380580780980b810c00e00c07705a65a588294c07244d89d41088808a58658d43201e252e2c0a549034832c0c178c800b1698a9e2100233156a239241bd890c04b500835a441829ec02d83041e24048704150a),
(0x4a078c0c0cc6079e02c00301860c0f7800,0x2307b9ac5a928398a4188200a881601e307b9ac5a928398a4188200a801501d498c1ee6b168398a4188200a781281e117b9ac5a928398a4188200a581181ded00a5af0cb18e10f1e700440860c18500c40e52700654118104a04c00940b402401803805807810c00e00c833bc2b43202008205a9238b0ee3a091005e980c441804c5a2277844008d4959d8e429207202d894e2700ab524c263428381441b44978422021844c4eb19d00690698284f041d0a),
(0x580780cc30c607998330301801e3cc6000,0x39b183d8b5250731483104015202c03c22f7358b41cc552483104015102413c22f7358b5250731483104014c02033bda00881a81081481cc0618201e80c88a01880480300700b00f013017021801c0198a06892e8a02a299d169c30101020a411291c3518830098b5452f08c807894b8b0293140943450538ea481a419a050bd4901483688cf090697856a64040031609),
(0x861980cc30c607998330301801e3cc6000,0x422f7358b5250731483104014e02033808b0201081c81481888a09600cc0200480300700b00f013017021801c01a0f0734cc02e251900162d3153c411014628e247246403c4a5c5814b4c50410a3a62e2980e505b142442004662ad44724e8838a660171698a071da280528011409),
(0xa981803ccc058181e03c3319860c031800,0xcf00e40f60c1ae14104e00840444304900a402401803805807809810c00e00c417012a230705a0e06b16488c2f0058241d434ac883804322e2c684e0404645b98d11060098a881dae31409239f0534695301013dcb885c62c1a3545202082e0414460e2900150a),
(0x12b0bc09b03d830604300c860430c41a0,0x2307b9ac5a928398a4188200a98021948820920a14e12f0a206d1c70cb1ec00450400640942e0ab02f00a42600740c40b40e40f405403401408410fe0c00e00dee690438ae0100402614ef435c61ac89029e58b900495035b0867a8e110185721b1318a83818a145213150a09d225b008014cb484871a827100c5721b16044c3bda571a2052005224d13ac6b229c91c5f04008b4bd408ba081a54b30c102c48801200e),
(0x138f67009c730381c1f87e000000073b80,0x2501903df8363478479033c01201601e02202a00a00604300380308c025a9313b1e5311af7222704003131e142927598a4725103bda04a00710db13302941c262b082681a62912881dd100462030eb43d49001208),
(0x6390b3098c3c6301870080c0600c319b0,0x103005a01207207a269058e58a71040579039060770c78b1802245805204a02a00c01c08600700641a58a020f15948341d205162b6140c79cc37248d7b9a0808ab34420194e92190e628833a9802a6264082b801e86c52e20ca9381888994321d050313132860524e45b028290695300b3c505001a0b),
(0x82b0bc09b03d830604200c860630c41a0,0x8c1ee6b16a4a0e6290620802a8021193083a05a082072c51c7ac4b08186201b40110197a47285b85bc1a002502909802101d03903103d00d01500502d043f83003803080ec734af30c41030ef695c618987308a08362808d64045ea0a12e089877b4ae344054194049c7162c645b920536287bdcd204105c443520a01a4e4345600b9e712d83334223b1cd2bcd1014065250219d8b52c602a5c624508328e92c590581064b14589e0b0250a30d702c480012210),
(0x8390b3098c3c63018600c0e0600c319b0,0x8c1cf69d6952186288241802ae031038c1ee6b16a4a0e6288241802ae021838c1ee6b16a4a0e6290620802ac021078c1ee6b16a4a0e6288241802aa01183845ee6b16a4a0e1118a41802a60014b68430c7187988183a05a01342186200215b851c8203b863c7a472803502902503100903903d01502d01100600e043f83003803018a77b461231c30254c204eb320604298459829380cc3bda871025735e089827140a30110662da929c205a5c24346a7906c418f1524a0315877b48e1c40850124186223ac83424ec599510082a725707b50020cec520c92c409428435c430200415392b83e28004497a97074500052210),
(0x8670bc09b03d830604000c860630c61b0,0x3101dc31e2c6010c18014b9401cbd2008adc012c0e2de01ead000c80481680300700b021801c0198a0608298a167298ec52029144053018a40a213a4012b9825b5e63906a725707b5003140b4283111d220b0ef699c5880413b1cd33cb1014c0120eb8854c1914e4ae0f8a003225ea041d142c2012dae30ca7794063844a6a16c001a0d),
(0x9290b0c9833c1b180480309810c0f5800,0x81871c8041bc7a401d0111b803d03118458402d00902100600d043f830038037b9b10160b21860191870bd0d709650390a7c4693082750d105c58061c8200e088b421120603ac91530414b16080e2a41c22220101c54c001508),
(0x9390b3098c3c63018600c0e0400c319b0,0x8c1ee6b16a4a0e6288241802b2021238c1ee6b16a4a0e6288241802b0011837a46208307b013430c2180290254b03a082812051c8242b82bc01140402d02101500600e04300380373da22820b89820190c82a58a59d61121cd4954f03008390613352540c0552d913a48b020aa111c348405331cd2046779ca60106e4362c40c8c524a13ac020b94f045306ac084b1630944a20d042a5670b1401a0040a98929d6c2980723d0d88ca03b1cd43c813140638d8e435e41052b6bd4e44005618041bd0d89c6441d8051a292844f4b810545ab021b14),
(0xa390b3098c3c63018600c0c0600c319b0,0x7a402171c8304bc7ac01d8283a87b082003d2b803902d01102501500600e043003803018ab38dea7308419ca804526531ee6822132cb010c892a00b3c54c1054e4ae0f6a0041a18b49cb1500a060da64b88f3906862d272994020d0b6014589d241b0a8019713a4225392083e2858c095308b384a800170c),
(0x2b91c308cc1e61818c30c0406080319b0,0x8c1ee6b16a4a0e6290620802b4005598305a43bc43072861c7a082082c82802d0312b82bc03903d01102501d01500600e04300380300d263916c2a901101e93ba2d521ed8b986100302882071d2f8b50a1918b38229320ae6be053056204460224cb4394c2844e53e00425b100d87595e9418832256702991414833a4c542d4c00c045958a6a4e6190e55018b8a1232156701951624643a8a042e2c48c093ac8860545011910),
(0x11a10b3098c3c631004300c860680f7800,0x8c1cf69d6952186290620802b80880b8c1ee6b16a4a0e6290620802b80480b316307b9ac5a928390620802b6011a1845ee6b16a4a0e4188262802aa0081b8c14b63ca7321c9688241802500014778480c72c3344bc01980482883453863c00922c58c02503502901102d03903d02103101d01500600e043f83003803019cf5142969d6f7360034562284c07b9256a82c5844d3bdd11b2005a9061a410292220b0ef691c38800a425c5218675810c49c6f51424104ec7348f1c4041a54c440eb88169018832c1e851069530103ac28051f0c),
(0x22991cc08f01581860cc00c06060cc61b0,0x3923581d82da3ce41c3d025641e1ca24a00c80e81281a80300700b021801c01a927044c458d0531408131303ac2d03dcc0916338860229ae3ad0f4ac228018e2c5a6614c082ce144449028a41ad0671c833bd2043a2a69965040490aa2c001509),
(0x22a11f00b3015006603c03018060c319b0,0x16808d2030aa10e1851ac00a40e5260025a312800f40440b40c40540180740940380d410fe0c00e00c642bce033a286b80d59062405e74ad40130ed444290296c09da830981129a082e2f49068714f06c4c0001b06),
(0x21290b0c983381b1804c0309810c0f5800,0x20600940d40a50b00740c4611e91ca10710c00b402403401808410fe0c00e00c03230e17a1ae12cca724117c1051054821d634c00c38888041b108c223a9808262440829629103c560001506),
(0x21190bc09b039830604300c860630c61b0,0x2117b9ac5a92839062098a00ab00218e117b9ac5a928398a4188200aa0020ac4500450720b00d58900950c0ea00740c40240b406408401803805810fe0c00e00d2a59888800b11ad2a880857c1033152c522070ac0729810121ca60585018224c10f398aa404eb626004ad461a2258100160810334ef894cc2c00748628114ca3a5106456002160a)]

set_option maxRecDepth 9999 in
private def d17_20 : Ds := [
(0x21a10b3098c38631804300c860680f7800,0x2307b9ac5a928398a4188200ae80c506117b9ac5a92839062098a00ab80206c0660e14708b1ca00250c00a40d40540940c40f40440b407408401803810fe0c00e00cc55b920536287814b291063b9235a9258450e010c209e2c1ba0d0104160da08388f39067629024862052c06224b072062081e463a0d38c834b14881c2b01069629103c56002170a),
(0x23190bc09b031830604300c860630c61b0,0xe38e50d70d3905905075083896006264803292804204a06a00c01c02c086007006533028009703a40323d095b1ca6a50a044c460d6520d2b6bd4e4440160a003bcb1699853020243d27098aa404eb6260020d6e4814d8a1e30112b53cad720a73400c50a28098ac040493a22100160b),
(0x26190bc09b025830604300c860630c61b0,0x3d8010b8e31a41e24a3962ca41c25828a00c81281481a80300700b021801c0181af72461509841900b6bd11525c111e00638d1694a60204c5c141398a8030eb1260131510031618a4e01ad2e215a853c645b92053628798ac040493a221001509),
(0x31a10b3098c38631004300c860680f7800,0x62c60f7358b5250720c410058006343183dcd62d4941cc520c410057c042c3183dcd62d4941cc5104830057801036858e58b70b78668032b18f60f48f58c48a3845804a02207ac7806a03a06204202a00c01c0860070068028e919586590830b169120f00012862cc478d454012c510a76ac680258628da45bc41031cd244677acca045c97a20540147491cc2ac68028e92158d58c413b1cd1bc910010562c67235494ad4088cc42c1020b0ef691c3881803b46243ca409c081b58a110a120d493a20c5c40b480c41960f428e0620246a8a2180ec68c4871481031b13),
(0x48290bc09a03d830184803098180c319b0,0x845ee6b16a4a0e4188262802b8011838105384bc01171c7b00190353a83a02a45985bc02902100901d02503d03100d02d039015006043f8300380342805124f13056629d036456a200e6620808aa032806461cad43dc620cec700cf895a41b0ad045c679c643b9802be2669c8c69410744c3010ec70ccf415aa400c249607584224bd4b83a28020ca3a4b164160011d0c),
(0x140718f18cc0998981c37001860c0001b0,0x1183dcd62d4941cc520c410058800553183dcd62d4941cc520c410058400156b6004ad50608808818a68c5842843802203204206205201200c01c02c03c087f0600700662a9c458a01045076002f225b110449038c851e25714c9502028ac2532d4971023800e80312f1848d1082901d0561a2f021807),
(0x15811e31e3002780784300ce66600c6000,0x8c1ee6b16a4a0e6290620802c60082b02503582432c83400922802d32850c51402103101101902900600e01601d043f8300380352d3103066221aa401241b22d3ac2273c6781624018ad7a9903c56020d2e522078ac03201220a20a3b8223c5c4340a0194cd7a8103856c011808),
(0x26610cf0cf006618630c30180060c319b0,0x8c1ee6b16a4a0e6290620802ca03861736307b16a4a0e6290620802c80266103d03960400902161480c32c02903101903500600e01601e02602e043003803190d10290e3952902862715e4684c53c404629681ad80798ed884a803569788ce2b02c5bda8388a18016c01c412c0cd7ac0c798a1389a862df068911380202986c5a90469d490348574443314c04a0ed1a98402150c),
(0x6670cf0cf007e18630c30180060c001b0,0x8c1ee6b16a4a0e6290620802ce01867736307b16a4a0e6290620802cc0066783803501102902103161432c01900900600e01601e02602e0430038037b1608b5023c02419a2051dc82a4a6182284ad44384406a54b8bcae105ab525e56380b030cd11c287956c01841444ef2b16779428140c03156041c440b060089ea4b1ab339490b8a3111a602d80435e68142702130c),
(0x7f071c1c70e381f83f0fc7070e000000,0x2304a0ec5a9ee68c41314800b403f006307b9ac5a928398a4188200b4007e040660700940f40180280480580780880a80b80d80e810c00e00d8a02dcd3c1047ad4c0250e0b60749d008306a0c56f73410619458ad6c5020d4bd07731705212f03627021106),
(0xc00f1f018383e03e00380e00e0e1c73b80,0x35007b05006a07204b06003200c01402402c03c04405406408600700674a2002a8cb710c5240076a58f418a483d878a40d214c06b1014c1e6290103bd2d621274020671171294d02250d03227001307),
(0x8c0f87018383e03e00380e00e0e1c73b80,0x940360e00b5e400f40480580780880280180a80c810c00e00ca6240e9645a0424e822810315cb188015a9916bdc6292003b52c7a1283820671151294c483d878a00d214c0634e14c1e3105ee5b54c88086282076a1ec494d02250d0322700110a),
(0x3c0f9f018380e00e00380e00e0e1c73b80,0x107107801a05ad2006ab3895066003c04402c02405406401400c086007006941c11338aa810625818d73d510882302d4c3bdae3a1208b8cb2c14c6bc02199448858d03d63208ca0ac0a7346712581001407),
(0xc1814c00c0761c1e03c001c0e70e073b80,0x20920100c60d1e400340640e40840480580280180780b80980f410fe0c00e00c43780e863571098a48394c8ac091882d7a2075c402185af044f0620c5241ec54520598805a8af831c9001506),
(0x8781c000c0761c1e03c001c0e70e073b80,0x378678062f0801af2005200c01404202402c03c04c05c07a08600700603a1ee484a36a8c42b9e08262c5292e018ad7a2240804f6a16960ce1189af040f1620c52258b70150798a07316a825e4001307),
(0xf00101e00673c03038781e0cece0003b80,0xd6460f72d4941cc520c41005a81e00318358f718a41a9283882b005a41c007183dcd62928398a41882b005a41600702104001a07206207a02403401400c06a044054087f060070067311a20946c8004100d0a6c0cf58c416ad4779a001882f3996d540031060f59a27028620c1a75456030c4051ccf82da1031107),
(0xc181401d0387800638c73e1f0000073b80,0x53c7a401963800d72c03d00600a03901201601e02102602e043f830038035b1f121950700a2185cd3aa2902085018e85c58d78c400a927821cd214cd79e008ad0953a211be0c00823135c08a20a39d0d018a378a24001408),
(0x15811e319b03062060300c08606f0319b0,0x23073d6a6b12839066288200b70202a63073d6a6b12839066288200b68200ae307b9ac5a928398a4188200b70102a6307b9ac5a928398a4188200b68100ae307b9ac5a92839062098a00b600a80e307b9ac5a92839062098a00b580580e117b8c520d4b0b589408e00b18008ae117b907314830b58b524400b08002ae117b907314834b58b508200b10000bd611a120112b1ee00252d16800b56900e5a800f5a900d50b10d00440640740840a40c401803805810fe0c00e00dac03d060c4e928c88881457192b424cc1822a690a9411451c58b30027029ac7456f10d2832c8081551494c820dab640034900532daa8204173d478322b01528690c083071091e0a),
(0xf80100cc00f1860783c00cc661e3cc6000,0x62e307b9aa4a0e6290620802e00f80101902902100901103103503903d02d00600e01601e0260430038036006b5242e111ef0298870da449d83011ab5092f0b8e8881e5519a908162734851b0cc20e20789415a5807ac83709a9099a5881c2385680ac51034851b0c1145641980583160130c5238616bd20535c438d880316473c490b46d280cf704e25a00d2ad0e13c263ac0d6144e1bcc1031eb491c16a86f031c352ced225a05b82561de23380f6a4ec2ad48011214),
(0x560118f10cc0998199c330c1860c0001b0,0x1498c1ee6b168398a4188200b7815806117b8c520ced62d49408200b7000aa6117b8c520c2d62d49408e00b68002ae0500b4c920b0024c312708700e48500440640840a40940c401803805807810fe0c00e00d070304f1c5a14a420799c78a0a259151199b0600a743da904470131ac01d437c50b22960218ac8b5c3181446b0c82ace77a04c040316a4224c5e7340a041d0d605e448e0003180a),
(0x2867f00000f1860783c00cc661e3cc6000,0x2d72c03163403513c03900901979433c00e01600601e0260430038035260f60d003b8883b8104b5e58a8646020913d71504407b4c3891653a00f724b033545301a20a22e7ad2a03dc71c08c429307b08801e23014cf720490b4e743c10519c58a52a01c837410c784027b0864956300130c),
(0xd40111e119803383398761cc0c00003b80,0xb5460f7358941cc520c41005c41a80302106853054001a03a04a07207a02a05206201400c024034044087f06007006522e0a3222d01ca46822b41d905212d83c241940263404425515bca31010733e09704620c1e93c4c040c41838e98a006011507),
(0xd60110f10cc0998199c330c1860c0001b0,0x23073d6a6b1262a0e4188200ba03d006307b9ac5a928398a4188200ba037005498c1ee6b168398a4188200b9835806307b9ac5a92629068388200b9005825ed1cb1af00d40b4870c90045090c310300e40f52512700640840940a40c401803805807810c00e00d404b86562de4320f1791a100a0c08a293a0c02c1e20c52531c08838c5005644c04a1a80b618ad48c8e3163052c23138845aa233320d014e803c8d0c443630075348f5a503191a08a1675418f031283a84e685e04b027735424240f71c4c2a901041b0e)]

set_option maxRecDepth 9999 in
private def d17_21 : Ds := [
(0xd03107816600c38c399866000001c73b80,0x6b2307b96a4a0e6290620802ea0d031845ee6b107314835a8414802e80d0131bc00d0318340395980253a001d3a802d03d01500600a01201a02202a04300380331e255b5004c1873362022d2a6152801862240ae0a96068c2c819e23358752cb0202231014943e0b704620c1ea4c50058c418390b8a809021608),
(0xc331198186030c30c1806000e0e1c73b80,0x3dd18358b5250731483104017806198c60f720e62b5841ad420a4017706089ac20dc35e342012bc201e9d401680e81cacc00a9d800900d011005003015019021801c0198e58810a6ac892910e3292b79c05200ef4ae267200e23d6228d2a094803a9688a5c6188307b171501a21860e5322d02c084bccc205c768c4062d4f835c1021809),
(0x2e16300fc038000982c04c065830361b0,0x1183dcd62d4941cc520c41005d800a16668042052578d1897875005a06206a07a03a03202a04a00c01c087f060070067021222b16a684c303d84728ad494225b40f445c72840d589c833ce061d261a08b6a96802445545813882b400b06c5e730c8c781a98b9483ac05129a98852a010ec7c46b30c8f500d0645c901150b),
(0x7801f00000f1860783c00cc661e3cc6000,0x317183dcd5250731483104017903c0089e19e01681a80881081e81481881c80480c80700300b00f013021fc1801c0188202906d8196f315e23820d8a0262b50b045ee11ce87a4a083946698a07ac2889da20880f6947122cc5019ee4052269c2013d832a4cb225401a0ec811cf011509),
(0x8067f00000f1860783c00cc661e3cc6000,0xc5c60f7354941cc520c41005f0100cf183dcd62d4941cc520c41005ec0f002868b1804306806a05202207b05805ab70062012033f0600c01c02c03c04c086007006a4c5ee4100381c20589cd2146c304402356f88ccc5804c3148e185a41b0114ade1828ee4022d49550304402b16f8988d3a00f695514b8c20aca41b5e660149038833c10f604027b4a339166018ab41c2e13da7401aa49a057b92a031072406f714067b901489a702170f),
(0xa677c0053301980780c3c1801e3cc6000,0x1183dcd62d4941cc520c41005f407c02a4c60f7358b41cc520c41005e8014cef38f71078012032042968c4804aa60b5006205206ad58b6805a01c00c02c03c0860070065301ec386225a1aa8a5c460170194c07a4478a1615b00d29d31519090284c590a368520128cb1b0812a4220456430d451040f50cd12a48100923215a67a8020ac83328af4a0ec7180d7c1651040f598911a4a3229c2035f0484c559c4163d09008292906b7994002180f),
(0xff01fc07f1f81f83f003c1e1e0000000,0x460f7358b5250731483104017f01c0fc60f7358b5250731483104017e0007f81a80891600e80b00d01101301701901d007005003021801c0180a63844a1a50410c246acf12818110c0c595c7234a73008350911090620940d3b166021105),
(0x381f01fc07f1f81f83f003c1e1e0000000,0x2117b9ac5a928398a4188200bf8003fdae00460e08500740580680880980b80c80e803802801810c00e00d0a48207795d1300a63844a1a5041102339571600cd62c041bc4e884a73020a22451410221ac07618ad011206),
(0x3e017c0053301980780c3c1801e3cc6000,0x1183dcd62d4941cc520c4100604100cea4c60f7358b41cc520c410060007c02a7004202205206264892806a012032b0825804a05bf0600c01c02c03c08600700662c56f11c088044178224328b01a92058c4d8b0814814262c851b4283818533a2d7aca67822713030424025196361025315e0889093c020298e95bda80b0c5025071302f5acc07b0a2385283140b088f163d220952f1988b800c5005074c04c798af020e158a0c02160f),
(0x80677c0053301980780c3c1801e3cc6000,0x422f7358b5250731483104018101f0081080480c992314258014818c1224a2da01aac2012c16016fc180300700b00f021801c01a40251963610254816d104a461942081eb312234940b33049428e5090698a9a2704101040f50cd12a4883b16e69a25040c50250712c2f608203292f8946b2980f61c3112d05301e911e2858441494835bcca018ab3882c7a12001180d),
(0x807ff0000c719c01f83f31d8e70e000000,0xe6c60f62d4941cc520c4100608100fe07a36805203201a042f38f48d71f06a7803c02c02404c05c01400c086007006953805231eb898e86802263d7118c227b406410a70804f6a08b30ce6214021b82a8bca603dca14424494c07b8834882a18440315046c5e501889505627b862005e4415a730022798a74a06401150b),
(0x807fb30100719c01f83f31d8e70e000000,0x339068a59f06072d78e38e2067003c02c02404c05c01400c0860070066281e4486227288033dc91302551d0d0418370a2b314045247113dc20048d194e67a061100c53bdb123ca430c4a8a4015b20e6a1404c4e62bc8a48dc1880a0311490ac6f7008533c2a1392300130b),
(0x8671b30100719c01f83f31d8e70e000000,0x1481880cb8838e3da01cc1c00680900b00f005003013017021801c019d106882c02e233148008dcf5444b63810429a989d49700c563d71200a67b88248c2a08c40835e82c4e0214cf0a84e48d076820b1386160c22041066be27001309),
(0x66750cc30f1861f83c0000001e3cc6000,0x2307b9ac5a928398a4188200c200a19d8b8c1ee6a928398a4188200c180199c0c40e40a40b5650cb00d5a104d002406403805801807809810c00e00c050998d4b94258022598a470d2d088046ad51199853010b6a6270b8220158b4c4c469d003292e8b5e50880a190b132d220a56419985500c06a5c511c2b418092a0e16894e3140a089113b52629da90a04e500410314969165188255a4662354002130e),
(0x2f070c7031a7a5984c2c06018c0c4000,0x1183dcd62d4941cc520c4100614000ae848c68b78022b4804a408e38b5037037823022003a05205a06207207a01a01200c087f0600700641a8020bcec8a4414822b1948a410ea488301b2200890b3a4aa344062ad0f689c18806703049245c1524220106b3a22a610ee50e0f8a403390020b92c8a88c53ce383a2901d4920c1014581011a0b),
(0x286750cc30f1861f83c0000001e3cc6000,0xc5c60f7354941cc520c4100618050cf08bdcd62d4941cc520c410061000ccf06107026006a02205a458e78248012052a08a2803264801c02c00c03c04c08600700653010b6a6270b822502232b0c9208255a466235401052b20ccc2a8020816321a255312a7822721870418a76a42813940301a9714470ad06280484b6213a805499e70b84a429201a0e1810cf02170b),
(0x22f070c7031a7a5984c2c04018c0c4000,0x460f7358b5250731483104018800914c60f7358b525073148310401870002bbc841040800ec0e31a35831238838e4162122d21d001290229641415c15e18208808c00a806804803021801c0194065882f4b4681918a01de18b92901468134ec584c5021ed0c44b708203a92819964105053a4c35c404530e01c4507a4400a92731168180690b082794ea00d2161c4e2a88b2980113d2d8a0871804172591504495a00a344e5021e0d),
(0x5a722508704e03000d34b0265030341b0,0x460f7358b52507314831040189070099de0dc29a01681abcc01c81ea5e25034234625c38234a24e3087c18d02963c209c09a09e302418003021801c01a4861bc0c740eb6ade6702238288d23c1058462719ed038cb0c04a20440530ae8bd07701af1ac490a8820a9e53b98d4016d03c66541c52082a7150f634e08106672d8f8a5ae5bd2d0447051022514e06b22f42c834b4107c5c6011e0d),
(0x242722508704e03000d34b0265030341b0,0xa58c08778f08d2027001a05a370e08678022d18e40b5103806a04af4826007307807bf0600c08600700620a9e53b98d400c9831643822f19130339ec00e2b08947015ec8b50073da92086a0ac0f7352b0984a2044a29c0d645e822c667020f8a5a34c1c62201162e0933c643ba2c5916f4b4101c4ce001c0b),
(0x49f615188c081b0004f6c0988680f5800,0x1a0035834624f8328c71441023c29c7a04843b861803152c124604830006043003803011430890c6bce82b410331238ac2202867745ec20ce06044d89544600874344508cc01b1a22214509d264400b63a257882a3808e645e3498ae4020f8b166480af732080ac22510e07b22e199704392d044af00170c),
(0x109f615188c081b0004f6c0988680f5800,0xd001ac1a3563121467c1a0838a11e14e3d01dc30c296092242414003021801c01844050cee8bd8400c874342512983030870b5482898021d0d1142330cec0b411508a431510025ae8b1601b1a22214509c4151c047322f1a0c9800b16bd8b598ae4020f8b5211288703d9170cc9039050c1ec599704392d044af00160d),
(0x1207615188c081b0004f6c0988680f5800,0xe52071e816a1860035e41c714b1c50cc08f00b40a40740e40440f40540840d40240c401810fe0c00e00d053316d88d3000cec0104553621415ab61a091c4043a9a10459010c83609a08a82839c6c13411504a42996d4820c8b9065a1e5041d16a5056ad808262331c6453010145a1001c0a),
(0x2499615188c081b0004f6c0988680f5800,0x9235800cbd02062961dc30238a14e012a0830c11e00ab12010818c184027c1803021801c018c876840a4444c681cc5bce82a8c932e0043991795062c00b63e2d49c6c0104553621600874344508cc019c8568901530c55c0088b1cd4844a21c0f645c34980e414307b16b322002c5cf6a44151c047322f199258016c7c50e00190d)]

set_option maxRecDepth 9999 in
private def d17_22 : Ds := [
(0x2c09615188c081b0004b6c0988680f5800,0x10c81c12413003d03579019418401d29c2b802503902901500d009031006043f83003803414cc5b6034c403031a239548091064b1608362f2810d62cc448de518187090aa6a04113c8e040f14a88713143836210082e3bc102452a001808),
(0xe01322508704e03000d34b026503034130,0x1820074cf06e0054084a612e20212820b20a02c0025c21e20ef0ad0651a212704e00a40456a1c81a31e904c00d40e40140f410c00e00ded70564119510100978cc16b98b1054d395cc7a0083b2012a551009af010415c4ca7082a7150f634e0681415b8a410de20a9e53b98d4000b68dee2a4ca21cac805065440273c0b12891485a82b20138d5100847520018b20f288a15310d8440700240e),
(0xe40722508704e03000d34b0265030341b0,0x1b403903582c03d4b828c4bc334694f834241a043879879c3bc6105a860413000604300380303dcd4ac26128805b5e33292e290e56202082a261322838e01308a9201a37b8a930564039a9184cf42d6073523519e8211261bd6c74220005af28887731407b5c658522511cf02c4a245216882a7150f634e0415910886a800e0735e358921510041b8c90bdac591636a4d17ba00581ed4994371c880818a10ca971c4153ca7731a80100e6a562305e35912e30e2d7c001128e02bd916a080499cb3b58f191661bc107452d001918),
(0xec0122508704e03000d34b0265030341b0,0xe610310900a5c408c00d4cd1a11c106e0cf12f00740f5e702c1a51c81e104e00244f04d2042013e0c01810c00e00dc06bc641254c594220410d3aa2c8c18839522198240346f715260ac80499cb3b58f198834b5707b220581ed4994371c84039a9588c178c480aa07045cc290091bd686b1c620d2672e0d644071041063d0a8950208205731513844a3a00f645c5001f0e),
(0x3099615188c081b0004f6c0988680f5800,0x481a81295c11e30c296018b123022060109dc21e41041440a4027c1803021801c01812f721622848600ce42b1481342361c8568502045c97b166114300082a041c349e2f7b920808ca5c4232304d0454141c4151c047322f1acc8800b173da94980f2a0307316e4c1e5308018accb2a1d06bc114844a21c0f645c300170d),
(0x5a72114870489b000d34b1805820361a0,0x1c81250c71881e20c502e1c91e81840095a80ed12212e0610e31e51e61e912f00e54b00f60c010c00e00c8048deb63426714415301179d282880a605f1424eb23cce6a46580040438ac525e7090706a4d10398b288014293163ce07b9a9228c812dc07a88b10d09690666a4107458b40945081ec8b8ed5b9e3828c08916e7c00d88d2a20c904b56c044ce001c0e),
(0x9261191087048e30009848d80460cc19b0,0x920550f20470e40d38c08260e18d4034902004a360f6895807a86100807200c086007006113dc60257163441335208b9ec5a90780091734a3105cb782068b521139a9040d15bc207b52242dcc3208a38070645c5104c96818e8bd600996f11dcd624834298581dd10082b6a4107c5c600180b),
(0x5a72214870489b000d34b1805030361a0,0x10d1c200d5a70095251e21a812e1220291ee12f1841c11e50611030c50e61e71c800e54b00f60c010c00e00d804984519c81780891bdcc6984b21a096bd801c56b780ce69609510834b8c08362c590c978c106c58b20c06735904a16f01944595c74b480335233b9ec588202a1498b1c72197000dec8b52400d2d585ec719ab73c7051811210d01bd6c0452d001d0e),
(0x25812114870489b000d34b1805820361a0,0x40a29621841e3ca3d241c2d409c30801680a80280881880680c81a81c81281e821fc1801c01816e4b5e130d44289813a20a4c4020b0a83c149882097448b1182f1b96f6a4911aa001912e3020d8b170499e3215d162c895c0067322f1ac83338107c52d001909),
(0x10e12214870489b000d34b1805030361a0,0x79c4347a423002152c00902d02901100501900d03503902503d043f8300380320d2672e2d640011214c3ba300142812985746003b5d07a1640446a591cd48de6540080894c3b810895ee825ab8804a22ded800914a8ce741a37ad098a88b73d2d04071511cb835245022f191691bc106c5c600150c),
(0x31812114870089b000d34b1805820361a0,0x30409c25e00280aa5c29625830835400880680c81c81881a81281e821fc1801c01a56078dc581824128af0822e81d0a105c5445f0380891820e63cd15bd6e8008a345a92844a602078a50921a001c5cf62d644b8c08362f1ac83338107c52d001609),
(0x42072114870489b000d34b1805820361a0,0x30840a3d025e014ad42962183cc09e01680a81880c80e81a81c81281e821fc1801c019003339677b1a9201ae30d097b16403da93206e62c861c00b63e296b56f8008a1c5c6010c96ad8e28de073d44588684b448504a07322f3ac83339307b6202186d4820f8b16b6bcce04071511482bc2283a27011661bc10745a900170d),
(0x45072114870489b000d34b1805820361a0,0x3d40dc016a183503102963883d041e40e1da3ca1c614c24a3923cc25e01c81281e821801c018cd062c87045a96ade0819437448f035c62212a62c8683523881ec580866a46873d8b29d91120ca8002458e006a5f17192603c642c04c5890a0940e645e703dca22c46425a61c1a921c1162d2683c642822c5988b8006f645a900190d),
(0x11a72214870489b000d34b1805030361a0,0xed1c21cf1e50035e21ee0065c11a70095220a91a812e12f1840611030c50e61e71c800e54b00f60a010c00e00c41031484c4ae3804a094e9639e882dc37b6264a88c024c228ce40bc45031474c42f41060339ac8250b190c96c18e0456b6bc1021c6a3380448dee634c2588204158e8a927591c3782068a5ab03da93286e29124340038b9ec5c16f7188a1c5a9001e0e),
(0x120b2214870489b000d34b1805030361a0,0x103005ac20b50460a5801273003a032e4005206a07204a07a087f06007006b03cce694695116430ded8b9300008978cc26b98b591ae30e097c40b03da921c6a338041b8c943dac5adee800913292d7b60672ce08a8845bcce040716a4a2520078322f0916e6a410345e300140b),
(0x12272214870489b000d34b1805030361a0,0x5c15e0c218a00cad439e3dc3c43820463ca11830825c0d040e00e81089c2961da01489e3903ce01281c81e821801c01bc065116571d2d5b40f19950730845bcce040716a44102985745093a0ea888ad640017b40a22cf0299c1122206292e394410150a4c58e3b9a0511688086f0106e3250f6b1606b86f584c851041020ac74549390664b571732005bdd001226525ae6c06f5a011511ed819cb3822a2116d1bc104c5c6002011),
(0x25812214870489b000d34b1805030361a0,0x5a870473c01101503103500d00501903902503d043f83003803224037b990309651302744149880698398488166091268016c7446f72de0825a35448b20dc6801ed62469831640822e3082c2a0f05262022dcf182068a5a430e005c5ec6a60933c642ba2c591691bc106c5c600110c),
(0x30c12214870089b000d34b1805030361a0,0x1020c10c20118d5004201205202a01a03200a06206a07204a07a087f0600700641ad2d3418e881cb03c69541a12100d1bd6c4a0ce0a0a0828ee644425160043dd13856470de081a296ac0f6a4ca1b8a422460838cf6456b73d2d04071510a2520078322f091691bc106c5c600150b),
(0x31812214870089b000d34b1805030361a0,0xaf04f14b18400140540b60a00440340640c40d40e40940f410fe0c00e00c45544277b2004082a894ee6400820ccd4ae2e64004019a919dcf62c8068deb62506724868007173d8b7add0011468b52448c10731e68ad644bc608362e32c83338107c52d00140a),
(0x410b2214870489b000d34b1805030361a0,0x82483402d52c01d23001501102903103501900d03902503d043f83003803289913852a801005b8886bcc950ce550901831f1010066a46773d8b591a670e097c4005b92d784c3510041b8c943dac5ac8f6a4ca1ba003113002d8d88deb6bcce04071511647a5a080e267116d338104c5e300140c),
(0x42072214870489b000d34b1805030361a0,0x49439879479c72029801152c23001502d02102903101d01903500d03902503d043f830038032b0f10060932041122206292e39560725af0986a214ea40050645e1591ae33c698c00020dc64a1ed62c80335233b9ec5ac8d7186f4aa002187002d8f8a5ab23dc66c4698016d799c080e2a22c866a410745e300190c),
(0x45072214870489b000d34b1805030361a0,0x7887984b86a048423079c7a45a803543461048881418440c00d69c52c4bc73c03129812449402503903d043003803288274810f8b1445bd2d0407133841031484c4ae39440628e9885e82240f1985073162080a85262c71d2603c642c04c590d01bd6c0452d200cd48cee7b1641a6005c5ac7184102985745093b56f718911aa00581ed499437148079944595c74b4d04bc642b62c5ac866a410745e3001f10)]

set_option maxRecDepth 9999 in
private def d17_23 : Ds := [
(0xc2052114870489b000d34b1805820361a0,0x79882048462081002d4944306105a801100501501d00d03101903503902503d043f83003803581ee32543694885081179da12b88073523419e159422628e984408201e96b8a332166201ac1be0b49d6468de082626711666a4107446f2844c51d30045012b1001455049c861b52083e2c59163338107c5a900190c),
(0xc5052114870489b000d34b1805820361a0,0xc20c40461068d40a59008768908718170928638978b50e4886006af28f3007204a07a086007006a0382f42ca36880f7288b1190968d804b4c1838e4191700352c8b8c53b2211195002027644a81aa001008d339ec48d0b7b80b42931209a400da9321ee62c8033523439ec5ac8d1bc104c4ce590cd4820e88de5100285262c79d606b8c3525e72116978cd16ba0020c09399d05b583341a921c1162ca161c0282a2941163338107c5a9001a13),
(0xe5012114870489b000d34b1805820361a0,0x9205c34e24a1c60c2006a4238425c3c425e2d441639221801abca3cc01c81281e821801c01ac83719317b600604f0016291a044599e34c5cd80004325ab638a37816e6a46a33c2403dcd491464096b035c61a92f391644b8c38b5f0024803046b83dcc20c09399d05b5850898a3c1098804161ca082a2942c83338107c52d00190d),
(0x49f255098c4a630004f6c0068680f5800,0x4a920e28818b48568770868042f40518538570478d28d08c30a58268c0906000c086007006c00ce8484c22144151c807322f1a12c040c458e25104877806e8b14d03dc8308aa0aca64020b638696b40f721622854619d80104aa4c4882a41058dac898e3600414a8b1240c82bdac7262b6adcf2c148044c019c856090a0a441510077b22e1acd02bda90450e00190f),
(0x65012214870489b000d34b1805030361a0,0x460768a58e7824800a03a01305806a02a03206207204a07a087f060070064481e330a0e62d641b8c98bdb0010066a46773d8b2247002e2f638c02192d5b1c51bc861c00b8bd8d4916f4b4101c4ce1058541e0a4c409341e32141162ca23c0017a62a61169338106c46f00140b),
(0xa91255098c4a63000076c0068680f5800,0x8c1ee6b16a4a0e6290620803140300768440c83028c3b823c6180291345a803103903d00901502101101d02d006043f830038030804a61da472465418116346b8240321d0c5144148c0c21c29520a2104676a98e2400f7360051851585ed018415c10a7082a18090645e7011808),
(0xc91255098c4a63000076c0068680f5800,0x230398a46a18b7a54e188200940051260316904c20f0cc1031860ee08f00346a00a44d00d40640940c40e40f40240540840440740b401810fe0c00e00d053020958db16082a70cef634800394f2ac2611da05a0ca7a5c5234417b88a81db100c0c21c29520a22a0c0831a35c523030e40a5454084173cea811b103da0309cb82141011e0a),
(0xe09255098c4a630004b2c0068680f5800,0x4310d10f00e5c700f54d0095e406806504c00440c4ae00540740246100a403401810fe0c00e00d8321d091143103067215224062001c6c5092e290272098a1c1310804171dea8122d01041628101c5e7001a06),
(0x1047255098c4a630004f6c0068680c5800,0x28c82883883c02518440c7148342b829c10c3b87a023c13402902d03903d015021019009006043f83003803681425b866095ed0282b78cc24388360041429313bdca584113404d19d800892a2c48b6bd0e040b15196d715e08222a33dcd518500ae20001d08),
(0xc2052214870489b000d34b1805030361a0,0xd005c3903ce21c3ca3823082d411800a81681081481880e80c81a80681c81281e821fc1801c01ac8d718714be0028582820114a8e4024ce595ac78c8b199c083e2d490061bdac724eb4044a615d0880e430da9041f162ce550a017b01142c866a4107446f001a09),
(0xc4052214870489b000d34b1805030361a0,0x929068118248c2002a022b5004205a06206a01a00a03207204a07a087f0600700640246f731a612c8b1b5208be0e32c866a4107446f20d3002e2d638cb20cce041ec6a480335233b9ec59889801716b1e30106e3250f6b16b225c61c5af800861b52083e2c591634b4107c4ce00160b),
(0x240f255098c4a430004f6c0068680f5800,0x460f7358b5250731483104018b00823ad21982963d015a110018ad414e3c815c30c41e0ca00ab0200489800681afc1803021801c018c072152a4056c38d824822a094805b50a2992f70ce0510415b12e1882a1b9a431de0018a87358f485620a86703591710a9602061acf14002f710463b58a20d801050a4c4e8496006448b198206b86231dec5250062cc480de5414cc582238352f6816251a280b928031661c08d2882a70cef63480035ee42c25128c3030e40a5454098019d09098442952062cc780dc84a1900148b88cc6595c8041f14b44151c607322d220cb800af645a9011919),
(0x2c09255098c4a430004b6c0068680f5800,0x218f20d4026004a022d28878062d0805257002a03a30806a04201200c01a087f06007006c494e80409130c03610274a905130033a121308853918200e0a8a42038d8a125c5204223b86a8362401041628101c5e7001807),
(0x3007255098c0a630004f6c0068680f5800,0x108bdcd62d4941cc520c410062801522818a58770478a19050d28d40570878c3004a05207207ad5002a04201206206a00c087f0600700605950e68de90980860cc50ac8d4a0a662d311b6002002a61d627a46101c8e525ec5880b2a1cd1bd2a315095b0116c066681ee42c450a8c2500ed712237848360041429313a0a962cc36c6004152b61a0d1c4071914c04051484cb2b90083e2969968794107452d011a0f),
(0x3043255098c0a630004f6c0068680e5800,0x28c6a032413002552c43c41040c0097a01343b86886940396a802902103d01108c01d005031035043f830038034152b6020d88cc82a56c341a38806c24409094474006c21c49520a103d415b486121ce7a961040d113583390a90a051001ae795614094638c8a602018a44d780c20ae285394271de18920d0104a18410645e7001e0c),
(0x4d1215494c4a1b0007361060e600441a0,0x1183dcd62d4941cc520c410063009806c40978c30248a58678660a08668f10d2807201a46004a06a07a032022052087f06007006d7adc4540c8880e00886c32145498a0530ee8b4226044929e238180129c0650dcc889af72140892065bc0e521622192d6ad0e2020a88deb43d2d04071710412b14081a2e3b5eb710103450a01180b),
(0x4e7215494c4a1b0007363060e600c41a0,0x79813c4842b408c7047a46981b4f8378833418472019433c39061862052c830838043003803518457b8ed0c401009253b86b53008191cd63d255ad04801a97446f1040c714f14a8c60284d71d012bcc5500e26b1d108d2c04087586288216f1a5cc6c4832241059dac8a0e0614221a889314ca01c2d63a221a5808202b3c48209c0a2a5cc8980232981725e5384ec1140954466519c5101a78bc2b7b4102292e8a0884c00b636237ad0f8008e1c5a9001914),
(0x10d1215494c4a1b0007363060e600441a0,0x2307b9ac5a928398a4188200c701300e307b9ac5a928398a4188200c6810496114b06e21de8504ab688c00c600320e0112f1470cd14b04f0015c810c1a51a30ea00a40540240f40e40740d406410fe0c00e00ca11298770e0600806530ee4bca1028c57b82b389ae7b6005444832deb0214e241266bdab520113408e600e21a4c82902c01ca91990220427644061a92511426044ee1894c3014e389ac7942b43da92406e881ee5020d320515a16d1bc104c5c42882a61a0774405128273418e881ca13ca6836210154e098103c5a2031812),
(0x10e7215494c4a1b0007363060e600c41a0,0x1048568e08d30148909f06a38720870d28f30308910518668978c40a59050086007006d52dc72c0cf20046028a17c5cc3ad0078d2e834244100f1a4d06b16f6b8104188a8adcd0290b2c0c37a1701bdb1025c46ae0e2222050dee53da2340ab881eb682083254e20c89041676b22873c0a42c50325a20818e29e295188848df0634115b568801e35448e09d822812a88ccb43e00238716a5eb03888141496b56f8010a1c5c4001713),
(0x1125215494c4a1b0007363060c200c41a0,0x8452c1b8877a1412ada230031a04c0369879881c80c8245a800552c2b413c70461833001939043801d02900d03503103902503d015009021043f830038037b570011c68a1491918b3c42880140115ee3b42b30145135c7785663014e395626b020284ee531a3118891a21103d875a8ce7844d3c0a0191208aced641050194c3b86d1044032987725e50b5eb041483122e201237a18d38967030a110d44499ca7b44681571028ce2880d3c5e11040771591499423014c3ba2f0942651c408322e298a07304a8b4e1011f14),
(0x1143215494c4a1b0007363060a400c41a0,0xf1097805ae08d2866802a72063867887015001203a05201a07a06a03200a042087f060070069190e86402b8800611dca0b58579c20628a988c46280ca61dc36882e500af68a0132daf5a90081a2470580498438a0a7100ca61dc979423490e8040315b1cf52cc0822226b94d2bc101456600190b)]

set_option maxRecDepth 9999 in
private def d17_24 : Ds := [
(0x3061215494c0a1b0007363060e600c41a0,0x70468c01d52c33c0b812460882800518462021c0396a802503d031035043f830038032212f1822d831623014c3ba2f284070886c31145498a07304a8b4e120d2b6022d81d0e509e5041b109825380ca1b9911216f4b4101c5c44106d4ae2f64002328072bd8e8844a7040681e2f2a08b4b410645e300170c),
(0x2a9460d4434181a1b3023010e020c41b0,0x460f7358b5250731483104018f00831c1c41e3d441a2c23940da01a80c88a2501d615800494201c81e80e81280a806803021fc1801c018402699444a0a7104ca4822d814e9500cd3962e0892a28047734d108449018a83b62a51407718510a5ea324ee289e188047080a65a5b152822694f04c4c0011a09),
(0x42b460d4434181a1b3022018e030c41a0,0x1183dcd62d4941cc520c4100640020ca660b78d50368510f38e48032140158a6803a13004a06a07204207a05a02a00a01a052087f060070069514070b9a6888c5500417a5d1399453a40f145c1328a00a5c27c4e9088cd0454541da23ad218a20a02920334e58b841135283822b828223840532d2d8a9cf6186082a242a447695500c4c0011b0b),
(0x6e7460d4434181a1b3023018e030c61b0,0x1d62503d441a21c2de3923543467c1bce2023940902c209630a19800700b003021801c01a920694ee10cc11b00f42cb070486280ea4bc4c7044169c09596285106b43d8d70600105256822a320ee63c102190588c83021ec4c1ae5882049ca853566514c7481e28b8220b5203a0d15a963402040bc4d60c8b7a010745ac00180d),
(0x103946c14704061b030c20c06980c319b0,0x1183dcd62d4941cc510483006440488708bdcd62d4941c2231483006400089708bdcd62d4941c41314830063c00516d08e40f59050032830b30848540b3855803a04a04205a06a02202a00c01c087f060070067019a45052b194c04b4850a9033a4c7510702b6201a880299c77c52a49da3344b0200c5491a08a8683806a234ce3bd25314e46822a1ad2d3250704171515a63ad258222a02926394101c5a403180b),
(0x2429463144c4019a63032806086c0f5800,0x845ee6b16a4a0e4194c20803220101781033410c3bc03959c13053872441003d03501d5bc02d00918402900d006043f830038031282048dc77c48921d420c46d8006402427429ab1282200c8f3ba29200670a56a6a04720923041b10a84179dc08262c50921228101c5c7011808),
(0x2427460d4434061a1b0c2806098c0f6000,0x34c29c01281aac21de39019a2021023d6306118008c122ce15e09601488600480a803007021801c0188206356440ce551060105e77452a480e41984d704226822b49547401aa29c2e5bd22594061359178503028a4789813b864024ea7098f0882d5a4e51a140105a9381048ad420b5074946b5008379dc08262c50c8e4bc103c58a001b0d),
(0x2687460d4434181a1b3023018e030c61b0,0x1280451ea0eb16f1a30c110e1c90cc1e71013e0dca04816104b205001803805810c00e00cea300497b4b10c18e7a08559a231002d31c6a595236010f7060b510645820c3b9af4044d49c082c56a08125689873214209c0532d4d8a58f03963340a720022698e852ca92a8c9381c28bc23222005c5ee6b18f7020432cb11882d3812b2c50a00180e),
(0x4c925408b0436300073620468600061b0,0x460e7b58b5212639483104019204029c60f7358b5250731483104019202049c0229a0de30240a41809c09e3c800889800a81881a80481281c81081e80e80c814806803021fc1801c0198e06284488c255080e31db1794241a4e8038d15b0644192079e2b61441628103c5a6021c05),
(0x408b25408b0436300073630468600061a0,0x2307b9ac5a928398a4188200cb021146307b9ac5a928398a4188200ca820156307b9ac5a928398a4188200ca011246307b9ac5a928398a4188200c9810256117b9ac5a928398a3208200c90013454e06f20f1e302504e1e61e802d02f00442c00a40b40c40540840d40640740e40340140f410fe0c00e00d607b904525a6184e0530ce88865508ad3860e89803221e9045c662c8349d0071a2b6094679c30744a0051c06),
(0x448925408b0436300073620468600061b0,0x845cf6b16a424c728c8208032c08053845ee6b16a4a0e628c820803280409330c5347a051413813c01113003103578400902103903d01901d02900d006043f830038033082a615f1040e50898a040f16988349d0071a2b6082679d50744a0021804),
(0x22b60558230e03800532b05026b1041a0,0xe1800ae28248958130c38278022d5094057005207203a06a03207a04201205a01a04a087f0600700685b889040d178dac308608162409d20708af8a02a6b0c21860524401281a953223389270382a7c50228440624ed899455a1e6702238248b4386f244c98008833c6083a2c5b9eb520103c489001b0b),
(0x24b60558230e03800532b01026b1041a0,0x22910c38d50928940958610328860b6807205207a03a04205a03201a04a087f06007006e7ad48040f1225ee41d6082a244a164718104c5e35a08f182098b8c5129a704590484453b1418b60902d0f718101c489001807),
(0x108fe0602600e0380047260700e6073b80,0x8380156ac0313340353287246841b443c1b882803902170402d834f8300600a0120430038034a9f109d6280061100695322e3be0b41931228ae7b40e62c8230c2522c0869930728a42a0ce041b15b1c40350b0c18928c225012d7c5c72340e32c30628ab341a822811794620a4e073e2c510ad338104456c00190c),
(0x6a760558230e03800532b05826b1041a0,0x25641e01084c3c421238a1822d43107c1a0e2d21d83560c235429a1463cc15c19e021801c01a090339ec00e2b1040d4a99131cab241e33440e6a1a6031641402f1ad001bdc18192420c0b635d0414c20814c6a627315c803c643c12c58440624ed89945500457a5ae0acef72d0a4c0e48804051da17b12629066041017358b59070021af899cd618620c0a488086021ac7c162198904346f0456c001911),
(0x700fe0602600e0380047260700e6073b80,0x1a63e0ccc0cf0c700d46f10714b16f1e600c5cb00e50c1e110f0ca14d1c81c912e001802804810c00e00c805a1ae7b0c12900c435c759825088034a99171de2004697b14e41c806b1660a1ca281cc6a0835882551df108cc28012c035c620d02094855a1a0832267008662da772145290cc5a22e6c00a081e2198eb6a48073168099a9284623812c7c5ca2916d41a2c74004031a82856271861128096be2e390a8338106c56c001c12),
(0x7019e0602600e0380047260700e6073980,0xa52814b14616e00740f4cf00c4cd10c1811a110e16d0095c90025aa18706f1c104d00344e04c2052013e0c01810c00e00de93c06a40a2008823045ca63d2d10407731517b460639a8204c2195ea4c06758a20080a8339676b124731b10102810ca02198b69dc8514a0699cc521612100e62d03335255082900e27835e310547035f16244149c608be0e53d4780d261440100210e),
(0x868fe0602600e0380047260700e6073b80,0x2307b9ac5a928398a4104600cb81c04ccf00c40d40e56f12e10b18616a16e1873e0d691810ca10f1a106c06d1c106e004802801810c00e00c80635060adc72808e6a16133125088034a99171de4034ce6290b0950402d864c1c72948d3398042c3010469501cf8b4e52196c041d143480635050ac4e304433812c7c5ca011b0a),
(0x109560558230e03800532b0582691040a0,0x4245a483c8341b838470c7146ac53411813c02501902103501502d00d03d02903900901101d043f83003803525ee11e055c40b7201048d448bcc0221ac7856218820624ed89945684a3102068a98b43cce04071491ee41d698a890039e959c1024548001d08),
(0x10a760558230e03800532b05826b1041a0,0x28201ac1a0c21822123561840ca2964143863cc05229a31015c09e7c1821801c019100325e3831cb680cc5902e10de45c0ce7b403521203a90e12c257b970429230122f43dc0811263c5661b4105850c8900951d6e120257a8022bd2d705671040d4a99131ca970148596071bde90290b140e670440624ed8994572d1003c6a8912f5a20071951225ee4c00851227598838010d7c58b001611),
(0x22b60718230e03800532b05026b1001a0,0x460f7358b5250731483104019804023b8a41841a41c0dc30e35404c25025605e00480e81c81481a81e81881080c81680a802806812821fc1801c01bd2a708f142c204bd4e08228588e979dc10456812864031682c5ae324e07054f8a0450880579da9619420952c029f169d277b8408950151d20708af8a02a088a049d8f6c54953c4e044a159dac308608162409d4f705302c440011d0d),
(0x118360558230e03800532b05824b1041a0,0x6104a04ac1b80117885345044844247140a833c0a400901503d02903900d03502d005021043f83003803525ee11e055c406191a86402b88041031276c4ca2988b6a010645e31916d4020c8b8c97a967041111392a715e080a2b398646a0100c56c001c08)]

set_option maxRecDepth 9999 in
private def d17_25 : Ds := [
(0x422960718230e03800532b05026b1001b0,0x8c1ee6b16a4a0e629062080332080471244300310390294ac48461c5a85b403d019035009025015006043f830038034bcee0822b4094d61843040b120402095ea61da64812f709482ac2751c4f2a60e0c40a389e54c1d108041534e08322f28447628106c5e5011508),
(0x302760558230e03800532b05826b1041a0,0x1691ab20706106e0650c10460ec1870e82030291aa04f3e0c10c00e00d2f021473416272d001bdc181924019ac590480bc685ba00224d178d2e021471c1657bd27522025822e284408b5233a984580ce7b603521e80248b140e6720833396c7c4107200b3a470215f07216748d448bc250352a6446712dee8010a345247a170038c7891287ba0059cd1491ee4c008512275a164801e34c4ce001312),
(0x303560558230e03800532b05826b1000a0,0xb4884903007203b018328838249008b50760a6805223014837001a11806254847806ac40d5801202202a086007006b43dc622470881270290e140257adee43410325447b9008248a5c4e5088116a4675304051da57b124098044358f0ac432880d4a99121c2971c104156a8bcc4021ac7c5621a4e0521e18144e4a8f00382b895e97a96704510139c85c00f19e244bd27522025822e001f0f),
(0x804760718230e03800532b05826b1001b0,0x108bdcd62d4941cc520c41006640845308bdcd62d4941cc520c410066000456848b49049050838b50518428c40d5807a760a6806206a04202205a07202a01200c01c087f06007006a49caf1402e880e978022415d15292f138112856751cae0822f809241ada80419171864431608362e31d492bc10145c1021b07),
(0x10a7e0300230e03800532b05826b1061b0,0x15a41439638a34a41a39200c9823d608c41e39434221201089a356018a1e01a81c803007021801c0181ac09065589c61910e3020d8ad801b10d31d6e090222a8e06a62c78cc06a161831e4181cb6214669c872804a4b22173dcb8350350229234603396183144288275018f8b520634ce1850229083419c08362b60c8b6a010644ce001b0d),
(0x3027e0300230e03800532b05826b1061b0,0x430f831243b07285a44241187a030481c02173472433c7306a802d6ac03103503900600e043003803601a120ca8138c06b024195627188372d8081a286806c33881589a8288275018f8b52501d8a139a84846072d88519a721068338106c56c00dae3314858483031a870566390222a8e06a62c78c0662d01735e4031a670c28114841b98b444cd8012753c0580a2e08c8b43410644ce001b10),
(0x3047e0300230e03800532b05826b1061b0,0x7283b02b843041c0217a071c69473461433c7306a802d6ac03103503900600e04300380320d6869a0c744041a16c341ae8806072d88519a72044551c0d4c58f1818d4382b31c85104ea031f16a4036b8cc5216120c0662d01735e420dcc5a2266c000634ce18502290ea2bd208062e1106b43410645c600180c),
(0x46a1e0300230e03800532b05826b1061b0,0x21815a15829a20e3542d234a09809a016ade01ab4201c803007021801c0188a00a5ed8b147034cc58c2e1288c69811090a3808a209d4063e2d48c885b0106c4ce0358670c4b09481115470353163d8d00c417408530c888016c6c5c6001409),
(0x50a1e0300230e03800532b05826b1061b0,0x1a120104910920910c0ad1c91ab00540640858100240c40b40a40d40e401803810fe0c00e00cc36b1641203000c0c434c75b82420ccb6220e6c4030396c428cd390036b8cc521612340c33861588a4180cc5a02e6bc85104ea031316bc41524a083e2d38c8b6a010644ce00190a),
(0x7021e0300230e03800532b05826b1061b0,0x248848b48e48e38d0900901807a032c3805ac0804206a06201207200c01c087f060070063030ce209616a0835b5068b1d0008258a9ec8340900dae33148584801a0ce63dab390033350b0b98f20c0c434c75b824190c86820e8ad893a8b01022e784470a8058be0c48c865b0107450d00180b),
(0x8047e0300230e03800532b05826b1061b0,0x1ae10f20c00740940640b40840c40d40e401803810fe0c00e00ca2081e96a9913c1d162d0519d24839b1190a85316c680a418602338835c0086b22670c8862c106c5c6741711912c521aa494ef1402e881d08b16d38d0a239b062c650454451ca978a017440a49ca20c00e8bc647316081a286906b43410645c600110e),
(0x86a7e0300230e03800532b05826b1061b0,0x5385a472443c6143b85b45a872069472c71c61c0393047284245bc60411813068413400e00604300380360c08698f0704836818b7060651060331680b9af21540124ed885cf238086acf062863230ce80161434222a8e06a62c799ac0408258623181867104b0b505104ea031f16a464821ac582267018d33861408a4001c0c),
(0xb027898181c0e0380053230582631301b0,0x3d000880ea8a09c1ca25e21224a1d800a818b4c29a01a94e15401e94610a003007021801c01c5ca3ae0240526191ed400a68b1693ba22520b0004607b168299a9208255240d745e7191ec580a68b50303da8214c162c64419e08362b610665b0107c50d181ac598a87a8830310d79d6629083699e062225590685b0106c4cf00190d),
(0xb039898181c0e0380053230582631301b0,0x878a58668940730860d50660c08b7807af48728c38012d0802a260268f0827800c01c08600700641b4cf031112ae0e51d7112029324ee0284828e011900f32d912b5020a810734e58a4412bce96b98a0106f4340c344ab388208298e2c52303da8214c162d220820a79cb170c0d62cc543d44001a0b),
(0x1079e00c13010626003c3c198060c319b0,0x50c02949469c0257a402d22802169470c83c03563803903181cf8300600e01601e0430038031054082c6d6392d0812e5960c388a6031e36c5272002a62d236b9e2089697020c8a9a8381c61ae2d79001729ab1a58712c20535cf824e23a003315cf5b48e5c1aa1200788507010a67446d7844a724106c56c00190c),
(0x15902b180710c2c00787800e061c33980,0x6bc53802503900d02d01502901d03d031035006043f83003803005ea6aca36244f8322111d656aa0f6c4223a92c5840f5b1ae1a8e2035e6105233ad8f6c16c0a411388416354f1ae2083e0c534255c4e2714e941a047c40f83621125475b0417b54080e2c5bdb062c27045227ae0d505208b84112a0062db11bdc749486801f14044f62c101c5aa001110),
(0x81f9e00c13010626003c3c198060c319b0,0x14bd22ce012816a9e01ab0639431c2983867c1ade30a21634e28619a24a38e21c00700b00f003021801c0184504b94d0456c1900e79d91519053018f1b6293902e602021ac8a6844c4b8105c54d089a972caa60208381a42ba2b198415a9a0732074a0e030c8d895cf625a0808ca2c42c5381011123884415020b1b58e4adae0404849e21001d0d),
(0x8261e00c13010626003c3c198060c319b0,0x10e20d1ae00b40940a40440640840c40d40e401803805807810fe0c00e00dc182d8a381a3129cc0404458e21105cc582098a9a83906f340ae8820e6ad82428f10a064398b07ba20001406),
(0x105902b180710c2c00787800e061c33980,0x31a40a40e012b5000e80681c81680a81e81a818803021fc1801c01840c534655bcc2005ec588e32b5417814d5960c488207b16a38dae114e97188f042281054c5be2d1c00e2a4e83408f880ae49c867821142df06b822045490806b6290f6904112d4d0419178deb829a17022913927290d003e287ae0d505208b84e39509040d1790e94400e6be262882a78c106c56c001211),
(0x10f102b180710c2c00787800e061c33980,0x4b469c6ac6a419851463c5382a842c79c00d02d6bc79482020c5106987a40296a07b83b403103503d0060430038030806d508cf4316f0b41059d4c489706c4224a90f1ae0d884485246f31c09215b1431cf0804e5320d2ad6180dea401ae13c2052562831ae5840272870691e87262532cf0011c9444e65960021ca0710cf8a5883a4a08a1cd790c102daa1a58f209706bd110b843498e5045046b1c9684037acd0624407aca20a58e6a9e10354b3c18e1044362d4d7c6000880b68d507b1020be006a87162d6100d2d5404f4416f884491b9aa681661052c43c6008d4d591ec409203a0ae591af31d20438ad899e482ded505238b84d5c06f0a011488221a9a083e2b6082b6a8106446f001f20),
(0x94479240063509a60103700585831061b0,0xf68e50a70b30778b29f06668550960d48730f38a5897800c01c08600700641a9c6031b17ac2229d808bd0a488292bc08544ec105ec424c551c020bd49018b13b001395e25b1064802c499ee39542105e9530e58980f018ec10d2d505e6004833a84d60c8b71810645aa00140b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0 : ∀ p ∈ mp d17_0 ++ (mp d17_1 ++ (mp d17_2 ++ (mp d17_3 ++ (mp d17_4 ++ (mp d17_5 ++ (mp d17_6 ++ (mp d17_7))))))), StV 5 [(11, 2286572151)] 17 T18 p :=
  stV_append (batP (w := 124) (by decide) d17_0 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_1 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_2 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_3 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_4 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_5 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_6 (by decide +kernel))
    (batP (w := 124) (by decide) d17_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_1 : ∀ p ∈ mp d17_8 ++ (mp d17_9 ++ (mp d17_10 ++ (mp d17_11 ++ (mp d17_12 ++ (mp d17_13 ++ (mp d17_14 ++ (mp d17_15))))))), StV 5 [(11, 2286572151)] 17 T18 p :=
  stV_append (batP (w := 124) (by decide) d17_8 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_9 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_10 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_11 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_12 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_13 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_14 (by decide +kernel))
    (batP (w := 124) (by decide) d17_15 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_2 : ∀ p ∈ mp d17_16 ++ (mp d17_17 ++ (mp d17_18 ++ (mp d17_19 ++ (mp d17_20 ++ (mp d17_21 ++ (mp d17_22 ++ (mp d17_23))))))), StV 5 [(11, 2286572151)] 17 T18 p :=
  stV_append (batP (w := 124) (by decide) d17_16 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_17 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_18 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_19 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_20 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_21 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_22 (by decide +kernel))
    (batP (w := 124) (by decide) d17_23 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_3 : ∀ p ∈ mp d17_24 ++ (mp d17_25), StV 5 [(11, 2286572151)] 17 T18 p :=
  stV_append (batP (w := 124) (by decide) d17_24 (by decide +kernel))
    (batP (w := 124) (by decide) d17_25 (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e17 : (mp d17_0 ++ (mp d17_1 ++ (mp d17_2 ++ (mp d17_3 ++ (mp d17_4 ++ (mp d17_5 ++ (mp d17_6 ++ (mp d17_7)))))))) ++ ((mp d17_8 ++ (mp d17_9 ++ (mp d17_10 ++ (mp d17_11 ++ (mp d17_12 ++ (mp d17_13 ++ (mp d17_14 ++ (mp d17_15)))))))) ++ ((mp d17_16 ++ (mp d17_17 ++ (mp d17_18 ++ (mp d17_19 ++ (mp d17_20 ++ (mp d17_21 ++ (mp d17_22 ++ (mp d17_23)))))))) ++ ((mp d17_24 ++ (mp d17_25))))) = ((T17.drop 172).take 624) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f17 : ∀ p ∈ ((T17.drop 172).take 624), StQ 17 2286572151 T18 p := fun p hp => (stQ (by decide)).mpr ((e17 ▸ (stV_append g17_0 (stV_append g17_1 (stV_append g17_2 g17_3)))) p hp)

set_option maxRecDepth 100000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f17
  exact absurd ht List.not_mem_nil

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H2 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H2.leaf
