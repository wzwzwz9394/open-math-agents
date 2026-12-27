import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H3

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
private def T19 : List ℕ := [0x1fc0201ff01ff03fc0ff07f87f8ff3fdfe000000000, 0xa1602e17801cf00013016069b2c048065030361a0, 0xe03c701f701fe03e7003803800f03c1e01e3cf7800, 0x13e031f00e0e0003cf80fc043807003c1e1e3cf7800, 0x1561e01861f33c153356600180c0c1800608c4000, 0xfc007e017e01fc0200f0078078f03c1e01e3cf7800, 0x7fe03ff03ff07fc1ff0ff8ff9ff7fc00000000000, 0x412a208b0cc145c13c060006990c04c065800360a0, 0xf81d9c70038e071c1f80fc0e05c0f0200000073b80, 0x68322a1926190f300fc0780e1ac30c0600000319b0, 0x6902002f2a810f0c0cf047899a330301860c0c4000, 0xaa02002f2a810f0c04f047899a330301860c0c4000, 0xcce0666061e3c303f07e0019c33800001e3cc6000, 0x666030f030ce7e01e070000000781e0cece0003b8b, 0xcc0e6606061e3c300cc606061cc3b018060c0f7800, 0x700e1e0729873c0c30f18606600c3018060c0f7800, 0x1430e6606061e3c30ccc606001c03b018060c0f7800, 0x3cc03e6000066300c0cc6060784f0bc1e0060cc61b0, 0x143c3e6001866300cccc606180700bc1e0060cc61b0, 0x3cc21e6006660bccc3c47e0018c3031980102001b0, 0x69022a8107e10fc00f305989e23c00c061830001b0, 0xaa022a8107e10fc007305989e23c00c061830001b0, 0x330e1986019e0f30cf05f800630c00e070000f7800, 0x100562a8107e10f800f305999e23c00c061830001a0, 0x680e2a0707870f0c0cf0660f82f0030180000f7800, 0xf302798019862f0c03318180630c0c26160c0c61b0, 0x98c22a611f813f001c31618198030301860c0c61b0, 0x3003f061e01e00fc0c335998663cc00201060cc6000, 0x16802aa01601f803c0f0078099a3333198060cc6000, 0x300cf186607803f000cf66180640c83c1e60c0c6000, 0xc3e181e6066b0cc0cc666180700bc1e0060cc6000, 0x1ac02ae01061f003c4334198660cc3c1e0060cc6000, 0x30ce6066019ec30cc0ce065e03c003c1e60c0c6000, 0xbc020d190a9913310cc78001e03010d0660c0319b0, 0x1430ee18007980c30c0f6061e07c080c0660c0f7800, 0xa80e4a0707878c0c0cc6078e02c00301860c0f7800, 0xb00e4a0707878c0c0cc6079e02c00301860c0f7800, 0xccf00666618303cc03e01d98330301801e3cc6000, 0x303f00666618303c033819d98330301801e3cc6000, 0x6222218908270b0c983381b020600c0e06020c61b0, 0x42c2080f31a10b0c983381b10048030981880f7800, 0x2aa00ab140718f18cc0998981c3700182080000a0, 0x6a200ab140718f18cc0998981c3700082080001a0, 0x130c2067819e0c33033099858630c30180060c319b0, 0x30ce067819e003f0333999d8630c30180060c001b0, 0x80962a2115811e0d988101a0180c030c0603ca7800, 0x67c00fe30ce1e1de070cc0cc0781e0c0c0000000b, 0x1f002f800286600cc00f1860783c00ce671e3cc6000, 0x50cef80028660ccc30f1861f83c0002011e3cc6000, 0x1fc00fe00ff01fe07f9f81f83f003c1e1e0000000, 0x400cef80028660ccc30f1861f83c0002011e3cc6000, 0x140cea066061e0c303f01e0199f33800001e3cc6000, 0xccea066061e3c303f07e0019c33800001e3cc6000, 0x50f0300668780003c0cf1e1999f338301860c0c6000, 0xccf18668780303c0cf1e19e07c08301860c0c6000, 0x1280e0a1706a305a0055181a982c0030081e0875000, 0x1a80a0a1706a305a0055181a982c0030081e0875000, 0x1aa020a1706a305a0055181a982c0030081e0875000, 0x1a80a4a1506a305a0055181a982c0030081e0875000, 0x1aa024a1506a305a0055181a982c0030081e0875000, 0x1aa024a5106a305a0055181a982c0030081e0875000, 0x1e2024a5106a305a0055181a982c0030081e0875000, 0x1e202685106a305a0055181a982c0030081e0875000, 0x10d46474521e90298055181a982c003018122895000, 0x11446474521e90298055181a982c003018122895000, 0x114464a4521e90298055181a982c003018122895000, 0x2b024a4528690298055181a982c003018122895000, 0x114464a4528690298055181a982c003018122895000, 0x1280e06a34a5505a0055181a982c0030081e0855000, 0x1a80a06a34a5505a0055181a982c0030081e0855000, 0xc0ef101685105a0055181a982c0030081e0875000, 0x1906e047007f0a6025418630183c080664ea800000, 0x60c2e047007f0a6025418630183c080664eac00000, 0x1906e807007f0a6025418630183c080664ea800000, 0x60c2e807007f0a6025418630183c080664eac00000, 0x1906e807043f0a6025418630183c080664ea800000, 0x4146e807043f0a6025418630183c080664ea800000, 0x60c2e807043f0a6025418630183c080664eac00000, 0x1906e807047f0a6025418630183c000664ea800000, 0x1906e047047f0a6025418630183c000664ea800000, 0x60c2e047047f0a6025418630183c000664eac00000, 0xa0a20e0320670a6025418630183c080644eac00000, 0x12092421320670a6025418630183c080644eac00000, 0x47023079061f01980553018e190c3c060182011000, 0x1c6023079061f01980553018e190c3c060182011000, 0x4702e301061f01980553018e190c3c060182095000, 0x122124885280708a82151e032188c0001e60c055000, 0x3c321987181f303ccf079800000030d861830f7800, 0x3c32181e19e03cc0cc3e61c0000030d861830f7800, 0x10ac282e101e7203c03f07999833c10d06183000000, 0x8332599807980c3c3301f8181f0380000060cf7800, 0x2aa00ab0c0788f01c367818790c30060082011000, 0x6a200ab0c0788f01c367818790c30020082031000, 0x40a614290b818ec0c4c78105003012018060c21930, 0x532014f0c0f29e1598133ac386060040800003980, 0x54601590c0f2e615e010fa338181800c062100000, 0x10560781c261390d68c0b98de1200c0000630001a0, 0x10a42084bc91d610423121624c3001210ec01823080, 0x4833386601186833003307999e0fc30f870000001b0, 0x12b0291998587c0c02c34660198f30f1f80000001b0, 0x20b20acf053f015c02f0c3b0189858030c02100000, 0x2292801d0683128414522a205b000f10430a021800, 0x1003a4c210683128414522a2079000b10438a021800, 0xa2c222530987128414522a207b000f10418a021800, 0xb0c222530987128414522a007b000f10438a021800, 0x1254222530987128414522a207b000f10438a021800, 0x1c02a22530987128414522a207b000f10438a021800, 0x1a022141903a149044150ca0b83c0048065030341a0, 0x1a02200e5065949044150ca0b83c0048065030141a0, 0x1ca150b065949044150ca0b83c0048065030141a0, 0xc18a150b065949044150ca0b83c0048065030141a0, 0x1808a150b065949044150ca0b83c0048065030141a0, 0x1a20a150b065949044150ca0b83c0048065030341a0, 0x1a20a60c5065949044150ca0b83c0048065030141a0, 0xd0648712253128414522a207b000f10438a021800, 0x1c02a49612253128414522a207b000f10418a021800, 0x1cad105065949044150ca0b83c0048065030141a0, 0x1808ad105065949044150ca0b83c0048065030141a0, 0x1003a71412253128414522a207b000f10438a021800, 0x1011a71412253128414522a207b000f10438a021800, 0x2292801d2253128414522a205b000f10430a021800, 0x2312801d2253128414522a205b000f10430a021800, 0xd06e0152253128414522a207b000f10438a021800, 0x1a02202e1150b49044150ca0b83c0048065030341a0, 0x1003a4c212603128414522a2079000b10438a021800, 0x11c246c1150b49044150ca0b8380048065030341a0, 0x110d24651150b49044150ca0b83c0048065030341a0, 0x50c246c1150b49044150c20b83c0048065030341a0, 0x1a20a4651150b49044150ca0b83c0048065030341a0, 0x110b246c1150b49044150ca0b83c0048065030341a0, 0x110d246c1150b49044150ca0b83c0048065030341a0, 0x1a02246c1150b49044150ca0b83c0048065030341a0, 0x1a20a46c1150b49044150ca0b83c0048065030341a0, 0x110d264c1150b49044150ca0b83c0048065030341a0, 0x1860264c1150b49044150ca0b83c0048065030341a0, 0x1a20a64c1150b49044150ca0b83c0048065030341a0, 0x5c2d105150b49044150ca0b83c0048065030341a0, 0x11c2d105150b49044150ca0b8380048065030341a0, 0x1254209875961128414522a007b000f10418a021800, 0x702203a128e149044150c20b8380048065030341a0, 0x702203a1465149044150ca0b83c0048065030341a0, 0x7428259465149044150ca0b83c0048065030341a0, 0x70228269465149044150ca0b83c0048065030341a0, 0x7428869465149044150ca0b83c0048065030341a0, 0x1ce826946c149044150ca0b83c0048065030041a0, 0x5086826946c149044150ca0b83c0048065030241a0, 0x508e826946c149044150ca0b83c0048065030041a0, 0x50c6826946c149044150c20b83c0048065030241a0, 0x7022826946c149044150ca0b83c0048065030341a0, 0x702203a146d149044150ca0b83c0048065010341a0, 0x7022886946c149044150ca0b83c0048065030341a0, 0x702203a164c149044150ca0b83c0048065030341a0, 0x742825946d149044150ca0b83c0048065010341a0, 0x1ce826946d149044150ca0b83c0048065010041a0, 0x7022825946d149044150ca0b83c0048065010341a0, 0x1ce885946d149044150ca0b83c0048065010041a0, 0x742885946d149044150ca0b83c0048065010341a0, 0x508e885946d149044150ca0b83c0048065010041a0, 0x1ce8a5946d149044150ca0b82c0048065010041a0, 0x7428a5946d149044150ca0b82c0048065010341a0, 0x1ce8a6946d149044150ca0b82c0048065010041a0, 0x7428a6946d149044150ca0b82c0048065010341a0, 0x41ce8a6946d149044150c20b82c0048065010041a0, 0x742886964c149044150ca0b83c0048065030341a0, 0x896886964c149044150ca0b83c0048065030241a0, 0xe12886964c149044150ca0b83c0048065030341a0, 0x702203a164d149044150ca0b83c0048065010341a0, 0x702203a166d1490441504a0b83c0048065010341a0, 0x742825964d149044150ca0b83c0048065010341a0, 0x1c6885964d149044150ca0b83c0048065010241a0, 0x7022825964d149044150ca0b83c0048065010341a0, 0x742885964d149044150ca0b83c0048065010341a0, 0x41c6885964d149044150c20b83c0048065010241a0, 0x742825966d1490441504a0b83c0048065010341a0, 0x1ce826966d1490441504a0b83c0048065010041a0, 0x6302015900a750c12050853051054c18026b0360a0, 0x6302025900a750c12050853051054c18026b0360a0, 0x24920d1100a750c12050853051054c18026b0360a0, 0xa2820d1100a750c12050853051054c18026b0360a0, 0x18222318100a750c12050853051054c18026b0360a0, 0x182223181022750c12050853051054c18026b0360a0, 0x24460d110ca750c12050853051044818026b0360a0, 0x1a302126304a750c12050853051054818026b0260a0, 0x844a25090ca750c12050853051044818026b0360a0, 0x902a300b04a750c12050853051054818026b0360a0, 0x1a302304b04a750c12050853051054818026b0260a0, 0x1a302306304a750c12050853051054818026b0260a0, 0x1810a31810ca750c12050853051044818026b0360a0, 0x1a302320b04a750c12050053051054818026b0360a0, 0x872526104a750c12050853051054818026b0300a0, 0x1041e42650ca750c12050853051044818026b016080, 0x1a22526104a750c12050853051054818026b0360a0, 0x1081648610ca750c12050853051044818026b0360a0, 0x10a32526104a750c12050853051054818026b0360a0, 0x10b02526104a750c12050853051054818026b0360a0, 0x1a302526104a750c12050853051054818026b0360a0, 0x141649810ca750c12050853050004818026b0360a0, 0xcc2851904a750c12050853051050018026b0360a0, 0xcc2858104a750c12050853051050018026b0360a0, 0x60c2851904a750c12050853051054818026b0360a0, 0xa142851904a750c12050853051054818026b0360a0, 0x1a302851904a750c12050853051054818026b0360a0, 0x1a22d18104a750c12050853051054818026b0360a0, 0x5282d18104a750c12050853051054818026b0360a0, 0xa28202272d8150c12050853051054c18026b0360a0, 0x60c2d18104a750c12050853051054818026b0360a0, 0x24460d112ca750c12050843051044818026b0360a0, 0x1822212232d8150c12050853051054c18026b0360a0, 0x442a31812ca750c12050003051044818026b0360a0, 0x1810a31812ca750c12050843051044818026b0360a0, 0x2b200a7d18150c12050853051054c18026b0360a0, 0x4b200a7d18150c12050853051054c18026b0360a0, 0x1a2200a7d18150c12050853051054c18026b0360a0, 0x1210652612d8150c12050853051054c18026b0360a0, 0xa28200a7d18150c12050853051054c18026b0360a0, 0x63020227d18150c12050853051054c18026b0360a0, 0x1a30252612d8150c12050853051054c18026b0360a0, 0x44ed1812d8150c12050853051054c18026b0360a0, 0x2446d1812d8150c12050853051054c18026b0360a0, 0x5c02d2012d8150c12050053050050c18026b0360a0, 0x1a402d1812d8150c12050853051054c18026b0360a0]

set_option maxRecDepth 9999 in
private def d17_0 : Ds := [
(0x30c102b180710c2c00787800e061c33980,0x6147948146a47a48247b07b45385b84bc63c6bc83c6106a07b83bc01502100903900d02902d03d035031006043f830038030894082d882bc600bd8b11c656a84102c8a7c12c188201b96d819ea03146104ad23c606acc20a58878ca4345c93c1804002c78d475b4822b92f240ea0222103d8b51c6d708415b54f1b2300040c534655bcc2081eb629236944100d6c521ed208206ad834a9e61040a5b06e6bc820816a68dcc7a0420bd8b5446d800225bc608322a6882a1bc106c56c002114),
(0x43f102b180710c2c00787800e061c33980,0x1183dcd62d4941cc520c410066816106f3805a01a330978f28052b48c2007ad40c6806ad38c28062c30f48778d30a29f06b70320d48450c38858f60f68340f70e7800c08600700600a98b115a478c20629a32ade61002f62c47195aa105eb629a34c0000b5e3125475b127038c87c4ad2040a5b06e6bc82081ec5a8e36b84102d4d1b98f408228316f1822d51ca90448e63d06081ab6090a48de74810e2b626790c7282282358e49ca0710cf8a5880b460808cf4316103d6c5246d288011b16223cca685806a86783c82105ea6b163740010358b19d4f4082268de082a2c5840d5b06953cc20a80f188b0731620bd8b53467800c7024856c50c704035b1487b482005eb6092373541031aa119671bc417a9ab60cb00044a8018b6c46f01251f),
(0xb08102b180710c2c00787800e061c33980,0x46100802a04a02204205a05201a07206a06207a00c087f0600700620ac6f04191534c53910e642204840a5b06e6bc820806b6290f690410314d1956f308207ad8a48da5124ae3c1008bc86081ab60d2a7984102d4d1b98f408a971e06790114044362d517b600218a7838116212e2a4f04022f2190931e04045ae2844a5b0106c46f00120f),
(0xb08302b180710c2c00787800e061833980,0x660085031ca10b16900e5451a63e0ccc12d12f0094641e514416806816e1e918614e0056020064c31851a90aa12b1841a81ee00c40740d40f410c00e00d253b8c47c220418e04148d48d8e3818f215ae0994629c8873211024407ad8a48da50804362c26791aa49c0e321e55b48012de30a58e6a8017b16228cea68043535647b101498e8711b0880a202d4d1b98f40440629a32ade60840c1bda45a8e2219103946e8812103d6c6b86a38928740e459620310ae81cca4c408002912),
(0xb08702b180710c2c00787800e061033980,0x20e2da30638e0d825e1540cc2563083ca0d034c10611400c81eadc0c801abd229c30a350018b5219a30c3963dc39e00e803021801c019907491cd8440508983781ab89d4549dc433e11020016b162328e37840d62c6753d020880f1acf1635442ba0732931020c8240e9196207040c1bc445a8ed002409),
(0x574c6149840394c2071810ec07d40000,0x12c0a10451c920c20e20320f00358116c16500f52a16808904c00848b00e40a48300940b404406402401810fe0c00e00c042a02a689691948a424015886d0110a59469105ac339e93896188104280626a9710b1e60044b19e2e2900a40da24ac25410020ad4d88c61129007122f2bdcc198100c4e200200a),
(0x794c3148c40994621318126c07c30000,0x4227330ab7a9cd4a0831040128002d088841a00e812c1401a80495801c81eb0201899c19e10200a80880c803007021fc1801c0188a100c8f5322820068505a55a44400d480b4a95882243d458ba040082e53cb044580011805),
(0x53f4c6149840394c2071810ec07df0000,0x1071068f30970858b78960b61f06f40920e50548b20558c0836002403401400c08600700652290968d62880cc03d2b0c1c4398e05b988835e9399697b1ae2400c7ba2638d62040a40290168d2b1150400c4b0b62a29008505a35a4473412f634115b8620a9007122f2b0ce7a4e15881000180b),
(0x5614c3148c40994621310126807cf0000,0x62c60f7358b5250720c410066c00ac3181ccc2adea725a820c41004a00017301896066891844845842801206a260c0806204a02205a07207a51802a05204203200c01c087f06007006f600c229e2b0b8830214169569100aa70c296188220c0a405a54ac44181482b449584a1100647a1d15106852da2486201a880105256c50440c051342b8a8417b9058299100d440144d42621021c0b),
(0x104f4d814e04039602070610e306183b80,0x1183dcd62d4941cc5208230067c04127183dcd62d4941cc52082300678040a7183dcd62d4941cc5208230067400a27183dcd62d4941cc520c41006700012ed2107003ab39038338708072c4904093806a85805a06295097064804b078033f0600c0140240860070066080e31114d620063a96d090684a82040c443b5c61040a60cf1419c1030cf1910d708075212d0ac44300c7425a220d4b03984188aa4bc22184063bd4c8a08b014ed7c188498e052da188d0939808505a35a44200c2a3b1ae32169694c083227218ea00c490b62810468501e68b8e73200312d4d884e60290168d2b1148b7a410745ac041c13),
(0x10594c614984039482071810ec07d30000,0xa300d58114e00240c44416500558918b00840a52e16f081003401804410fe0c00e00ca40202a68d69128a400c4d0a62808860291ca7c501121ea1c1d1280225390383e250150a100900c5a3001706),
(0x801f22c0154407b8003c30d0618a031800,0x72081c7285a40097b419c0293b002d52c4908307b802501503583803901d00d03df830060430038038a0ec6c02612cb1819c96a16c2a8413bd8059228184027a16468dc74a80d195f1590cf029c32344b4854d4c1eb2b8c08bc093906d12d41105877006b89100088e41aca87b041638e022e2340c047b02a3a4c2001b0c),
(0x25314c6149840394c2071810ec07df0000,0x1058062a7087804ab6005a92002ab2054855836001b009f0600c0140240340860070068291400b47158944280416a131198eb7a411741ac31d3002e2f7358c7b8103096309dee83062380d108823041857aa2e001707),
(0x98753013c00079e630c00c0660c0f7800,0x1cb20d00858d00c5c314f00240e40444f1e91e100a48e00f6033e0c01803805807809810c00e00da418149621d0394d06b9895a9f13159003a296adea481af2a2071988303c2254527710034882f3a9c820c080893153cea481ed28e04398c5025cc6c14b7a9307b4c400e25001a0a),
(0x38091541c030781842083c1401830319b0,0x1183dcd62d4941cc520c410068008306908468348870c28e38560c78b3003a05204206a03205a07204a01202a07a06201a00c087f0600700662806763a2442c6053ca469989721878804679561089ac481e78a9662806863a243ac206a58251c8f588274b1706c500011b07),
(0x41891541c08078181a033c140060cc61b0,0x422f7358b525073144120c01a001c01bc80d20de01480a81880c80481a81681081281e81c806803021fc1801c01b5490404478e2119187681098bd6322d0d01df14b020124ce69d4f2844f801464c5cd005cf4890d315420a600515f17354d482021bc910882f6b8104c4ca011409),
(0x42891541c08078181a033c140060cc61b0,0xcb06f16618d18f1c800440a40540c40640240d40b40840940f40e403401810fe0c00e00cc50050c740475844f88150499ae0880a2b9f16992a6bc4304131205845b5008be071840e4bc47694ca19187681098bd6322d0d01df14b0806a58351c2f5882f6b8104c4ca00180a),
(0xc01f53013c00079e630c00c0660c0f7800,0x460f7358b525073148310401a50610cb17183dcd525073148310401a40600fc60f7358b525073148310401a2014c3c60f7358b41cc520c4152401a1014c1adc3963d82ca01081480881881681c80c80481eace3d229e00700b00300f013021801c01ac0c68826415c7315a08ad4e4c184181e112a293b9496822643cf02a92d044e521a081040b221d160ce30110e128e9784401ade1430e47106042921889e72980c525d05bda400d220bcea721205348329ccf42920398a3811ed04180d),
(0xc21953012c00079e630c00c0660c0f7800,0x293183dcd62d073148310401a30610cace19e010a5a19c01a814804a1209e00881cbc23d401ea1624e012c027c180300700b00f021801c01882b0458879e0e3a0808a44d08d4c5c5cd30801815ee03083308a9090677292278500315a08a98f5c124181e112a293b8830bcea125c80082b0450c23a071006b7850c391c30112743dae1282012dee414e46082043c6b89dc4011b0d),
(0xe6154c10f01018798c3331980000c61b0,0x63470402902503901902113803503d00953c834804f8300600e01601e043003803014ca41d215b44113c1171d28828e8782030b451210707b50c03a27191e08218d744e5301aa4a2270acc5025026c5670a0e07b461808a41900f69dd062d03011ae621277ac64602077216f6a0f07b4820062300160c),
(0x2a6154c10f01018798c3331980000c61b0,0x460f7358b525073148310401a706203a93183dcd62d073148310401a601530b8631a11c09c38200881081881a81280c816814a9e00481cc147c180300700b00f021801c018c806b98889deb4a80e28571618483bc11209a180ca00ad07535223044f0454849e0e2980d11d3158505019283ac4a684413a8c5825e8004407990a8b8a7105ea3960672003201c83ae0c6bd070820f290c218c80620eb839af02190d)]

set_option maxRecDepth 9999 in
private def d17_1 : Ds := [
(0x61f4cc1f00007819833301801e3cc6000,0x1070e1902802206227801206ac48032a28052648a5801c02c03c00c04c05c0860070061145ca2140648e083b5d16196f2b1607b4e3811283a00b315f0639a7441a62b00b8b8c5682085393138820710658994f20c0a5b0510bd2b63c10411a389c801896a785cc4ad806bcea8246800170b),
(0x6674cc1f00007819833301801e3cc6000,0x2307b9ac5a928398a4188200d4007865c308920e1e10045c700c60d00240644f18900a54b00380580780180980b810c00e00c41024c51c48e51d0d0416579a2c20d2f1058e5a80f20c117304b804640256c0c44f50823724a433d405b20f6a0801c4e2081ca2162648c835bd2160a0a02d803906d8212f01170a),
(0xc01f4cc1f00007819833301801e3cc6000,0xe6c60f62d4941cc520c41006a81803e870c78042012022c3806ac48062032a28052648a5801c02c03c00c04c05c0860070069501a20accc194224c4061b88a2a0ed044cc72e0541da08b0cf2c162081c41962653d6c4820d1a08a3906052d82885e94a80d20ccc289662b41149c4882860224416156f5100312d4f0b98901170b),
(0x3875701cc0007981a033301860c0f7800,0x8c18b53dcd4882629068380352023838c1ee6b16a4a0e629062080352006876a85347b04944ac4b863c72400902122c23858c70c01101902580cf8300600e01601e043003803481aa41cc22ac241804c3ba2f5a0a60296d7c5cc49d0058c898b44c01d0c105646a462081c41a62a43d07024825c5a3094ca6be00625d101d041056f624641804b43e2e61dc00bd2a2186229c084b1612886d021a0c),
(0x6875701cc0007981a032301860c0f7800,0x1078c1ee6b16a498a4188200d5801a1e117b9ac5a928398a4188200d4800e1d4f1aa18f00852800d4ec20e16300c56908b00b48e1c3006404402407409401803805810c00e00c8364408805eb38820229c889d2f1040f41dc4524653014b6be2e62507591206086d0b16d0450519a071040e20d5149de41a1820adf0380407214119c8f48064120ef4b981481aa41cc22ac232010e132277842202907745e3481492882d798ee021a0e),
(0x7875701cc0007981a030301860c0f7800,0x1498c1ee6b168398a4188200d6001e1e0e00a54d0ca0025ec0095250065c300d40c58710c00b40456908b14f16308e008403801805807810c00e00c41025ee3c504520e0135238916a20d91022017ace838589511a310041011ee444ea18c8012d0f0b9873a00b20d31689862814b6be2e624074a0ad0b04a5a40d520e6115613a0092057168c40190483bd2e604413bd2a23868004027a54428d0e011d0e),
(0x481957018c0007981a033301860c0f7800,0x62f6084805206a90893801204202203204a05a07200c01c02c03c087f0600700714b56a2a1c7819c00bd2a2186228820520ee83c893154f6c1cc026283804d49203585c053c41290c9188204910e8a867001607),
(0x66780cd3c0007867bc30301860c0c6000,0x2117b9ac5a928398a4188200d7029e058b8c1ee6a928398a4188200d680199c0f5a718e00840c40d5eb10d00e4065e914f00a403805801807809810c00e00d0703c4354521218a06054e8ac493140e6b03112569005a7515e612107008834c54f09d0f045a450e0901d0f5246c205aa481a239a2c0a020509e828cc93a40552d81788cd314026a9d10b1283808d78a0150d4969cc57850c020ef4906d0aa0002150e),
(0xa78180cd3c0007867bc30301860c0c6000,0x62e307b9aa4a0e62906208035e0a7818c1ee6b16a4a0e62906208035c006677ac63c03d32c03583078c01930400911450402912400e01600601e0260430038033158e52561834020b81119905810c50302a74562498a0735818892b00522618ee428aa4b4e62bc2860107008835452f0a9206a0e68b04f5242d3150c38807020441a9c9785074bc23511a2025404182d89ca202160c),
(0x7e10298055181a982c003018122895000,0x460d73d6c3212551c8110c01b004a41c60d73d8b419474948110c01b004511c60e6bd6c320a93a88118801b002a82c60e6bd8b418ea2a48118801b002522c60f7356c4a8c541c8310401b0018c4c60f7358b525073148310401b001434c1e012814806816b48018b563883c800481ab1a3983ce01ca1a3d40ca3960d87c19863d234a2c208c0ce094002b022043d63d83da0d03dc39e01e821801c01ac8e7892d0c0c02340c5b870399e0120864b1635386402d822c1a80b08d78cee0c100591af195c18180c23dc1534503800408de51358a5b22d1b887121f05c5e1691232ba0b23dc14b4502800408de75b4496308e7894d0c1002080c58dd05182482c2d7898374490609ae0ac6f8a9203a0cf885c52a407784d142d4a4012e11e2561a045b8226b1e3894c0434698a967062a15),
(0x60705a0055181a982c0030081e0875000,0x460c735e45250531d6310401b107400c60f7358b525073148310401b103808a5039425c00680480c81080e80881881a81c81481280a81680281e821fc1801c018c205b0858bce229cd1026016a14d82ca433ce3745ec0090e1c42d52c80119c3885a9021605),
(0x6a305a0055181a982c0030081e0875000,0x1182dcd23d2a31d0560c41006e01e2031831cd79149414c758c41006e41d003182dcd23d2a31d0560c41006d81aa03182dcd23d2a31d0560c41006d41a80b1831cd79149414c758c41006dc1900b182dcd23d2a31d0560c41006c81280f183dcd62d4941cc520c41006e40e023183dcd62d4941cc520c41006e00d0a3183dcd62d4941cc520c41006dc0a02b183dcd62d4941cc520c41006d8094a3183dcd62d4941cc520c41006d40942b182dcd23d2a31d0560c41006d008e0b183dcd62d4941cc520c41006d008c8b183dcd62d4941cc520c41006cc08c0b183dcd62d4941cc520c41006c80142ea30c38940c68a78d20158b48178328658120c50160d78b68f70d28e48d38a10e5071903104001a01203204203a02206204a00a05202a05a06a07207a0860070066481c55122b3a1b073c9140d86584605b0858bce23240e3a9712150103dc35a88c289641022e198304bd82045c34060a0f2b07),
(0xa610298055181a982c003018122895000,0x8c1ee6b16a4a0e629062080374015812a03a44242a832801100d01901d00500902502102901502d03103503903d043f83003803831023c5c15346a400c271e25624c50206d4c54b3a4a0385e68a16a011804),
(0xa1705a0055181a982c0030081e0875000,0x2307b9ac5a928398a4188200df035406307b9ac5a928398a4188200de835016307b9ac5a928398a4188200de02501e307b9ac5a928398a4188200dd811c16117b9ac5a928398a4188200d9001a8da820d1ca1a51a712e0a90e91ea1420c402714c1881810251e81ab02f02a20e16612820300240640840740440c40940140a40540b40d40e40f410c00e00db043ce570d8688c205b0858bce2395408192d0c50b2004670e216a5ec502080b4517190a800ae6c527052906),
(0x21e90298055181a982c003018122895000,0x23073dab6254531d04184400e002520e3073dac5a927414c4184400e002288e3073dac5a927414c4184400df821a8e307b9ab625462a0e4188200e0015416307b9ac5a928398a4188200e0012916307b9ac5a928398a4188200df811d140240e5c41cc0054064095ac1460aa00d5c80250035ea00854c1e70490231cb1281e50e90075ab0ce02700c4461e914500a44a0015810481eb1ec1ed0621ee1cf00f410c00e00e2463c416adc38460e62c4f0a9244ac0f138b00988a6004f0a20e3922c509e1411c7845690b84523cd02980868d3152cea380af0a226624c8028e5145c3499205384589d68062f0a),
(0x28690298055181a982c003018122895000,0x23073dac5a927414c4184400e102288e307b9ac5a928398a4188200e1012916307b9ac5a928398a4188200e0805605ac1ea02c14510302a04c1e51c610d18e18f04918a1e916216e16116f2072081091270a80ca00540840940140240340740640a40b40c40d40e40f410c00e00e0c505d1391e810549800f1608af2980868d3152ce27241042d868a9e1482075b0b1528e9801e8644a1032a06),
(0x460505a0055181a982c0030081e0875000,0x40c1c641000680480c81080e80881881a81c81481280a81680281e821fc1801c019061040e26ae2c6c0e61910b2b2253c4284c00332964008ce1c42d4b1e0121c3885aa001605),
(0x464505a0055181a982c0030081e0855000,0x8456e691e9518e82b06208037609407845ee6b16a4a0e629062080368006a342461c1947886205a46943b47a021822438c5985b838453053c81082c10c82000d02501d01103100900502901901502d03503903d0430038037847100a0a2ad8d80cef2910c5c5260204e3c4a4501661a48d095c252406394517050b2004e30e216a5ec0090e1c42d52c61801e46c445022608),
(0x4a1505a0055181a982c0030081e0875000,0x8c1ee6b16a4a0e6290620803880d5018c1ee6b16a4a0e6290620803860d4058456e691e9518e82b06208037a09407845ee6b16a4a0e62906208036a006a30ac7b873c5087285302346942180a42043905987a028c69c6b06bc2a80946ac80481802100d00901d01103102500502901502d03503903d0430038038b4ec2c08f1990f601c1136281a90650207735312a0ca040a96ba2763c02438710b54b2004670e216a4a7540060b62940c2f62c10244a2042808),
(0x4a5105a0055181a982c0030081e0875000,0x1183dcd62d4941cc520c41007181e203183dcd62d4941cc520c41007141aa0308adcd23d2a31d0560c41007101a80b08adcd23d2a31d0560c41006f81280f08bdcd62d4941cc520c41006d800d46b68f09038e50e60d28d39068f50178328c40768160f70c50548708720558f40d7871901004201a01203a02206204a00a05202a05a06a07207a086007007168cac3ad0f241ec038226c503529058813073ce6520f10260e614c53c42654003424e5502280b530331e04044d8386a0282f4998811cab2004670e216a58f5400240e2e0846f62c10244a205290b)]

set_option maxRecDepth 9999 in
private def d17_2 : Ds := [
(0x4a5505a0055181a982c0030081e0855000,0x460f7358b525073148310401ca06a02c60f7358b525073148310401c804a03c60f7358b525073148310401c7003518c431c00a80e81488621e0480582127c1ada3c43102981c224a15e28c2c239410e01c9c62841d428a3d63580189cc34a01abc23d43da1d23dc39e01e821801c01c5a32b0eb43c907b103509a183809500c728a2e0a1ec8b54e18202438c04ac888a9a21100132d911b9272a811405a9819260204e3c4a450c2f62c10244a2032b09),
(0x501505a0055181a982c0030081e0875000,0x680480c81080e80881881a81c81481280a81680281e821fc1801c01c0a78a0c3505a963c02438710b5482c1a933c1151d64008ce1c42d4a8b00992f04507001305),
(0x685105a0055181a982c0030081e0875000,0x8c1ee6b16a4a0e6290620803960f1018456e691e9518e82b06208038c0d501845ee6b16a4a0e629062080370006a38c1ee6b16a4a0e6290620803920060760481469c3b469419c12862843c7843a47a86b06202ac09c3847244a073073c58472838c02100d00901d01103102500502901502d03503903d04300380359002338710b52a2a2004c42f31ca740209684d152928040ee09a250b070008ea891ef08e00115515b18f5400240e2e0846f62c10244a2042908),
(0x701105a0055181a982c0030081e0875000,0x845ee6b16a4a0e629062080362006077284b800d00901902101d01103103503902902501502d00503d043f8300380329e01426201994c7804870e216a964008ce1c42d4a8b00992f04507011504),
(0x68b0684154186281ac00c00038a0219a0,0xb48b68b70a78920e30f58022d08e08330958c38928e21040d30608e61010c68c50f70d7802a04204a03206206a03a00a01a05205a07207a086007006a380684be2c1058f028a77448d1a0076a8457312100dec591463b8a1401c953626389a2038af440275bd842a8103c5c35980128dd16912a380624b22f405ae32d0080a2c090ab798716412000280b),
(0x207915414c058001e02c0cc46668c001b0,0x72873052c7a872429c83883c0157a00210293b069c81c23c70c03923803503d01100600e04300380320d09699453bc106456a488e1720e95218b1c4808082e794cc6c220105ee699858440a4a0ec59223040032b5243202e38c0e23146395e9190ed520af8a40f7014208e04330e85020b230714906e7a406444aa001b0c),
(0x20b915414c058001e02c0cc46668c001b0,0x460f7358b525073148310401cc0620c816c123943c6410010812aca2da01881480a9d840c11e01c91c01a81e808803007021801c01806851887725af8458e1052652de30388c518e57a4642b9a64bcf10082f734d02b2204a0ea5b090182220b9e5341ac8808351de08b52e40c876a9057c52020da8281e9898e0195a92190171c837154031e2f4b9e60404460e2101190d),
(0x407915414c058001e02c0cc46668c001b0,0xf18d18042e48a5805203ad40e5106907853802a07246847806a07a02200c01c086007006113e20340ac6b822039a5645eb34171620e2505a9520e962c71202041a1a93bca6500ea4258b1c48080c8d4140f4c4c7190ed520af8a400195a92190171c8373d20322255082f6b8102c58600180b),
(0x423915414c058001e02c0cc46668c001b0,0x1183dcd62d4941cc520c410073414232c38d19030042a5805203ad40e50c70b2853802a07246847806a07a02200c01c086007006a424eb612030448343527794ca0082d2bcd172e0000d282914d7b8e113dcd330b18008351de08b52e410686a4ef2c540190ed520af8a400195a92190171c8373d20322255082f6b8102c58601180b),
(0x278114c140c4181e02c00f018060c319b0,0x35601ab4641e41c24a00c812808bdc018b8a3c6004bce21e01c81e81080300700b00f021801c0198850406861e2b41c05524911b5c03150c1a4ee590a430d6c3c500834077a54410d013a00f4b8712154801d441b9e92b4e8034644c546790a60416819e2c001a09),
(0xf0010684154186281ac00c00038a0219b0,0x1822c21c62861c22824041862c640840a41000480880a81081280280680c80e81881a81481681c81e821fc1801c01c60931068585457b007229b12b86e6816833e22604a4599e383131020475343072620290cb60e0f4c408128ee0c1a9881cd0184b6450f0b1e0514ee891a3001f09),
(0x43e114c140c4181e02c00f018060c319b0,0x1183dcd62d4941cc520c410073c14b03183dcd62d4941cc520c410073814332052260258012062022e08c70d38b4807a04af18d18072868f3887804201c00c02c03c08600700611352f52dd1800417b9aa8a590020e50448e6a4c3089ed70229831474008e2b623499072bd2e2286601d006b923890ca400ad7246a218e801d441b9e92b5a03bd2a2086809d0068c898a8cf021a0b),
(0x478114c140c4181e02c00f018060c319b0,0x6ac7b068c69c6a47b801103571401981403100902578c43479c43c03903d02100600e01601e043003803290c08310b3c462081cd4b22f5a8e803c837454568ca6041870a08b41c0e315f1511283b5e9511c3880662918b444e0810a60416819e2c001c08),
(0x2819e1004a01c030c1401800eb01c73980,0x460f7358b525073148310401d102211c60f7358b525073148310401d001411b4238209e11e0dc09a11c004bc20de01081681881481281c81a81e806808803021fc1801c019489338ef6c54008c4b401af8b14f500821a62542c4143c0382a2c5882a72010645e3021905),
(0x8c19e1004a01c030c1401800eb01c73980,0x8c1ee6b16a4a0e6290620803a808c238c1ed7314b320e9290620803a4044238c1ee6b16a4a0e6290620803a40282333c0313344b88141b44bc7288040296ac71400970468c4182344b02bc7848205941342a801968402d23813c03503903d00d0110060430038037a80410d312a1611814c72e286888501d49345af7082573d4d1c1600116f39469534c429969035513bd6a780412a0911882c43870545a0032608),
(0x7f0a6025418630183c080664eac00000,0x2307b9ac5a928398a4188200eb83c106307b9ac5a928398a4188200eb03a01e307b9ac5a928398a4188200ea83811e306bdcc5a8e941883288200e9824126307b5cc5a8e849885188200e9814146307b9ac5a928398a4188200e980c1852f00b50d18718f18312e18d1051841e90ed20c00d4ef1c800f58e00640e4e31c404a1a104d1c104e00244f1e104b18514100c60a001810c00e00d913bd0d1b925826275b1ea720703c50c5c0af6a93141d8b815cd525a03382262d057b806784495b08d1040650dd1690a603c6d0b0a7709ed72cc08062c10826200ae545a306270a),
(0x43f0a6025418630183c080664eac00000,0x8c1ee6b16a4a0e6290620803b60f0418c1ee6b16a4a0e6290620803b40e807844a41b14b424e67b9a20803ac0e0478c1af7316a3a50620ca20803b0090498c1ed7316a3a126214620803b0050518c1ee6b16a4a0e6290620803b0030617306340194b061c62062461043439463c6b060c03963849041403d03538c41068470413413800913c78461412c584031818006043003803645e774068499b14a0ee629eb240f142d8d53d25822293b98a6ac900394b1050f491a6781c7606021b44133dc01ae246b8c06a5818088f6980f43030115c2080ca2be2e191af72cc08062c139e6688305b22006250c),
(0x47f0a6025418630183c000664eac00000,0x1183dcd62d4941cc520c410077c1e083183dcd62d4941cc520c41007781d00f183dcd62d4941cc520c41007741c08f1835ee62d474a0c4194410076412093183dae62d47424c428c41007640a0a3183dcd62d4941cc520c4100764060c2c18c7006a778568e30032f30538c28072868c20d3007a970c40c68760d38c78870f49f06920b08f18828c30b50d08268012e08270258f0827800c086007006c89de868dc92c22941dcc53d6481e285b1aa7a4b0445277314d59202080c35362f29041314606922f535cf598100c582062a07),
(0x799303cf0c1e60600c000c0660c0f7800,0x1183dcd62d4941cc520c410078403c33183dcd62d4941cc520c41007800303ee6c60f62d4941cc520c410077000f32c18870a78032042022258012c48052062c08a5801c02c03c00c04c05c0860070064181474322b124602250763d61510034882c3a96819008089514b0ea4b011311e3594032058b3b5091106b3882a425801900b089315218900d4b620c721520629a623c6b2ad80288298188d03160b),
(0xc070a6025418630183c080664eac00000,0x11835cf62d4849cc32144100788120931839af62d483a4c329041007880a0a3183dcd62d4941cc520c4100788060c2d08e08f38e40f48f61078f0826827103003205205a02a06a03a04202207204a01a07a01206200c087f060070070615a431dc81c441019457c5c3239e6688305b220031e03)]

set_option maxRecDepth 9999 in
private def d17_3 : Ds := [
(0x10790a6025418630183c080664eac00000,0x8c1ee6b16a4a0e6290620803ca0f0418c1ee6b16a4a0e6290620803c600c477207a463c1380114344381bc79c10c12801963428470411401563803503902101d78400d02503d8040090310060430038037b9a658a21640114a1c7811ec52cf1435302bd8a5c5076a6057314b7980e0892d60d6b845a20a1e7538c0695e238d8b0844d0416579a2e100c373cab2342d301c1121ec2ac02311a11acaf73822598116c08f7882082c6e345a20b5e5038705984101943745a42b422041c579a2b022110),
(0x1e19303cf0c1e60600c000c0660c0f7800,0xe6c60f62d4941cc520c410079003c3308b5cf5258b104c520d07007840303f08bdcd62d4941cc520c410078400f3204201206a032c28022848052c08a3806225801c02c03c00c04c05c086007006c581a419845484c50354b7c5c9610604082a8a5675240f20cc82ace4181474322b125201a96c418e428c80584498a90c20d67105484b00418188506223a4801a44161d4b400643844a7258803150b),
(0x20670a6025418630183c080664eac00000,0x23073dac5a927418a3208200f40241263073dac5a927418a3208200f382082e307b9ac5a928398a4188200f4014146307b9ac5a928398a4188200f381084e307b9ac5a928398a4188200f300380de71c820c20f00b50d18f18910e1611830ef0ed00558600458404b06f08100644318e1c900d44418d04a20e00e4074095e100340f40240c401810c00e00d303bd0b1b98a8c4e862d257b5504c187245ea1b904181462a621609ee02ccd4c42c1412740e2b229ec7b9716852680042098a30355179130410ea70d8b8980e23c4c1a1a1301a5789833b8260388f1306968441019457c5c320826200ae545a305290e),
(0x30610a6025418630183c080664eac00000,0x108bdcd62d4941cc520c41007880180ef60268270278d08e08f0803205205a02a06a04202207204a01a07a01206200c087f06007006208d4604091794227acc0836237044470c107c546011903),
(0x61f01980553018e190c3c060182095000,0x2307b9ac5a928398a4188200f7038c06307b9ac5a928398a4188200f500c1e6307b9ac5a928398a4188200f4808e060f00d5011c900550200c5621c800e4651281a91610015271e11a800856c1e516a1a406d16e00b5670c31e91eb0461ed1af00f410c00e00c0f531245b4a17288070d2f8b0225100f1a5d160829100870ba2a40d073144b805ae004083912b195e273c0c4b57152088394c15c04d780e82982b809b1028807892c8b8617014c490cd589e14814713e2440cc85c00773622298ad800ec5c46803250e),
(0x42b08a82151e032188c0001e60c055000,0x460f7358b525073148310401ec02888c60f7358b525073148310401eb024429dc21e11a21c00a80c81281480681881080480880e81c81681a80281e821fc1801c01b8d0591a9045824ba0c3bcc08ad0e7c1874b4115a1023906a801d1089d022da702226021705),
(0x59f08a82151e032188c0001e60c055000,0x460d73d8b518824950338401f004884c60d73d8b518824950338401ef04441c60e6bd8b518822a46809c01f002888c60e6bd8b518822a46809c01ef02442c60f7358b525073148310401f00180cc60f7358b525073148310401ef01403883183dcd62d4941cc520c01ed002cf806808b423843ce01089a2543c634839024e00ead4002a18004b442c2016b963881463562ce1843c22507c1b5e3d6014ac41423461883da38e28a3d028c2922963dc39e021801c01a0e070c8f8a42241c0f20dd148831634ae30d2f2408203503744c70c5654b5ea71830725eb644063a2068b9a9808a45b1e58ac6d8012c0b9b1590d003d8211c014117153867401ea0ba2920ce8039427c523204606a88f8950207300d),
(0xc8708a82151e032188c0001e60c055000,0x8c1ae7b16a310492a0670803e6091098c1cd7b16a3104548d013803e6051118c1ee6b16a4a0e6290620803e6030198c1ee6b16a4a0e6290620803e4015198c1ee6b16a4a0e6290620803e20111951451852472c7ac02501971c28478430868849c1205b47b828c38c5100906bc42868470879c82068c7107a04301180943a401100502102900d00903501d02d03903d0430038032080e0a0d16a8e8381e21ba2920482034e3744c80b20f2b923335113a00f505d14906f2c5816a41058e0c695d11a5e4310406a86e898e17362c119e082c823810153a2458d807a1a3491c5088041a0ed531c138103209ea6383063d0d1a48e2c507039447c521110406a06e898e1052f10),
(0x228901980553018e190c3c060182095000,0x460e7b58b525072988308801f504601c60f7358b525073148310401f502602c60f7358b525073148310401f400e40c084103d604808809625c25e00e80881881480c80680481c81a81281081680281e821fc1801c01852021c4f8a9037b980891495c1aa79200705714b168104c08162e3a88e13c100c589031a05),
(0x238101980553018e190c3c060182095000,0x23073dac5a928394c4184400fb82300e307b9ac5a928398a4188200fb813016307b9ac5a928398a4188200fb007206117b98d4254b398a4188200fa005225a41e81eb02404406d12e12f00740440c40a40640340240e40d40940840b40140f410fe0c00e00d07018226c4a95a44021c2e8a9037b980891495c1a8380a20b6264ad440bc4983a230288e13c100c589041a06),
(0x111908a82151e032188c0001e60c055000,0x11835cf62d462092540ce1007e4111071839af62d46208a91a027007e40910b183dcd62d4941cc520c41007e40500ef40a3012874803202a04a01a04206205305001202203a07205a06a00a07a087f060070068381c323e290890703c8374522090406a06e898e173e2b425a0830ee6c56433c1060a0b3a44a799c1884e25207002e24031807),
(0x201f08a82151e032188c0001e60c055000,0x8c1ee6b16a4a0e6290620803f0007813b87b843c2843083bc59c43858850c82071c12031022858481c7086ac78c7107a000d0110214300941183a40290055a800903501d02d03903d0430038035c4ce525a711601181aa23e254092e830ef3022b41c201894f8a1647a60b438a08b0e71014822c69705205a9e7320ae09c081904f525c12080d40dd131c2801de448583539c838209230517bd3061dc50456801290c),
(0x430501980553018e190c3c060182095000,0x808f28d70978120220968b7893802202a06203a05203201a01207206a04a04205a00a07a087f060070068380a20b6264ad07018226c4a95b9e0625ab8a904314f00356c8a069101470ba2440cc53820d431711a8817893074460001c07),
(0x280708a82151e032188c0001e60c055000,0x8c1cf6b16a4a0e530c811003f6091098c1cf6b16a4a0e530c811003f4088838c1ee6b16a4a0e6290620803f6051118c1ee6b16a4a0e6290620803f404885845ee6b16a4a0e6290620803f201119845af7316a28c29320871003d6007817207a05a823409411801501902502900d03102100901101d03902d03500503d043f830038031100d404d17286f1c42c2a0078348740c4082a2e0a1c7041e261229061904),
(0x301908a82151e032188c0001e60c055000,0x422d7b98b514614990438801fb04441c22f6b98b514613248811c01fb02442c22d7b98b514614990438801ec003c0b903d02d41dc09a08c00a81281481880681080480880e81c81681a80281e821fc1801c0190406a06e898e17a0e08b82c1c13059d2253cce0c44a402011ac91384e88014f5c462031805),
(0x4c0501980553018e190c3c060182095000,0x2117b9ac5a928398a4188200fb808e06117b9ac5a928398a4188200fa808a252d12e12f00c40540740a40340240e40d40940840b40140f410fe0c00e00de92022d0a1507244051c2e8910369608199e08b0e629c116a18b80d073144b805b1024817895074460021406),
(0xe30101980553018e190c3c060182095000,0x460f7358b525073148310401ff011c0c60f7358b525073148310401fe01144b0609015e0089423583484082ce014ac22c40d234e3842d805e0ca38c0500480da2020882d42dc00ea4e204086004802806816bd601c81081281a81e821801c0188298a88881c038446a3858b214480392b3b42f309007a567689c50a0054aced13cc1400c959da17144a224510820e78d400bc492b96321c22045632a6087b80d531114ac8a009c1499eb19144105c983c71018a70446b6220d022b0d),
(0x181f303ccf079800000030d861830f7800,0x460f6b98b41d493144120c01fd00f0cc60f7358b525073148310401fd00cc3b9b183d8b525073148310401fc00c0fc1a41c00481c81080880ca16014b1230e29601880300700b00f013017021801c01ac03625413088520c0e105514ada62bd683a98980022035872446b41d00698a18096f2980b4a8f143d84185cb4894d600411b567221cc03165020ea124c1031609),
(0x1987303ccf079800000030d861830f7800,0x2307b9ac5a928398a418820100807865cd8c1ec5a928398a41882010000661e117b9ac5a928398a4188200fe80607e0d1ee1cf00640a40440840248b18918314b00c40180380580780980b810c00e00c411b567221cc03165020ea124c1710608b5424c021101ac40e2e59cc503d8a3c50b4906972c2a14180601633144921d432016a486227318b480c52206a3a920718a480d6f03160a),
(0xc01f1501c0006198623030d061830f7800,0x1680ee08b12e1271691ec1ed0065e50cf00e40f401803805810c00e00c6402d4d0c44f484405a183891e71040b70d913bc832016f1262d704a63b9884be30018af6b80c4c50a7802e62086188a5019cd51c684bca66a5e083a2c518a7638107c52800130a),
(0x1aa18541c00078101a0c3c140060cc61b0,0x4207a448f08b40c30f60b7904047090891801202206205a04a00c01c08600700641a54c039f13b422599208b9ed28c8f629a84c6000894f4820b8b9a1025cb128c369422339608262f28c88730104c5e7001607)]

set_option maxRecDepth 9999 in
private def d17_4 : Ds := [
(0x22a18541c00050181b0c3c140060cc61b0,0x1386bc68423802968c2b02a001902102502d03d03103900901101d00601500e035043f8300380320ded431478c003011ae3bd2c429406a4412386f28c8e51c106c509001a04),
(0x2a818541c00058181a0c3c140060cc61b0,0x13833868478c2a448c02923c0155a003101903902103d02501100903501d02d00600e043f83003803104b1024ca82dc2080ad59a2e7a401125eb734a65106f434103c54c001b04),
(0xb0190541830260181b0c3c140060cc61b0,0x10e00e5c100b4cd1a616e1e604e0064e91e804f1eb1a500d5e100240440f401803810c00e00c016bcac12d4931965830e288408598a8104ef64002099b02bd205c441038cf4c54d594cb830e188808089af480ce89543238ef02591520017886a3256d7082e4bc106c56a00190a),
(0x2661050d80326018633030d001830f7800,0x3963d82423d0016b8e41e20209041c3d611e3c601881ab4200480881c81e80c80300700b021801c0188305b0e400e2868149190a133c483b01011965884835822f0a85070c804844e8a96d281e61a989435c41bdcd5412b880a6725e03b6285045059d0400e2c001b09),
(0x45418541c00078181b0c14140060cc61b0,0x20520704e04f08f1e11e31e61e800940d56d08e10f10510b0c70cc00740b40540c40e40f40240440a406408401803810fe0c00e00c41028ae6c5e93082d5a8103452f002302),
(0xc419050d80326018633030d001830f7800,0x660670062808908f58b70e40d28f40f69048f6066801202207207a03200c01c02c08600700641b4111296f484a07986a6250d718a0521ed8a58e62207588c02c42112c10410e38b0a66a5e083a2c53100288ef81961001907),
(0xc819050d80326018633030d001830f7800,0x19e2422021dc39034a3d03da0923d819a00480881c81e80c80300700b021801c01806d4bc817096a2980941db1531c5038c379da94288302d217c5cd118af6380d3c54800c8b685cc7a44c41e0b11626004a66a5e083a2c53100288ef81961001609),
(0xc921050d80326019830c30d0040c0c61b0,0x68478c32c01923c49c68c1200318183b848401d2341247b07b440c40401100902103901503d00600e04300380361e28104801c1696a81131043814220190b4c5a72bdc052ca488d0620d2e6aa2f3c0041b5e9531d18006023d2a4158e68c8d4bc107458a001e08),
(0xcc19050d80326018613030d001830f7800,0x9619e39000ca5c01c81ebd82ce092016b4a19a00300700b021801c01844d880905b1231057143070200e6281283b62a6388302d217c5cd118af6b80c4c50a180897a82512da53352f041d1628c53b1c083e2943100288ef81961001309),
(0xc0470541c00078181b0c3c140060cc61b0,0x1522da00a81691c11e38a3d6010a1c21e3863d838e3c600480881c81e803007021801c0190606a1e98a9cc20dc97822d3a14c3a2065922301507618835b8b00082f5b80d2c546089c9780ad89940191ae4b02f3a8833b1c083e294106d4bc107458a001809),
(0xc1410541c00078181b0c3c140060cc61b0,0x38640609c09e1d231a01481abc23c63d6016bd801880c81080480880300701c81e821fc1801c0188292b62e581501810e6bcea4b0841b92f01db1428647b1c069e2a4106f734084c58a001a05),
(0x10a7055180c2181c00c30cc4678a0001b0,0x5b073c7186a419c72c19868c2b83a86846bc02583803101d81802902d01503583403903df830060430038031040c434b131de9536001a1713900161cc26b86f2882c3980d745e5301857856e19041138c703d91414835c0093362550447734057c588001d08),
(0x22291541830260181a0c3c140060cc41b0,0x8c1ee6b16a4a0e6290620804040c1038041143b863c4907981b839813c1bc70413802901102d01901d02103903d00903103502501500d006043f830038031900e6a9113bd211256d038d1514837b1c069e2a4082f734114c0ca011f04),
(0x26191541830260181a0c3c140060cc61b0,0x49c6b080403102579883883c62c1384947047b803972c01d13c03503d784009011f8300600e043003803005a313cae49943239e9021b13a8417022b79550488266acaf4c60061d00814861c565300275b602620224b5c02be2b5082e7a4116c16a001c08),
(0xcc01055180c2181e00c30cc4678a0001b0,0x8a09a19c25c35e00c81080881281880e81a80681480480a81c81e803021fc1801c018828044ed2be0e1040861dd0795a208188696263bd86290411bd7000440795c88b4e60044d71d8979506031e50adc418822615e083a2d3044d3bc1074588001709),
(0xcd01055180c2181e00430cc4678a0001b0,0x450d08e30571048558f20012228e48032928508b6007af6807202a05a00c086007006b200c91be2c51500728277b5624a5403906e8a16d1058f29a2e6c001100c773e2c415862c1631442021c0e2a9211890b618a41046f5c00209dae041f12a0c063ca15b8831082c2bc10745a600170b),
(0x41f2940f0010780783320198668cc6000,0xa6002a04a05b038e40770a30728a58e30f30022012a38032f48f58f6805307007207b07806bf0600c01c0860070064181e11222b53a0d62cc93bd058802270c854194f0804e4986d229e2081e54922e51841329c3490af0106f72d02386201808a709653bc241814858a2179e0d61cc55b9098a4c0130af885aa105cf298891c407401cc68e0459401129262306f28c04520e1609cb001f0f),
(0xc01f1d00f0016606600f0c160060cf7800,0x1078c1ee6b16a498a41882010283007d4b1e500e40f4027e0da912710f18a1481ec1cd0ee004401803805810c00e00c830a9c811d2f008205358488de920c0e5250279c232012838622728640202f544e2710607a54e120e120c07125d14054208daa4bd8e200a65822c3bd10694cd0416e43e2c2002e51c487a4662ac113b1cd82064039223c50a0906053c278a5c2601ab104aa33d25019e74306d5b8602212a7adc2381ee098a46090d011512),
(0x61f23303cc1879983f000000060cf7800,0x8c1ee6b168398aa49062080410086278c1ee6b1662906a4882838040e086238c1ee6b16a4a0e62906208040c086078c1ee6b16a4a0e6290620804080119962e307b9aa4a0e6290620804060061f6047ac7b463801183002901902d03900903103d61c7a453c00e01600601e0260430038031040f62d5148dc32018a38a2b4a06403041444e9588237b16a724802980f425b171d400888e5a8697b083025070c44c50c0452c4849d811040f2297170d262b5e74c14e400830b1271216a0012a2906f4182705180c),
(0x119923303cc1879983f000000060cf7800,0x1183dcd62d4941cc520c410082810c0ec5c60f7354941cc520c41008240233203207204227005a07a022062248012052a09049f0600c01c02c03c04c086007006209011629c91ace84c4032b0ca22540398a3891e8525e089428140c10092c5bc8a70d49004c524067784407914b8b8690880b4bc70229c533da93c10e50009514837a0c1390601214c884e902160b),
(0xc01f2940f0010780783320198668cc6000,0x8c1ee6b16a4a0e6290620804160041f5300114b47180097983285bc7a4f837145a46b851851c52c0296bc50c22800600e043003803495408302d144c30114e12ca778422025cf544a4324c5535818881020c0f3ac31729020994e1a48578020129e42acce1844070c868954f0804a710c72bc630114f11d2b7042203d467446548440728af8912620c0a42c510bce3011483858272c01138642a0ca78022524c3611e5011910),
(0xab014ce0311e01e130301986680001a0,0x1183dcd62d4941cc520c41008340182b183dcd62d4941cc520c41008300016b030970130f48450d71058f60168a7861002204203206202a04a07206a03a00a01a05205a07a087f060070065300690922e129826a5618aa070460f619481348900cae518ef4048c12d4d0c5303808371de02ae2640c8f5380b2c506021d07)]

set_option maxRecDepth 9999 in
private def d17_5 : Ds := [
(0x88b014ce0311e01e130301986680001a0,0x1020f30f48970f19041068a79028350f60d70d78b2002204203206202a04a07206a03a00a01a05205a07a087f06007006a48986805e02c403299040bd477460e4a1e56188d0880a3ad313358a3008928e0f0888371de02ae2640c8f5380b2c506002007),
(0x860723303cc1879983f000000060cf7800,0x8c1ee6b1662906a4882838041e0862362e307b9aa4a0e62906208041c08607845ee6b16a4a0e6290620804140119982c63402901102d03103901903500902103d80cf8300600e01601e026043003803088608ad2e51185301aa3be2e4a1073440968e05510604ac4889d81314087353053ce418048532213a4e803483340aa60c80628e28ad281900b41c500a583025820a16751009514837a0c139067624281414003160c),
(0xc0b014ce0311e01e130301986680001a0,0x845ee6b16a4a0e628c8110041a000b57987a47a84b85100987b453c38c8147b06b86bc59001102101903101502503903501d00500d02902d03d043f830038032980348491709508b928695863bc0323ce83354e58065320817a8ee0880a3ad313358c1352b0c1513808371de02ae2640c8f5380b2c506012008),
(0x82e1203c03f07999833c30d06183000000,0x1183dcd62d4941cc520c410084810ac283c60f7358b524c520c4100844105c308bdcd62d4941cc520c410083c103c2d58c68b78870043040022461050c1806201282864076007a03203a00c01c02c0860070065300ea48a211bc228b10b1809038828618ab1c0e020ca08a82d1192209d851a08b30041430a33916602d078b04e83c013142941c8f18801101862222b28c032052a6184d28c8068829828ac280e673c2a12121101641a2072b007409cb2b0cf098a02204988ce103180f),
(0x838720f00fc0679e03f003c18000031800,0xa4c60f7358b41cc520c41008401070f08bdcd62d4941cc520c41008200033e06a07a022b7803266004204a648928c08c2826001201c00c02c03c086007006208dec5a1c72002202d2f2458870c80608258990b41c09298510914838d26289412010701146114291812f43541309c70804472d033bd8419d8209965400413ad2f2386801d0023c468952141c04314510a468395230984a20009521cf304ad394c069069828ec02150f),
(0x7870d30b0c1780783c3000601800319b0,0x83c60f7358b524c520c410084c00f0e052f40d4896804a27003ac78468718042022072d70e38a60032012a28d18650f2867800c01c02c0860070061101cc6a2274bc8302ce6645aa294c05a88e8bce35010f488cc29c241a811495a63b0c55822e220707906b53586496003146e51e0859001101e74322d4b86402d2c344aa698ab3bdc440e0020c0a315914ace4195875412b300201398d42ce97806461d4b0b4c9011d0f),
(0x1e7c330133481a7810f33d800000c6000,0x1498c1ee6b168398a41882010a00079c0a58e1cc00448900252312508d0c90085a31a50cd006403801805807810c00e00cc55822a424ed7844048c868950c3a00d190d1585c8385a629163100413a483330a8018a042962885ed191d102202634e53004a7a2215a4c50ad2f428e2018a77b5625050008808314911a4e83b4a41ac26700014894f2146c31406520e95bc2d01160e),
(0x21fc40c0cc3062c60436c08006c0f7800,0x41641c20e34e09811e24a004808c0e1d01da41400cb962dc012fc180300700b021801c0188203b9838914d190075a051525e1101441ba2c49c41025436c5c72082049c6e8b5443150d5820e8bd210092c70ca453403225e811427594ce5b41044589001809),
(0x5581ab0140c4218980730cc9e1e00c6000,0x41e307b9ac5a9262906208042a055814b801d03902902138c00939401121c03d23403531c68c019694334f8300600e01604300380320c0b3b1f16894d4c50f2ac0a8186403ce15c5ac114c049dcf8b428314293ba08788062804d7ba074844103d842c4c7184407b8a488ce6105e720ccc2c004185676414f1004129de3311d00080179d85219c3701073154262421100e321a257b0606110a0b4475b00a3906813961011910),
(0xab8f0103c0e1b661330cc186080001a0,0x46096b98a5bc8310507314021804482c2296b98a5bc64104e829802160408ac60f7358b5250731483104021800328c22f7358b524e8298641040216001a8c60f7358b52507314831040217000aaa022043c420810a10c10e1103543d629240409e0d041e3c224c206188004a4a0cc00c81885e15201e9c401280280680a80e821fc1801c0199ed610b1140604898e3062881408381c35a622228067b4451a48162c8a6a0717c0e03a00a0a571189c20a5c661de8280602bd440acc7691af59811540a301c295a0aa10dc62bc2c00d3168986788a08262d088292b0077c5c605250d),
(0x2a98f0103c0e1b661330cc106080001b0,0x8c1ee6b16a4a0e629062080432081138c1ee6b16a4a0e62906208042c001536a882838430c1bc1984100115247840191a07ac21c13c03d00901d01502500d006043f8300380319171035053a9eb229a81c5f03804c0bd2081a2e294cf0082448e2c01d21520ab10dc83a5c350961880cc788a08262d088292b0077c5c6021a08),
(0x6a18c310f0087b1e1c320c40183031800,0x108bdcd62d492986441c410086000296428f58c68a71018f0882884804270806a40851857801207a02204a02a03a00c01c087f060070068381a2616264bc835b8aa82626020ef008254b62c281436992f21d641a5c550961880414810723c716044c7a410445c7011a07),
(0x34818cc10cc099a1e1c320c1860c0001b0,0x22842807a44003206a04281823874870806201202203a05200c01c02c087f060070067401a260e240bc033bd440ad05688286152f71e00315c0809615452322dea040e5334837ace082a2868522040c72b22e001707),
(0xc0788f01c367818790c30060183031800,0x8c1ee6b16a4a0e629062080436002a98c1ee6b16a4a0e629062080434000ab6bc20440472c02581c01183c03d30c42401941411c02110c02902d00e00901601e006043f830038034880f234f140c283ac02099258bc6450022324b169d0f4ac100c582021b04),
(0xb818e3007379806780f10c066000c6000,0x2307b9ac5a928398a41882010e0010ac870024c10064481010045231450ca0e3003801809408405807410fe0c00e00cc57b0e08a601588e100c8f6962829807525f10b1620b487040717a1041804151d316906d101100c5c7011506),
(0xb818e30c4379804600c10c0660c0f7800,0x23073daa4b167418a20906010f80848e307b9ac5a928398a41882010f8082a6307b9ac5a928398a41882010f0080ae307b9ac5a928388262906010e80502e1173da9518a11b1623910010e0040ae117b9a62a5430b164408e010e0010ae1173da62a0e11b1691114010d0004ae117b9a8398a30b1645244010d0002ae1173da62a0e91b1620914010d8000ee117b9a8398a34b1645082010d8000bce320320520114800240e56100b54b00f40458a12c123009407408403805801810fe0c00e00c223c5a47c1601a06404522734ea105a4382038bd0440c01129a989c223a00d58e2f2106d120100c5c70a1906),
(0x207f83e0c077e001c0380fc7e0e1c00000,0x83883c72402103142c60461c41031c1ac01201601e02602e00a00604300380362c0f4285019d2118a2d22cac0198b4820a1202f3a5488016e7c4ec4a9008308f71d66214021b9a78856c7820a19c314a0e07314481569001508),
(0x2e0188f01c347818780f30060183031800,0x526307b9ac5a0e62906208044002e01845cf698a71a92c5882440043e004a3845ee698a33b16a4910208043e002a9845ee698a30b16a4910238043c000ab80480c31c03921411c03d03512800922448c01140430c01902102502902d00600e01601e043f830038034880f234f140c27431e55c131300a67314089e04594c06106b81d4e3a171615f0480c41c54628402838224c5e8240603906a0244669621041c08),
(0x607183e0c077e001c0380fc7e0e1c00000,0xf4640064034c710b00840c5042072013e0c0180280480580780980b810c00e00c430820f2b0915a5480418e79e2b5b00f4243011d46200a113a2768d6c782091a04153d9058c4a02621001606),
(0x7f263118c421a1804f0fc8666c000000,0x41e307b9ac5a926290620804420007f83c81c0093a872863868c01121cf833bc7b44b038c49432401971433800600e0160430038033146f4b44b09005301ae78e2912c41031ee244653844031c8e8958320d208a0a7335820808e39a257b0830a4ec320a201066045a1408a93142d73c8b18802080cf71223394412b86c31de400820230e6895c301062430a7324220808e29e2c798a602c416b923784027b0e55188e011910),
(0x2fc0500c31818a7ab31316018c0c4000,0x1050f58950838a4822023066867005a04a03a06a07207a01200c087f06007006403c4b4986171d487b02089602310074b562705e3320a0505af6444651401131ee8a0cc4354083a2f2a4ef584911c0405912e3820d8bc6459da9041d178d2723c62805710190a794101458100150b),
(0x8057c0500c31818a7ab31316018c044000,0x41c60f7358b525073144100894100af183dcd62d4941cc520c41008880005e052f59040b60043050e4802a03a01b038328c7830850904874095066867021807a22803202201200c08600700620bd043a8664808301dcb144296a145608117c026780c4409875a8220bcc7228684804179cc84948a0082f220c929d403018f2a1c15b5453014d60622438417a4ca394880082f51128198e0301e8105a5611420bd0031cb1228062b04a6bdc142801794c9609c8224615822f138e938d61245f0100c8280416bd915044f500c92c488021e13)]

set_option maxRecDepth 9999 in
private def d17_6 : Ds := [
(0x5f061c60714fab389858030c06100000,0x2307b9ac5a928398a4188201120002bca48c1ee6b16a4a0e61882011180017dac18d20520700a40b40540740c40d60820906506720a20b0044a10064e100e40f403401802810c00e00ce6025ed1c42b7082301d255a22610c012a9313a0852014e60a2143cc702dcd0c449788235200b24525184493010b890e0399690bc4d70c80521e5138616044332c044c547021c0a),
(0xc0f2e615e010fa338181800e0e6180000,0x460f7358b5250731483104022906007ad5183dcd6250731483104022800607c60f7358b525073148208c0227000a9c60f7358b5148941cc310402260002fb9e40840c00a80ea4824c1420149500cc0c80169d01c201280680300500900d011021801c01980143d6269067080a65088b438601888f0a8e559881014434b90653cc78846d5c00210403215f1339442b981045101a8411bd6071e2a3044301cc47aa2b041909),
(0x781390d68c0b98de1300c0000630001b0,0x1183dcd62d4941cc520c41008a801056728248012448b38618250032258228a0842800c04203a01c05202c04a087f06007006323da944151280e24b941330b1014cf201301c5c8011703),
(0xc381381d6380e38fc1c070000000073b80,0x6b2307b96a4a0e6290620804580c3818c1ee6b16a315241a04138045600493845ee6b1281882732ca4500452003931a819c49000d02548432802d01931c804810f8300600a01201601e02202a0430038032980d4115159de4014c742d2d0bc011a9281118e384075386462d024a0e4189e12b80218409730eb8a1274004e784d119d20410ce885e5031708),
(0x2a7e02840521826030014d5826b0360a0,0x460f639ab524c51848811c022f022a8c60f731ab524c541c83104022f0128cc60f7358b5250731483104022f00a2cc60f7358b5250731483104022d002ac85800cb90416006b0a088008b8e19c41e014b4e38a3423d414c04609625e01881a81c821801c01b98d880502a88940cd0011ed8ad4a341881c40e7914c6c00e898692388c334114404a601c56a4c17a8461c16a2440f621c46b10a11a208354e62209182243220f22a205b8681c1e45440b6980d609440a1237348c1b8114404a481ac3854573c4a8206e23d9133490419ae5b071541433348f7450c41a0a58dc0891e41c0cd52c11431447400668e286288380188745a6041a15),
(0x2a7302980521806030014d5826b0360a0,0x1182dcc6bc823150750d21008c010a9318396f6b107314821a829008c008aa31839eb634c541d4919022008c004a331835ec5b86152507310a2008c0028b3183dcd62d4941cc520c41008c0012b3183dcd62d4941cc520c41008b800ab2b70e78e48c58d60d38f68b40e10530032e20e50d21061068d11058d4005215907011801a02204205a06206a07207a086007006a43e00334911b8c8838647822a5c1464308e6be2320d866c1680455040de4345cd5a8055b0e23246e08d506988f0450c3802f1150e6ad2622e00431511b8805b866128ec40c90430cd0454b021cb518e313c8a4408f1b81133468819aa5822478d44801a67c58806220f),
(0x8a7302980521806030014d5826b0360a0,0x460f7358b5250731483104023305284c60d63dcb52461208c829c0232042a4c60d63dcb52461208c829c0231022a8c60f7358b525073148310402320128cc60f7358b5250731483104023100a2cc22f7358b4a8e82984120c0230002ac806adc41c3142d831200cac63da3443dc3943c61d019e41811a014c123c2012bca25414c08800881081681881a81c81e821801c01a0ce790111c16a20d8d3022882d432198852db104006514837adc8628d04248303d8e52004799b010dcf541c34241169903219b05bc115188a70c105c5881a0cf2022d82d4a835881a4d179148240066be2370d44801a67c58806230d),
(0x180b302980521806030014d5826b0360a0,0xf2904905085874017801202a03a04a03204205202205a06206a07207a087f060070060231a6189095a8e9782056883171cae788110c1693114860e0b7440938a002b5f10b94833c808362e1988852c7063a202a4408382f644e8229c30417169948311e08362e194474ac10645c100170b),
(0x1815302980521806030014d5826b0360a0,0x34e35021a29c29225400680c81081480e80280a81280481681881a81c81e821fc1801c019ca90b8505be200a4e08b5ec2c0450a4ec1416f880c342964831f1021468006e6c48f50d0d3020c8bc8a7c1c342411698ef834a94022e085272b410645e2001809),
(0x1827302980521806030014d5826b0360a0,0x8c1ed72d883a923090c228046c0c5418c1ee6b16a4a0e62906208046c0a5098456e635e2214c74242a1804660854972473c1386bc02969c0116a000d6882342387b400901962833c6245b83a081c11029802102d03103503903d043003803518682808e831e00b16910ce6695067020f58c9151d2f69410145c13114e1822b83108190cd82de08a8805b866128ec424ef70410145a55220d33c808b868312001b9f15a90f834ca3822e18d44801a67c58803200c),
(0x1227e02840521826030014d5826b0360a0,0x460f7358b5250731483104023703288c60f6b98b52507184861140235022a8c60f7358b525073148310402350128cc60f7358b5250731483104023400a2cc22f7358b4a8e82984120c022f002ac8d81da30c006bd400c90441a2c829238e008b50014c1c39004609625e01881a81c821801c01b9a050928890ec40cd0011ed8ad481c1e45440b69802734a72058b4b980224468a8ad025ac3854573c40539883246d790403b4a1231cb499107915102dc3711a8602268094a0206e6bd86391c0609442a1266880d61c242b969481cd28941430ea441a61c40e7908a3400e1b62c420901b94b044cd1a14f2020b8b4c83408f1b81152d446b86081a286288343010745a6051915),
(0x300be02840521826030014d5826b0360a0,0x69c12c4bc43402100902501501d02902d01103d019031035039043f83003803394500256f885ca238cd04071430a74bc4082e2e0a4472b43063a20520ce1820d8bc845186e445ac80088338608362b5114870db061a203a4ae0820d8bc42395c1041b15a5222b8208362762886430106c5c300150c),
(0x3207e02840521826030014d5826b0360a0,0x2307b98d5a9262a0e41882011c019446307b9ac5a928398a41882011c015146117b1cd5a545304623910011b811544cc16400646d1c60a61a81c71ea00348220e00a5490045c51a71c802304b12f00c40d40e410c00e00cc3511f062c114080c0b9ab394894818e095476bc404b5870a8ae78920730e5505af1018d12889305c34818e08947334ae6008911a2a2b4406b0e1215cb49cb15a45003dc16340a12471205c430e00545cb6210a1c0048b9ed3340e431471892441a0478dc08a96e0312451502334807218d58cc2520645a8117c1a63214f2020b8b86640e0052dd17908a30dc0836286288e430101c4cd031b16),
(0x7015e02840521826030014d5826b0360a0,0x460f7358b5250731483104023a03b00883183dcd62d4941cc520c02390380afc1c1219804605a1d0010a1c30a41438a38c25e004b4e00881280cb8e302014a9209629e01881a81c821801c01a40e6944a0a1870298d3102848dc81a8903016d7c4e148a0502daf8b1c0128858a4cd0258e095476bc4a035881a4ce790e54bc408ae0e08146620656b9e44818e08947334aa0206e6bd86391401b4c84b98f2186a790115c188481cc395416bc413a4107b562894e5489e18add00190a0406e5922f021e11),
(0x7205e02840521826030014d5826b0360a0,0x2307b9ac5a928398a41882011d81d0440640340858608b0821c600240940440a6011c518502c20420a0231c71c804b12f00c40d40e410c00e00c253c402831eb48d0a044c45b60f3208a88c0f72e0053588204c91b80c689444982e1a40e6944a0a1872290e19a2c6c00e6008911a2a2b520730e5505af10146620656b9e4394310256e83c4d0390c51c62490e12c4027b60b4804d3b1cb284894818e08947334a81aa002456f6986822d408be0d3186a23e0c582284189002a2f5b863310105b1ea8a106511f072c111a88343010744cd011c16),
(0x34070a6022c21624c3001010ec01c33980,0x16104b0095871e91cc0025a72081c90ae1c800c5a520300e4075eb20f00a40b40d40f7e0c01810c00e00c4172d8f40e2d03c0c389c9599a131d20811eb644a53a4103356e890226a9e040e2e6040d6214e1bca2081eb688c81b1c20b14e68d117802012d48791cd1882f1b58b545c0001c0a),
(0x61070a6022c21624c3001010ec01c33980,0x25c34e3923da31c004b0e2dc3d24183c601cbcc41e018812b5441601481681a81efc1803021801c0198905a4a3045471046c401ed8ad453a4103396d89086828e51822b4840c68d4f438c2081ac429c3794420b90c02d517b42012d48791cd1844d53c081c5cc001b09),
(0x60313060c2561186030014d5826b1021a0,0xe10368178678b38858960072d1895027001205206201a05a03a00a03207a087f06007006040c8f6adc63a807115ee5b4284812f688e32a82e480457b98d0a8e680c316204f52d481bc8d838d1024e2795d06862008a0762de549a293bdc1144ad8010a799a08920e18d46790106c5884286f2020e899a7105e5041d15a5661c00c40a2408582801691c4a600180f),
(0xf0070a6022c21624c3001010ec01c33980,0x41240619e40e3d21540de30e19839029a7c1b4a28c2dc1d628225e0d81da0168942c2096003021801c01a4c7040af5322410583681e88b941031a353d0e308416a9e040e2e624c70408f532252140b49910728e524147320115a42012d48791cd1882e4300b545ed001c09),
(0x84b610423121624c3001210ec01823180,0x8c1ee6b16a4a0e62906208047a085218c10e49c656bd8150964300478084498c1ee6b16a4a0e629062080478009230a063840442873058819003101100902503502100501500d02901902d03903d043f830038035a00f188b1205c34096f00491538857a56081e283090f52c700c5c0031904),
(0x80473060c2561186030014d5826b1021a0,0x10a3d431209c2160c23c61d029801681c81081281a80880a81481e821fc1801c01a143041af71a2449dc578a016c4041a16a041916990a1bc8d8b8d0024e5688117c02e49dc5782018b449734af0405151c645310082e2d335c83a8104c48f001609)]

set_option maxRecDepth 9999 in
private def d17_7 : Ds := [
(0xc90d610423121624c3001210ec01823180,0x8c16e635e138d253110250047c085218c16e6b1e13a1262906250047c084498c1ee6356a48ce53110208047c009238c1ee6b16a4a0e62906208047c0084b08c0a02ac4b86942bc1904103ac30c4bc03d2a050c61833c73058452400d51471c43452032832c6b80190298100430038033152f3914b8c00531d69245e1801007a963204ae1002a4186d5958240c0223c3152dc81896f00491538c549de082e2a2080352d0c285cf200a642d233bc2f59100194513396f20c0830a257054c68c10444c204210c),
(0xa00b3060c2561106030014d5826b1021a0,0x69059c6247985a062823803900902903102502102d01d01101503500503d043f83003803380ad1050f72d20388af72da1425ed01d480c523701250b9ac789473a44f2ba2d0c009009e50a9ae61d0a219c08be0d194475a410645c1680ef2382a4950010569399cc79520709af604aa39d250b8517b60049dc268201895e7289c1041b15a4a9138208362c39d2e2bc100c44d001810),
(0xc91d610423121624c3001210ec01823080,0x2301b8e94198b6a822790a011f821486301b9274198f68542590a011f821126307b98d5a923394c44082011f80248e307b9ac5a928398a41882011f80212cab0cb0af0cf12400140a4280e41430231821481a21cc1871cd1450a40ad0221611461420eb3e0d0a0cc1830c41a81e51e60e11491ea0ee14f010c00e00c8b7a06028a2673d602386589902505ac402038944240d6f004915386243d6053a21218a93bc105c544042906),
(0x600bb8001507800198cc3c140060cc61a0,0x460f7358b525073148310402420500ac60f7358b525073148310402410410ac60f7358b525073148310402400300a85409a09e11e11a05e3c43c84140de01480c80e80a81081a81c81280680281e821fc1801c0199a009cae8890f20d808b92d3a902095ab03dd1498643b1a84ba2f018455b430745e020d0f601a98b8e20996f2b92a6802233d606a62e290676b00f74528031909),
(0xa00bb8001507800198cc3c140060cc61a0,0x1183dcd62d4941cc520c410090c1402b08b52f62d4e3a0a619022009081042b08bdcd62d4941cc519022009080c02a540c58b60468278012d10d20268730478f10f2005203203a02a04206a07204a01a00a07a087f06007006821d8d1c5d0780e4431e38a60d0422959185708ea105608a5cf328a41a1ec0353171daf014e80c443304465bc0e4c5a5104ad581ee8a4c401d0a63dcd48c2233d606a62e290676b00f74528031c0b),
(0x8587c0c02c34660198f30f1f80000001b0,0x1183dcd62d4941cc520c410091812b03183dcd62d4941cc520c410091412332a4c60f7358b41cc520c410091010b0eb68032022c3806205286001204207af1847801c00c02c03c086007006079d825112340441035ea344a74906e045667960c781884a86122ce0191874394b33de03a16c08c4a20820418aa8bda741caf1048a1980f601681aa29391071bca12098600c0c3b88f3216519007299917b90c1808959e087b88302cc5641e77106c720eb2c1e003130f),
(0x9581c0c02c34660198f30f1f80000001b0,0xa4c60f7358b41cc520c410091c12b02a68c7003205206204227807af08012f18478023019009f0600c01c02c03c0860070061134112a50a818416822933cb0508276bd464950020c0c3a1d1599e740c2c79546200083bca3110266106e044cb4320510408315517b4e321dcf6156640022024c57c14769060598ac83cee01170b),
(0x601fca40160610061b0c10d061830f7800,0x460f7358b5250731483104024a03290bcc24e41e2dc38a15a00480880aa9021401481c95c01ab4a3523163981da31c003007021801c01c4a851cce4b5701040d59c7173d0681569621e7544640358a1442e4b40e50488494431040f42c911b8e3011ee1256c6844103dc43c56d18c80684498a9ee7014d20ca24302e021a20948a58c2013dc43b16d184407b46b89dc4400ad59d4271820191ea488c16b1a07206251ca4084027a0e430dab011a11),
(0x6521ca40160610061b0c10d061830f7800,0x460f7358b525073148310402490400f98b183dcd62d4941c83104024803290a5e1d22d825a31c34e39601480480880e81281681881c81a80afc1803007021801c0190607a982885c920c297360a7880208d6d7410f2002203da35c4ee210607b8498b1a120c2c6ba0a788020bc115910381c83625ca835f100c896355073e2020ded6244a0c00208cee6c10f201c0534832890c088275b51073e200044e3ac656bd04181a20a62a7b9c0434412914b180227a16430dc7021711),
(0x801fca40160610061b0c10d061830f7800,0x845ee6b16a4a0e629062080492065214b463849c3a452042800901171402102972c730834035039838015f8300600e043003803181cd62849090a32018d73e29128b0329684b9878b80868825229637014d20ca243024181ea486226b02203d072446d584407b46b89dc41040f710f15b46d039412212510dc06a06252ca40b40e40c4a39481701aa0910c28863201a11262a7b80323d491182d600227a16430dc7011810),
(0x1d218a40d4061800180c08c6658f0001b0,0xc3806a07ad18f18c30f08d08e5103904826846803207286887047850851802a01202205205a04206200c01c0860070061100a743a266ac646a9e97323000c8f6352654600104ce582088bcab400ea606222a4227b5608222638c8e32810645a5002007),
(0x1f818a40d4061800180c08c6658f0001b0,0x448e5022825801204aa70518c28540042a2827866005af08c78052b30d0846806200c01c0860070061138c804171694646a9f17301048440695cf89cc8088a0899cf441632298d015f1724227b560822263b8a01882a81106001b07),
(0x406b8a40d40618041a0c08c6658f0001a0,0x2307b9ac5a928398a418820128028056307b9ac5a928398a41882012782802e30699ea4312b3b8a418820126820156307b9ac5a928398a418820126818056307b9ac5a928398a4188201258101d5ed1e204f08d0a804d1af18512b0076040ec2021e41a11a31471a21a41691e31e102d02f02706d06f00640e44506900948500540340140d40f410c00e00ce07ada1621231240f6ace440d810890e581a689ca00b8a710d666a0016bd021acce381ed090673092e4b1e43c00a1ae27401ac48a015aa074ada8609ea88c8c53c056c4c91050b680af8b8e3229ac039f12a483031ca495ed30c8c7a8066c4a905290e),
(0x7f15c00f319e01f80f30d06183000000,0x1183dcd62d4941cc520c410093801ac3183dcd62d4941cc520c4100930015c2f50012e68d7107803a022a7805a04af40749f06828a28650640032b2865800c01c02c086007007062dc88a5ea3b44103ce81c485698a04106b11d2120c0f4a831115c7401612b62c118053998b0a848494c048c878ac4a3142941c8b18800191e95098133883018225452f2906a33c09115c1314075245108d63011462bd6e124c519d4912c240040279d0460ccd021a0f),
(0x600b8a40d40618041a0c08c6658f0001a0,0x8c1ee6b16a4a0e6290620804a80a0158c1ee6b16a4a0e6290620804a6080558c1ee6b16a4a0e6290620804a40804b8c1ee6b16a4a0e6290620804a20601511421461c8287884a08204ac7b46bc79009419400901101902503902102d02901d03101503500d00503d043f830038031918f500cd89523229ac039f12a6305b1072a8c24844b3200f744e51040f434d15b8e41b14f015b1324035192473cad60c805198d2a5ee042008),
(0xae115c00f319e01f80f30d06183000000,0x460f7358b52507314831040256006b0a0f183dcd62d4931483104025500570b9a35c00ec14004c1001280899028a19429e01481680c80300700b021801c01882079d03890cd3140941c9150963201e950a213384103cc3445a521061518b04bc40314675244b0900628528391631012a038c35c585220e06982b8b0a23140910cf1584841a9e62b830480640820f2a8c270823418b03bc8008803434b021de702d062b04d484a6011024c5470840279d0460ccd021511),
(0xa00b8a40d40618041a0c08c6658f0001a0,0x8c1ee6b16a4a0e6290620804ae0a015845a67a90c4acee28c811004a808055845ee6b16a4a0e628c811004a80601541451459461461c81c82473433c7884ac79009419400901101902503902102d02901d03101503500d00503d043f8300380303d664b02411c60299cb08d0460a305b1072a8c24962680dcb530244a80c41c70235708a14b3b98512422599007ba27288285b405799c71914d601cf89523038a9205866a8835192073cad60c805198d2a5ee03210c),
(0xd6115c00f319e01f80f10d06183000000,0x20f183dcd62d49314831040258006b0c22f7358b525073148310402560057081a804c0e00881880e8129d229e01680c81081480300700b021801c01906f045c148a0a105f043487182262900e489611a8c502507245425a5407186b8b0a4104a08a06d218e628cea48961200c50a8e822c6200c04518af5b849314684a84b090062852839163100412bce82346600820798688b4a43140248d113a880191e9509813382203483440e578c80139e581941021311),
(0x7f8ac100f618061b0c10d6618f000000,0x83c60f7358b524c520c4100964000fe06a07aa40b78d50c58f60868c7801202203200c01c02c086007006208d6d798e5200c500dca14488614c10456470c481050b69caf344032018d4962653cc50218a0c5647106153da6494400880879cb132da208d0f698e5200830b1af324a2008256ad0438cc0104af42c8719803011e1130e92b401110ef2a4cb68440290688ada620c064a825135830148e505223300532c2261dc3400a6139030914b011213),
(0x7f0ac017001f879b3c10d06183000000,0x422f7358b5250731483104025b0600fa0f183dcd62d4931483104025a0003fa1c00ca9a41000e810bd2008a9c38601cbce38209c004a143c201ebc611e00300700b021801c018c04788295b0ce20c0f52431715807306b7a844684412b8e822c660044043dc68948b19002299f1724241bdc960941880412bd0722c6600820394cf8ac8819009315f160543011ea489a133040099681948e38c80618ae53c29021a0d)]

set_option maxRecDepth 9999 in
private def d17_8 : Ds := [
(0xc01f0ac017001f879b3c10d06183000000,0x1078c1ee6b16a498a41882012e83007e307b9ac5a928398a41882012d8001fdaa00650e0ef12714800e5e91ca00240440f401803805810c00e00c830a9ee330a20082571d0458cc019006624512bd42080cb392257a08303d490c5c5608233b9e659480088087b8d1291641852e79985100411a1ee32ca4008257a0e458cc020dee4b04a0c403011e20a56c338012098e32ca378c80114cf8b921781c26ac871b022004cb40ca471c6023d491342660c80618ae53c29021212),
(0x5f015c02f0c3b0389858030c02100000,0x11835cc79cab524c820823009700980708a58740de47154d588260078c0950708a1874b4ae23d63508260078c08a471835cf62d472a4c8208230097008607183dcd62d4941cc5208230097008146f40f48d50f50d58f5905802a03a04204a87097046847902903870904104890835806205205a06ab0807207a01a00c01408600700716b1e7811662b9917b52e21cc883a0c6a1e751531105c7415634a8020806542e26511275c4c37060010c2232c044c547052307),
(0x683128414522a207b000f10438a021800,0x1183dcd62d4941cc520c41009841003b183dcd62d4941cc520c410098009843018f20931068670778f1804205a02a06201a05203a03200a04a06a01202207207a087f06007006d731e80405132a0e235667a0458a5e02a98488da72186082d2e0c4ad7204c045f0328220206b6c544390a3800cf7452b021a07),
(0x53f015c02f0c3b0389858030c02100000,0x8c1ee6b16a4a0e6290620804be00acf292307b9ac5a928398620804bc0053f0117986ac01902961c7a47b00217b40155bc69c6247b861402d33002571c01d72472c72072830431038448419800d19c1a45841ac00a0060430038037458d4bcab3a2117b4ce5912c5422d63cee22cc58322f719a83a490104032a1713288939a201c02c58861128085922928c2232c044c547022808),
(0x987128414522a207b000f10438a021800,0x8c126215037acee635411004c40e0158c1ee6b16a4a0e6290620804cc092a18c126215037acee635411004ca058618c1ee6b16a4a0e6290620804ca051618c1ee6b16a4a0e6290620804c4022532046881980b47904b45381bc6bc48433072c22472813832473c78810c03171433480c6900980296a400502501d01979c03501100903903d0430038036a9e911201638041a5e16c045300a4302035bdd14b54c7a1d01262063d20834ee2c541101035b62a21ca97820339991211268006d7c425052808),
(0x2e149044150ca0b83c0048065030341a0,0x23050d6c6bd28298e470440131834046307b9ac5a928398a41882013200e046307b9ac5a928398a418820131805064cb0cd20d1432041ee1411e21ec00140940b40d40440740540240640340a40840c40e40f410fe0c00e00d11729ec38d22832026bdc122d118314408dcb6a2237ac853412c8814e690e6825910320353c8172171031c06),
(0x3a149044150ca0b83c0048065030341a0,0x23050d6c6bd28298e470440133834046307b9ac5a928398a41882013480e0463073d6c68d28298e45082013400a306307b9ac5a928398a41882013400a186117b8e82a88c699691882013200a146307b9ac5a928398a418820133805066021ec0611e21e81461e600540740440b40940d40640340a40840c40e40f410fe0c00e00e2c7094d7850483c604ac88895866446a7902e42e0e518106a5878908e3400a7b22968c86801ea6452b061806),
(0x65949044150ca0b83c0048065030341a0,0x8c1ee6b16a4a0e6290620804f00d1058c1ee3a0aa231a65a4620804ea0d0118c1ee6b16a4a0e6290620804ea0c3018c1ee6b16a4a0e6290620804e80c0458c1cf5b1a34a0a6391420804e2088658c1ee6b16a4a0e6290620804e2060c58c1ee3a0aa231a65a4620804d4028458c1ee6b16a4a0e6290620804dc0150b8c1ee6b16a4a0e6290620804d4000e501502d61069832c31483883c42871062043043c60c63831c33440c63c43862872073001d03570850401102500500979801900d02902103103903d0430038038b1ae5894f2060889dc5829e908a2b63c302146d10a08704ef6b0b10c5885c1451b44b100ad0be0661da201d61740cc2900a1b589599c18b1017086d53e08039ea4886c390860386f6c54b4a80e221261b4ec1060c2b50089d70131c16bce85c54e0352764488340416150d7acf103c8b498456386902867418a47046f02d25644883240e79d0629142092a14),
(0x70949044150ca0b83c0048065030341a0,0x8c1ee6b16a4a0e6290620804e00d0118c1ee6b16a4a0e6290620804de0c301845ee3a0aa231a65a4620804ce038118c1cf5b1a34a0a6391420804da028c18c1ee6b16a4a0e6290620804da02861845ee3a0aa231a65a4620804c6028518c1cf5b1a34a0a6391420804d6020e18c1ee6b16a4a0e6290620804d8014198c1ee6b16a4a0e6290620804d6008e181c32c7b85047886107a07b080451879800901501d01102d02503501900d02902103103903d043f830038038b1ae5c14f2044f1812b222256194e010e9645a83188e7a8101c5a9091d04),
(0x19a1128414522a007b000f10418a021800,0xd10218330d79070950c69030408448f28140258960b20668810c78e5001a05203204200a06a04a06203a02a05a02201207207a086007006921811185ed814c40a5636961102d003b8a1888cc2b00732df14b905301c3232284adc80194d5c4a2604405a90488da74bc0c195b1510e01ac45705e73114d7898082229710614ac102c44600250b),
(0x8e149044150ca0b8380048065030341a0,0x8446a3a0ae231a65a5e11004da0d0118446a6b16e4a0e6291e11004d60c301845ee3a0aa231a65a4620804d003811845ee3a0aa231a65a4620804da01419845ee6b16a4a0e6290620804d60070950c7206287b07b873c80480883400501101502503500901d02d01900d02902103103903d043f83003803831c2545e1411ac8394f434641454e690e68259103c644ac102c586051c04),
(0x2253128414522a207b000f10438a021800,0x8c1ee6b16a4a0e6290620804fc0e0158444e6a0aa0b0e65906f4804c4092a18c1ee6b16a4a0e6290620804f80808d8c1ee6b16a4a0e6290620804f60801d8c1ee6b16a4a0e6290620804f4071418c04e6a0aa0b0e65906f4804f2059418c04e6a0aa0b0e65906f4804ee058618c1ee6b16a4a0e6290620804f2051618c1ee6b16a4a0e6290620804ee049618c1ee6b16a4a0e6290620804ec048718c1ee6b16a4a0e6290620804e602603845ee6b16a4a0e6290620804c4009878c1ee6b16a4a0e6290620804e40068319813483c29c3b06bc70810c7283a473c68880c3a07b461802972c71038471403101578c4a820823c00d33800502501d01979c03501100903903d043003803129008b8ef0c1af5301171c49834c4004ab6c52e1ad003b981808c5681c82298133c51809eb3b8aa40cc4025656c42e190c02852e8ada343a22635608194a0352243cec705cd03d0c244465280c3b50f125c17a40c195b1510e01ac45705e7310c402d21744ad1844040d6d8a8870d2a10),
(0x150b49044150ca0b83c0048065030341a0,0x460f7358b5250731483104028806882c60f71d055118d32d23104028606808c60f7358b5250731483104028606180c22a1ad8d7a50531c8e088027806128c60e7ad8d1a50531c8a104028404434c60e795071918b3352a10402830442cc60e7ad8d1a50531c8a104028304134c60e7ad8d1a50531c8a10402820412cc60f7358b5250731483104028403260c60f71d055118d32d23104028303228c60f7358b5250731483104028302360c60f7358b5250731483104028202328c60e795071918b3352a104027f01460c60f71d055118d32d23104027f01430c60f71d055118d32d23104027d01428c60e7ad8d1a50531c8a104027f01070c60f7358b5250731483104027f00470c22f7358b5250731483104026e0032cc60f7358b5250731483104027d00170c040cc3902123982da20a14c2cc20e004fc1b0809c09e31631a18e18a1961cc34c19c3d03d839e3c4012a1c21e28c31c008b1e3cc00c80681481081881c81e821801c0181e45a4c22b1c369c0612d50704af218115b98980c01430e27b4657188e53d311b600401cf5244361c805246741824714e051903695c14812351506391e1481cf5190361c86011697b4aa70da062d441182e199e9290105c5c3025ee1990a11486724e4041b17a88673d4080e2d4a4cf70c10544a4132d11),
(0x2603128414522a207b000f10438a021800,0x2114988540deb3b98d50440130820236307b9ac5a928398a418820140820076307b9ac5a928398a41882014001308611135c84a96c398241bca0130003285e41262061ed0ce0ef1e300840b40540c40340a40740640140940d40240440e40f410fe0c00e00ca60110e4c06c5a5e02a98488da75340f40931605c430c105a5c18944102d482446d390a3800cf7452b041a06),
(0x4871128414522a207b000f10438a021800,0x4229310a81bd67731aa088027a0700ac60f7358b5250731483104028701301c22f7358b5250731483104027601129c60f7358b52507314831040285003418cc09a3da3dc31005439e38404c10211225440634235239424e10434811e19a0863c601480281280e80cbce01a80880481c81e821801c01b54f4888c0c1c031009595b10b8640196d1944e485486820171d91118800956d8a5c353da0825c71458979e0060db12a8223c0081b62b5290d8004c3c5c1042509),
(0x4961128414522a207b000f10418a021800,0x42213116c188a7721aa4bc02790700ac2213116c188a7721aa4bc026504950c22f7358b52507314831040277011299480cc3dc1d62181021d019a3ca0903521043ce05420221a38411e3881d23943c641801481680681880c81280280e81081a80a80880481c81e821801c01a9ed0412e38a2c6b8026209179945301c3232284ac03588ae0bce62044040d6d8a887629a082507745e979e0060db12a94d7898082229710614ac102c446032909),
(0x5961128414522a007b000f10418a021800,0x11809cd4154161ccb20de900a2412543183dcd62d4941cc520c4100a240130e928150330618168d61f06908760f28270868838648f18b20f60b08950d48140a7004a03a710130448f20f38f68158f70e7807a0860070062028680b96f69c223822351110595803996f8a5c8535e2602088a5c9780aa6122369c2710d515a40882d003b8a1888cc6380d599f151505301c3232284ad4d021ec0c449710614ac102c44602250b),
(0x28e149044150c20b8380048065030341a0,0x8c1cf2a0e3231666a542080518088598c1cf5b1a34a0a639142080518082698c1ee3a0aa231a65a462080518064518c1ee6b16a4a0e629062080518046c18c1ee3a0aa231a65a462080514038118c1ee6b16a4a0e629062080514003a10056204306281947ac13841c1ac63472073080853460c0a840c51c2a459033c70841462c01102501d03500d02901980402103103903d04300380353807235114b0cd380c15ba2a115e30148b4452c339406a4ec8910678c0b49591220d0431c35092f0c60c43871111e1500c81b92523cea481433a0c5238240286e331e16a4418a1676020d281e45a4cc289c3481cf3a0c52284d380c22aa2e0ac6f225608162c3394921c106c506062710)]

set_option maxRecDepth 9999 in
private def d17_9 : Ds := [
(0x465149044150ca0b83c0048065030341a0,0x2111a9ac5b928398a478440141034416307b9ac5a928398a4188201480221a6307b8e82a88c6996918820147022166307b9ac5a928398a4188201470209a6307b9ac5a928398a418820146820966307b8e82a88c699691882014580e046117b9ac5a928398a41882014100542e307b9ac5a928398a418820145800e85051a60cb0c510318f0c70cd20f20318810c10f1831411c21c81cc10a18e10e00946600458a00540b40160d2070025e600640340a40840c40e40f410c00e00dca01c8d4452c30a012b1677a1b18082b415af61e220c1856a0113ac301158b38d0d8c0225a22d1b0e5201436b12b3383010585435eb3c40f22d266144e1860242d87195b108a0c3ad00895a8039ea4886c391407110930da7610c053c6d8b969025ee2a08730c4900d45410e6785ca035276448833c655a41024506082a12),
(0x46c149044150ca0b83c0048065030341a0,0x1088d4d62dc941cc523c2200a0c1a20b180d4d62dc941cc523c2200a441a023183dcd62d4941cc520c4100a58110d3183dcd62d4941cc520c4100a54110b3183dcd62d4941cc520c4100a50104d308b9eb63469414c72284100a38104b3183dcd62d4941cc520c4100a4c0702308bdcd62d4941cc520c4100a30051c3183dcd62d4941cc520c4100a48050c308bdcd62d4941cc520c4100a0c02a17183dcd62d4941cc520c4100a4402833183dcd62d4941cc520c4100a3c011c2c58f60d3882804ae10a08118668278818878658628c18860850c78c70330871040022c5002a05a00b021068012f3003201a05204206207207a086007006e500e46a22961991235eb509c382e0c7844428db1201437198f0b52e011a9330e27a91163c237144a82e0c188242bdb18316f088881b62e01106530ef6a52050ce83148e0a4c01b9458bce4481cf5190361c89039e7418a4509ca035276448833c6b290104c5860c290f),
(0x46d149044150ca0b83c0048065010341a0,0x46035358b725073148f088029906808c6035358b725073148f088029806180c60f7358b525073148310402a204534c60f7358b525073148310402a10452cc60f7358b525073148310402a00442cc60f7358b5250731483104029f04134c60f7358b5250731483104029e0412cc60f7358b5250731483104029d01c08c60f7358b5250731483104029c01430c60f7358b5250731483104029900a0cc60f7358b5250731483104029800384c60f7358b52507314831040297001d0816c1000c812a1e1960c834e2142c821829009c09e20620e0cc00699a010a1c3080d82cc0d431c1c43c811600881cb061c21ca3cc3143d831e01881ec1a021801c018a2142e07795ac4444c285c379e0e51e206a588311ca03527644883062242e07195ac8b06b404827aa043012d38e2f5392050ce83148e0a40e79d0629142501c4424c369d8a700e46a229618c44a80e1b62f3bc6b290104c5860c2c0d),
(0x64c149044150ca0b83c0048065030341a0,0x8446a6b16e4a0e6291e11005080d1058c06a3a0ae231a65a5e11005360d0118c06a6b16e4a0e6291e11005360c3018c1ee6b16a4a0e62906208054608869845cf2a0e3231666a54208052c08859845cf5b1a34a0a63914208052c08269845cf5b1a34a0a639142080520082598c1ee3a0aa231a65a46208053403811845ee6b16a4a0e6290620805080150b8c1ee3a0aa231a65a462080536014198c1ee6b16a4a0e629062080536007098c1ee6b16a4a0e629062080534003a150c0a862c41459849c23413813c31432c60c63842843c62043062843819840c79800900563c18478801102501502d81082401900d02902103103903d04300380372807235114b0c383d0b8a425232220a16c3bcad80e0f616240ad2801c486b1ea2b8204298770c414b621430a252c678100e7b58959942201437198f0b52902867418a47050073d4910d872240e7a8c81b0e478d65202098b0c9039e7418a4509ca035276448830de44ac102c5860c2b10),
(0x64d149044150ca0b83c0048065010341a0,0x2301a9ac5b928398a478440153034046301a9ac5b928398a478440152830c06307b9ac5a928398a4188201570229a61173ca838c8c599a950820151022966307b9ac5a928398a418820156822166307b9ac5a928398a4188201560209a6307b9ac5a928398a418820155820966307b9ac5a928398a41882015480e046307b9ac5a928398a41882015400a186307b9ac5a928398a418820153005066307b9ac5a928398a418820152801c26307b9ac5a928398a418820152000e85cc00b5880064680094641030a70cb10a16410c06604f14810f04e00350700850e18406c16606a18e0e21e408b00440e5830e10e51e618a1ec18f00c40f609010c00e00e220a16c3bcad8222510e076052f728f10352c4188e501a93b22441a21430a252c678240a19d06291c13114e1a5af3c4004298770c414b62c7ad022046e8240e79d06291424808a7b0e83386a700e46a229618864b80a7b6233bc6b290104c5860c2d0e),
(0x66d1490441504a0b83c0048065010341a0,0x2301a8e82b88c6996978440155034046301a9ac5b928398a478440155030c06307b8e82a88c6996918820158022166307b9ac5a928398a4188201580209a6307b9ac5a928398a418820157820966307b8e82a88c699691882015380e046307b8e82a88c6996918820155005066307b9ac5a928398a418820155001c26307b9ac5a928398a418820153800e84cf1e400440640940340f4661e910706916410c18a04d10e18d1ab16110a06418318e02a1e60a91e81c23e0d2f0271840e51661091e21c80231ec02d1ee1cf010c00e00e2c5bc222206d8444142d87795b04444c285c379e0e4808753e2643621430a252c67838860454963ced724073111153da62254070db179dca035276448830deb290104c586092d0a),
(0xa750c12050853051054c18026b0360a0,0x11831ca7ada941c8230ca100ad4182231831eb729a941c821982500ad4122131831ca7ada941c8230ca100ad010b03089dc3799a2621242856a00acc10433183dcd62d4941cc520c4100ad40a283183d8b7354941cc51902200ad00930308bce673462620ab0a54400acc084a3183dcd62d4941cc520c4100ad0063031831ca7ada941c8230ca100acc05283183d8b7354941cc51902200acc04a1308bdcd39862620ab4848a00acc02493183dcd62d4941cc520c4100acc01a23183dcd62d4941cc520c4100ac8004b3183dcd62d4941cc520c4100ac4002b2e38e40f48f60e78f38f41060f7104905105906803204a02a05202201a01205a00a06a07206204203a07a087f060070064821e68a9235ba044386f5a4ca8c06879a2a491ac8190e1b16923623821847b526546064308e6a46b8a2033288c5b5f10e2007),
(0x22750c12050853051054c18026b0360a0,0x2303b08e1a8a87992d5844015b030446303b86c228a87992b6882015b024426306394f5b528390461942015b0216063073147190a87b4265a44015b014506307b16e6a928398a32044015b012606307b9ac5a928398a41882015b00c606114382c128c77952b6906015900a506117a0ae6848762cca10d20159009426117b9a82848762cc252460159003446117b9ac5a927414c2090601590005660720d18e1c81cc1ee0ef1c71e81ec20e1cf00940a40640b40540440340240140d40e40c40840740f410fe0c00e00dd13316849ca4822036914c599f1441ec50dcd39230411c37ad865460872de73288c8c10d3998a72c710a1f06),
(0x4a750c12050853051054818026b0360a0,0x8c1ee6b16a4a0e6290620805a20d1818c1ee6b16a4a0e62906208059c085818c1ee6b16a4a0e62906208059a08519844ee1a1215bd84309456805800841d844e84b8615bd843284d2805800841b8c1ee6b16a4a0e629062080592052618c1ee6b16a4a0e62906208058c050a1845074bca6539820ac8d18057c04a618c1ec5b9aa4a0e628c8110058804a158c1ec5b9aa4a0e628c81100584049818c1ec5b9aa4a0e628c81100580048658c1ec5b9aa4a0e628c8110057e048618c1ec5b9aa4a0e628c8110057c048558c1ec5b9aa4a0e628c8110057a048158c1ec5b9aa4a0e628c81100570042658450f29d26539820916368057c032618c1ee6b16a4a0e6290620805880320b8c1ee6b16a4a0e629062080584031818c1ee6b16a4a0e629062080580030638c1ee6b16a4a0e62906208057e030618c1ee6b16a4a0e62906208057c0304b8c1ee6b16a4a0e62906208057a0300b8c1ee6b16a4a0e629062080574029418c1ec5b9aa4a0e628c8110056e025098c1ee6b16a4a0e629062080570012638c1ee6b16a4a0e62906208056e00d117a43b022841843872050c5102982a443063c41c79c7b07b862073c7306387a061c83c71c00d01101902561442883482c7147a801502902103101d03903d0430038034456d7414c390d17b10919c8e0c20640dc46a58b8c1062322b7b9a3445ab6414e38cca381a20a22b794a700562645ae540c870d8b491b13410c245a91add14b8cf2146c1420830dc46bd8b894e0585ae8898a5a00d218f05386d4016331e0a61206411835a5cd8a8e01356f885051a2c10),
(0xca750c12050853051044818026b0360a0,0x460f7358b525073148310402d0068c0c60f7358b525073148310402cf06042c60e7b501291871a92612c02cc04841c60e7b58a5a5071848611402cc042c0c60e7b501291871a92612c02c80420ec60e7b501291871a92612c02c70420ac60e7b58a5a5071848611402cb04207c60e7b58a5a5071848611402ca04205c60e7b58a5a5071848611402c804107c60e7b58a5a5071848611402c704103c60f735050918732d2312802cc02850c60f7358b525073148310402cc024c0c60f7358b525073148310402cb02432c60f7358b525073148310402ca02430c60f735050918732d2312802c80242ac60f735050918732d2312802c70240ac60f7358b525073148310402c802132c60f7358b525073148310402c702112c60e7b501291871a92612c02bc01930c60f735050918732d2312802c301911c60f735050918732d2312802bc01905c60f7358b525073148310402c5018c0c60e7b501291871a92612c02bb01830c60f735050918732d2312802bb01805c60f7358b525073148310402c301688c60f7358b525073148310402c101651c60e7b58a5a5071848611402bc014a8c60e7b58a5a5071848611402bb014a0c60f7358b525073148310402bc0128cc60f7358b525073148310402bb01284c60f735050918732d2312802b900911c60f7358b525073148310402b90068899200480680880c81281a814816a0e3d03d81963c2002b0e2883dc38a31039e00a8d439815221830224a3ce216010a1e38e2421d021421c0461d814c00eb0a3d4018b9601c81ec1a021801c01c5032320a73da68b0694402e7b4d1830cf4a08d70e2e7b08939902845ec42467238308a5ee1b0462061123d28188ce541475c4016bd051446f611013255029c02685d15b14029c2e1292d5b2264386c5a48d81c20134af8a98b3a8026adf10a0a06a9e53a18358427028ad7c44c59ca00ac4c8b5ca203311),
(0x2ca750c12050843051044818026b0360a0,0x2307b9ac5a928398a41882016b834606304304e0a8cf3a4a32356016b030216304382c128cf3a4a41ada016b02420e306394f5b528390461942016b0216063043cac12c6e3a424329a0169821056304304f2ac6e3a4262354016982102e304382f2b48c3a4461ad4016982081e3073148088cf38da92156016b014286307b16e6a928398a32044016b012606306204f5946e391464b420169812186307a0ac5886e399a44a820169812056307a0ae6848c399634a840169810896307b9ac5a928398a41882016b00c6063063d681146e39149305a016980c186307b1682886e399a92054016980c02c418c1ee6b16a4a0e62906016a80b29e306394f5b528390461942016980a506307b16e6a928398a320440169809426307b9a82848c399691894016980488e307b9ac5a928398a4188201698034440440940140340640e40f40240c4055881c71ec1851e110a0cd00a5e21c500b4cb02f10700d58100754418d1cc1e706a1c200850b0a91e810e3e0d0d1210821870c51cb1a31ea1a61a81ac1ee1cf010c00e00e2863866391ed832261b92d7a0b009ca0889af62d5173d8449cc81422f62123391c18452f70d8231030891e940c4672a038bd09628c40c0ea682225bd050ace2045454382d3a8408b42879571321c362d246c0470822b539ed29d400b56f8890514370e),
(0x2d8150c12050853051054c18026b0360a0,0x460f7358b525073148310402df06900c60f7358b525073148310402de068c0c60c729eb6a507208c328402da0610ac60c729eb6a4e8110a130c02d906088c60c729eb6a507208c328402d906042c60c7adca6a5072086609402da04905c60c7adca6a4e81102519802d904884c60c7adca6a5072086609402d904841c227611c3515e8498226ac02cd0430cc227799092a98e1902d12c02c90430ac227425e62a9cc20d6268402c904305c22770d845150f3256d10402cd04303c60c729eb6a4e8110a130c02d40410cc60c729eb6a507208c328402d404103c60f7358b525073148310402da02930c60f7358b524e82984120c02d9028a0c60f7358b525073148310402d902850c2283a5e5329cc1056468c02c902530c22e38d8a215e80b44959802cd02528c22c391ca1950f589a60a402cd02512c22f399054a9cc5b44408c02c90250ac60f62dcd524e82982219002d402128c60f62dcd525073146408802d402112c228794e93298e0886d22c02c901930c22e628e3215e80b52232c02cd01924c22c728e41950f588cd48402cd01911c22f414e64a9cc5b48218402c901905c228619ed38dc222d4909402710112cc22c419e768c4e2a42b510027101113c60f7358b524e82984120c02d400924c60f7358b525073148310402d400911c2287b58638dc222d2a28402710052cc22c79d0668c4e2a561228027100513c22f61d0d30dc25048959402710032cc22f4358730c4e0a8ab490027100313c60f7358b524e82984120c02d20012cc60f7358b525073148310402d200113bd431a39615a19a3103d03ce3d22181de3121dc3d830e1d821c3dc21e39238e39031e39831c39e00480c81480a80680881680281281a81081880e81c81e821801c01c5e418a080a9c98b886141055bd2c884a381ccd7a62f088693914c8458509a071b5c9680c51b1c15a1304b84c2902f3460979183119c18c5c62160812d89825c6790a360a304b8af1182c245307118610de58a60c2bc26138715010f5b862610e059d027308d2bd20715e2305843b8a01192782d8461401324f06b8704bdc3608c40c58600ca9441ae0a40e33c851b048718042a5105b0504b1c1798451c5e3010294414c13c8018928829c1252c19),
(0x318150c12050853051054c18026b0360a0,0x460f734e6189882ad2122802db06900c60f7358b524e82984120c02db06088c60f7358b525073148310402db06042c227799092a98e1902d12c02b50420ac227799c3689884902552c02b50410cc227799c36890c2254b09402b504103c22f399054a9cc5b44408c02b50240ac22f3998b205c82b44950c02b502128c22f399cd1890c595440a402b502112c60f7358b525073148310402d80110ac22f734e6189882ad2122802b400924c22f734e61890c5948a48402b400911c22f73505090ec5984a48c02b400688c22f735050918732d2312802b400642c22f735050918732d2312802b60060ac22f7358b524e82984120c02b60012cc22f7358b525073148310402b600113c22f7358b524e82984120c02b4000acc22f7358b525073148310402b400053bc23c43c63c838a38c3d23d439621c21e38e39039831c31e3ce3d03d841c41e01481280c80a81680880680480281a81c81881080e81e821fc1801c019c0f131242a9c1481a54182e10d80604e97b5c518a30484832a8467c6044a84608d6f8c04a48563215f18248510d660ba3022562194ca745c45a608299e28bd231418a0b8918092b204c553a2f510224246783a255a4c72099013280d)]

set_option maxRecDepth 9999 in
private def d17_10 : Ds := [
(0xd18150c12050853051054c18026b0360a0,0x8c0e84b0826bdc33282b2805c00d201106307b9ac5a928398a41805c20d181845074b0446b9e50acca1805bc0c2158c0e84bcc5531c32342b1005c00c1118c0e84bcc5539841ac4d0805c00c0858450c11d246b9e5099635005bc0920b8c0ef32125531c3205a25805c0091098c0ef3212553984189616805c009083844ec2386a2bd093044d5805a208619844ef32125531c3205a25805a208615844e84bcc5539841ac4d0805a20860b844ee1b08a2a1e64ada20805a2086078c18f5b94d4a0e410cc12805c0085818450e0bcad21d824ad461805bc085198450e0bcad230e91186b5005bc08487844ec221226bdc3305455805a20841d844e84b0826bdc33282b2805a20841b844ec221226b9e6195615005a2084178c0ec221226b9e6195615005b808415844e84b0826b9e61acaa0805a20840f8c0e84b0826b9e61acaa0805b80840b844ef3386d13109204aa5805a20821d844ee1bccd131092142b5005a20821b8c0ee1bccd131092142b5005b808219844ef3386d121844a9612805a208217844ee1bccd121844ad450805a20820f8c0ee1b08a2a1e64ada20805b8082078458811c896b9eb518a30805bc052618c1e829cc9531cd58c241005c0051418c1e829cc95398b690430805c0050a1845074bca6539820ac8d1805a204a61845c71b1442bd016892b3005a204a5184587239432a1eb134c14805a204a25845e7320a95398b688811805a204a158c1ec5b9aa4a0e628c811005c004981845e82b9a121d8b328434805bc04951845e82b9a1230e658d2a1005bc048a5845074b0446bdc12a86b3005a204871845074b0446b9e50acca1805a2048658c1074b0446b9e50acca1805b80486184587220496bdca584653005a20485584587220496b9eb514c11805a2048358c1e7320a95398b688811805b8048158458723d660b9025152d1805a2042718458723d660a1ca134654805a204265845e7331640b9056892a1805a2042558c1e7331640b9056892a1805b804251845e7339a31218b2a8814805a2042358c1e7339a31218b2a8814805b8042258450f29d26531c110da45805a203261845cc51c642bd016a4465805a2032498458e51c832a1eb119a90805a203223845e829cc95398b690430805a20320b8c1ee6b16a4a0e6290620805c003181845ee6a0a121d8b309491805bc03149845ee6a0a1230e65a4625005bc030a38450c11d246bdc128d465805a2030698450c11d246b9e5099635005a2030638c10c11d246b9e5099635005b8030618458811c896bdca58c262805a20304b8458811c896b9eb518a30805a20302b8c1e829cc95398b690430805b80300b845ee6b16a4a0e6290620805bc02d818450e0b04a31de54ada41805a202d418458e5204131deb215a91805a202d11845881394131deb234a34805a202d098450c1382a33ce928c8d5805a202ca1845cc5202233ce36a4855805a202c85845c80b14233ce36912b2805a202c838450f2b82d21d824a9633005a2029518450e0bcad21d824ad461805a2029498c10e0b04a31de54ada41805b8029418450f2b82d230e910cca5805a2028a58450e0bcad230e91186b5005a2028a38c10e0bcad230e91186b5005b8028a18c1074bca6539820ac8d1805ba028618458813d6519dca234264805a202549845e82b9a121d8b328434805a2025198c1e82b9a121d8b328434805b8025098458813d651b8e45192d0805a2024a3845e82b1621b8e66912a0805a2024878c1e82b1621b8e66912a0805b8024838c0e84bcc5539841ac4d0805ba0240b8458e53d6d49d02214261805a2021598458e53d6d4a0e4118650805a2020a7845cf69c6613101524a45805a201269845cf69c661218a091692805a201263845ec59cc40b9056a4435005a20124b8c1ec59cc40b9056a4435005b801249845ee69cc31218b291490805a20122b8c1ee69cc31218b291490805b801223845cf6a02521d8a189693005a200d51845ee6a0a121d8b309491805a200d198c1ee6a0a121d8b309491805b800d11845cf6a025230e3524c25805a200ca5845ec5a0a21b8e66a4815005a200c878c1ec5a0a21b8e66a4815005b800c858c0ef3212553984189616805ba00c158458f5b94d49d02204a33005a2009598458f5b94d4a0e410cc12805a2008a7845ee6b16a49d05308241805a200559845ee6b16a4a0e6290620805a2004a78c1ee6b16a49d05308241805ba002598c1ee6b16a4a0e6290620805ba002278c1ee6b16a49d05308241805b8001598c1ee6b16a4a0e6290620805b8000a73846043887887903a84283ac40c7a842c3b460c4106344187a439461862443461478478c70871071471872472c01502901900900d01102d00502503503102101d03903d043003803400ee6ade6628a9038af1182c21d8071d25405e61380c3a4a813cc13810e6ade5628cf038e91202c215807212638de52380c424c723ca3481c6790a36090f0390921c6c1180c718e84b4af5880f728e9590283810f5a9827348e021eb23047329e043944608e35b80862ccf29c8d01d0a63d616b86101ded6086a2a00c78ce84b42e501ea0a06261c8d6a3014)]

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
private theorem g17_1 : ∀ p ∈ mp d17_8 ++ (mp d17_9 ++ (mp d17_10)), StV 5 [(11, 2286572151)] 17 T18 p :=
  stV_append (batP (w := 124) (by decide) d17_8 (by decide +kernel))
    (stV_append (batP (w := 124) (by decide) d17_9 (by decide +kernel))
    (batP (w := 124) (by decide) d17_10 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e17 : (mp d17_0 ++ (mp d17_1 ++ (mp d17_2 ++ (mp d17_3 ++ (mp d17_4 ++ (mp d17_5 ++ (mp d17_6 ++ (mp d17_7)))))))) ++ ((mp d17_8 ++ (mp d17_9 ++ (mp d17_10)))) = ((T17.drop 172).drop 624) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f17 : ∀ p ∈ ((T17.drop 172).drop 624), StQ 17 2286572151 T18 p := fun p hp => (stQ (by decide)).mpr ((e17 ▸ (stV_append g17_0 g17_1)) p hp)

set_option maxRecDepth 9999 in
private def d18_0 : Ds := [
(0x5f81207fc00003f7e001f83f0fc7e7efc00000,0x1a0f0028038048059e900f40780880980a80b810c11c00e00cc5234628864f0256a60110749e7001102),
(0x1ff01ff03fc0ff07f87f8ff3fdfe000000000,0x4a307b9ac5a928398a41882000003f8040f40980a80b80c80d80e807806805804803802801a00c00c10c11d8a5b5f00242e8b9ed881904c96a011202),
(0xf0017f811f0003f01f81f83f0fc7e7efc00000,0x1402400c01c02c03c04404c05406406c08608ff0600710641c0af14412098823400f896411ad49431b2045c7001003),
(0x87817f81f00003f01f81f83f0fc7e7efc00000,0xc01c01402402d15803c04404c07a05c06406c08608e007106a41d2c5c9cf680c32c40180a4f22547431a093d6e001103),
(0x8f817f81e00003f01f81f83f0fc7e7efc00000,0xa00600e0128b001e02202602a03d03203604304700388330cb10060293c82216007c4720992a5a1a07ba4762d2d5010e7c987001004),
(0x807f607fc000fc07e001f83f0fc7e7efc00000,0x1200600a01601e02202602a02e8b403d036043047003883525877822182d061b4402b9f20910a582297b5903ad4c881103c9e9001004),
(0x80ff40ff8001f8003f83f87f1fcfefe0000000,0x4404c05405c06403402c02401c01400d07807b00600608608ef424106858252dab6400a8be484948338826049ee001103),
(0xf001307f00fc03f3e03e003f0fc7e7efc00000,0x3501e02202602a03203a043047f83003883215a6105919006111460648d1690c410c058b2416a9677c52093910000c04),
(0xf801383f007c01f1f01f03e007c3e3e7df0000,0x5201402407a03403c04404c05c06407408608e007106c5b4032bc4e9112a740c77c64042548801d13c8cf000f03),
(0xf00180ff1e0007f03f83f87f1fcfefe0000000,0x1101301501901b021823fc1801c4184e5100927c4c30988300a4589de228c877c4d20816a441ae4ca2062d504b1b10490e000a05),
(0xf801c07f0f003c001f81f83f0fc7e7efc00000,0x301a81e80f01101301701901d021823801c419023139f1048c5118af20e407442c6ac1053d0e925098298b882476a930620f20362b000d05),
(0xfc011c3f007c01f00f8f01e07803e3e7df0000,0x3d00600a00e01201a01e02202a02e03603a0430470038837b9a0825875490520d620c94c88109838e6901f16a0e9801d16c8cf001004),
(0x9f81207fc00003f7e001f83f0fc7e7efc00000,0xc01401c02402c07a03c04404c05405c08608e00700604bcea60dc142c8530c028be4d0a56a60110749e7000f03),
(0x8f0180ffe00007f03f83f87f1fcfefe0000000,0xc01c01402402c03516004404c05407a06406c08608e007106329a2011c327912a5820e7b51262d484b60093d8e001103),
(0x9f0180ffc00007f03f83f87f1fcfefe0000000,0xe00601201601a8b402202602a02e03603d043047003883194d1008e193c85308e47c4720818a4adae7c24042d4e601307c9a8001004),
(0x7f0140ff81fc00003f83f87f1fcfefe0000000,0x180280380480580680880980a80b80c80e410c11c00e20ca62440238e4e0a96c6a010749e9001002),
(0xfe0101ff03fc0ff07f87f8ff3fdfe000000000,0x840180280380480580680780980a80b80c80d80e810c11c00e20c61281071193121cc540c1114824001202),
(0xff0180ff000007f03f83f87f1fcfefe0000000,0x180280380480580680880980a80b80c80da00c0f400c10c11c8531c028be411b56c73d5004928001102),
(0x41c18e016381f0000f80f81f07c3e3e7df0000,0xf40180280380480980a80c810c11fe0c00e00ca41c4028064e7b56a4a0f134980000d02),
(0x66019e01838001f67000f81f07c3e3e7df0000,0x180280380480f40680780980b810c11fe0c00e20c652400188a4f69d885a5d1548c0000e02),
(0x9f81807fc00003f7e001f83f0fc7e7efc00000,0xc01401c02402c07a03c04404c05405c08608e0070065234c11c5f210127439ea82dac0256c8010a749e7000f03),
(0x3e01a1c19c0081f00f87001f07c3e3e7df0000,0x2a06200c01401c02403403c07a04c05408608e00700695a9a7431c0918e86814b7b8d249464880507c981000f03),
(0x1f80007810f0203f01f81f83f0fc7e7efc00000,0x2804805a0b00780880981140b80c80d80fc10c00de0c2611650890037a50a71c125b62c5b58e3824882923298307c440910e84a96d8b240731ae5a54f3c248000f06),
(0x1e000007f00fefc07e001f83f0fc7e7efc00000,0xc01401c02402c03c04404c05405d06808a06c07e086006f065311b11383200ce9431f002a2d5b128541e0944eb001103),
(0x1f0000f811f0203f01f81f83f0fc7e7efc00000,0x600a00e01201683001e02202602a04503203603f043003783194c41060093e24316000c84f88d2a5a1a08ba4762d2d5010e8c987001104)]

set_option maxRecDepth 9999 in
private def d18_1 : Ds := [
(0x1c0003f0001fe07f83f83f87f1fcfefe0000000,0x4404c05405c06403402c02401c01400cf8008ae0600607607e84c54d58de2031ac5a928945ee014861840714a30001103),
(0x407f3f81e0007c001f81f83f0fc7e7efc00000,0x1078f1800c01401c02402c03c04404c05406408608e00700693bc1150d8142cc580c222024f7292b6a0113c9ec001003),
(0x807f3f81e0007c001f81f83f0fc7e7efc00000,0x3d00600a00e01201601e02202602a0320430470038031046f74006414820b865201ec340662142080a4e7a56d51c117c988000f04),
(0x8f81407fe0007c001f81f83f0fc7e7efc00000,0x900700500300b01ec5800f011013015019021823801c419d2804161509ec188860162f9382b541af3b0124a12b5400c7b6474292b6a0103c9ec001005),
(0x8f81807fe0007c001f81f83f0fc7e7efc00000,0xc01401c02402c07a03c04404c05406408608e007106431461145f27012b6a8e083e4c4216a800e96c9ec000f03),
(0x6073181d80080f0078981f03c0181e3cf7800,0x1803809405807810c11fe0c00e00c821b20a7c8015844f830895480320c4f5020c92c24089406417278cc76a0a08be4e494ce880f04492d000a06),
(0x67c1183ff00001f00f9f03e007c3e3e7df0000,0x83c8bc78479801a01e02202601200e00a00602e0360430470038034a0d069dee901473200e4bda18290a4c00771a4d78cac880447c961001204),
(0x87c1183ff00001f00f9f03e007c3e3e7df0000,0x600a00e01203d8b401a01e02202602e0360430470038832916300a4f8b028399cf5352b80128829ae7824732149800ee349af001004),
(0x407f3f81f0003c001f81f83f0fc7e7efc00000,0x1078f1800c01401c02402c03c04404c05c06408608e00700611804473e07314c580c222024f7290969c11649eb001003),
(0x807f3f81f0003c001f81f83f0fc7e7efc00000,0x600a00e01201601e02202602e032043047003803089c32c00f610c93a90c8824f5b4230088e7c0e6298b018444049ee000e04),
(0x8781407ff0003c001f81f83f0fc7e7efc00000,0xc01c02402c07203c04404c07a05c06408608e0071064288c01c5f2705484b4e08324f5a92d800ec7c968000f03),
(0x87c1803ff00001f00f9f03e007c3e3e7df0000,0x83003d03100600a00e0128b401a01e02202602e036043047003803104a08ac6e791821948c5bc32044a3610408be4b0a50e51c107c9a6001204),
(0xe007e0613c003c06060780f003c1e1e3cf7800,0x10f00d40e5e31e700f40180380580780980b810c11c00e00c415b88393d900118b800521c5c131ca86824a8bd2410c100bd8e92c6b641c148a2021d498b4cb440052994801e2f925a123043741f2580c7520058be496904c180307c96e00100a),
(0x30c1903fd8001e000fbc001f07c3e3e7df0000,0x3d0007003005009011015021823fc1801c4198e84b56f8480a21471005c2931e30944c045f271168824e68824a6a92b801b134907000c05),
(0x801f81e13c0133366601983333198060cc6000,0x1cf0045891ee00240f40180380580780980b810c11c00e00cc578041428f26a1c702d851be246396820e20940e801dec214665b8400bd4619489691c3031613be083154d1062f4c803201ec385c25a0836380783e4b405aa118b07c92000100a),
(0xa819e0610f00b0c580261b3000c0678f0319b0,0x20314804f1ec10d1a700f40640180380580780d409810c11c00e00d6d7c9c11a080100af60cc2485a403dae1996c110a33118503d526a40d7b96131ca3110a61b00d549e9018af50dc46a5805b5e808dc4388e2439618b6500308a194d07c92000120a),
(0xae01f80103c01330199660cc0cd98060cc61b0,0x78832c43423c31c78c59469c02d03503d00600e01601e0430470038035812f3094c6942a734ef0488858c8850e477440d835cf0114c3ae4302d8f325a17144d73c041b0eb929cd03d03611675300b7992e0b4a22984c4862094168391c354412834c1124ac8025158c88535d07c8e000130c),
(0x4e01780183c00030e191e03c30c781830319b0,0x2ce40e01ea0a01080700b01680f00301c821823fc1801c0198855446e901b041c0e130a9305620b10b4c41279c851b606049ca89d014c44b90190001005),
(0x603f1fc1f8001e00f000f81f07c3e3e7df0000,0x83c7848bc79800600a00e01201a01e02202a02e03604304700380318485709f0901a208c0473da6814642c00170a4d79d28600d15c9ea001204),
(0x83c1603ff8001e00f000f81f07c3e3e7df0000,0x6200c01401c07b15007203403c04405405c06c08608e0071064138600c5f2695093c1467ae406250b800cc7c947001103),
(0x4f013b01b60107000793807003c1e1e3cf7800,0x35e01e812c1c01680300500700b00d011021823801c01b50901d4c2ae46398af4024d8a54a4a0076acce9158b700644891209cc5545e9901b0314ea0360993d0d3992f2c948880432398180251590626383104a0b000f09),
(0x1c314cc159e11984038f01806000e0e1c73b80,0x12f20d1611aa20416d00740180280480680880b40a810c11c00e00c0a5b84138ccd600e62a12a6adc40296e130e1310631382b5458f900620ba0f0494c890a969cd05c900001206),
(0x1f01730176604781038038071e0c0c01c73b80,0x22412122d1240a800c401802804806809408810c11c00e00c2270c0a8a24f4a00923581289cb4a00d5b1c50a88118949441cf900627a9c182651010e66c0ac90171001006),
(0x17814d817b0183808380390701c7070e073b80,0xcf20d10d00a401802808404805807810c11c00e00c4178123220b0708614a0f003e4e3a00910543635cb5340c32087914074242e50d8b12441181d0449e710d213a2007c9c6291ab045907a8627b9218a250034c55b09154a00000e0a)]

set_option maxRecDepth 9999 in
private def d18_2 : Ds := [
(0x3e0159813f0033807c01c03801c0e0e1c73b80,0xe7904910807b13800c01406202402c03c04c05c08608e007006c581c16a04748dcc580623b5120a0ea0192c2ae441882e83d925b62c581a17246a388c5245477ca00405a3138105c9ec001107),
(0x2e17801cf00013016069b2c04c065830361b0,0x4a307b9ac5a928398a41882000080142e2a00f40940d40740e401803810c11fe0c00e00dca330e92346091da828172125c12286e326408c181289005c1b279dcc5112088e4d31507101b05c9216106e3022993d45104eb041127b5493100e832471ad0d11c112c9c1010d0a),
(0x71e10e1ffc0000f0078078f03c1e01e3cf7800,0x45e3920030050072d800b00d00f01301501901b021823801c01a54b90c4c8b40429cc0835ec0a1ca4ac111b08d0884488d497824159d0e800cd7c985001105),
(0x701e701fe03e7003803800f03c1e01e3cf7800,0x23283dcd62d4941cc520c41000080e03e02205a07200c01401c02c03403c04c05406406c07e086006f0663a0ae6c590049cd60041390c5188612254e9340b394c84c5b0601e7320ac03dd08b5ac700e821852284831240d5b98a011107),
(0x5f013f01be0107000783807003c1e1e3cf7800,0x1cd9460f62d4941cc520c410000c0be03030052c10d7806307000c01401c02c03404404c05c08608e00700605b989409a30a90a480c7715926a5486b9870164b0396c089444a069401a5530cb71cc76952a8a1f200c8174600931e2011207),
(0x1e01861f33c153356600180c0c180060cc6000,0x4a307b9ac5a928398a4188200020002acc910a10b1830cc0c70c100240444508700380b40180c40580780940a410c11fe0c00e20dc32214089e4f63c2222411549a3011802),
(0x7e007e01fc0200f0078078f03c1e01e3cf7800,0x46507b9ac5a928398a41882000281f80651735494418b398af20c410000c0ec4328b9b062d494106209cc578000603e0304502d03900600a00e01601a01e02602a03203603f0430037836b0055a8e93382a5a4041b04d905cc68107499522a0a73340f6422e7018d299675250a5a4020b48e60c441854b7a632020c72b5cf0464c031108),
(0x121c0d800407c3e078000fc1f87c3e3e7df0000,0x41231c00300500700900d00f013017819801ac180228b46a72604188850ba00936274254b60250798020b62e814c3214622002e6ca30000d05),
(0x13000007e60ff83fbe03e003f0fc7e7efc00000,0x3c04404c05406402c02401c01400ce0600607607e3308a1011928b5283c56e028307ad4f4a0ee04a30000e03),
(0x807f307fe00003f3e03e003f0fc7e7efc00000,0xc01401c02402c07a03c04404c05406408608e0071066291af13032181285822e531f03a56a88110749e7000f03),
(0x1f000007e00fe03fbe03e003f0fc7e7efc00000,0x2280300500700900b00f01101301501901d81f801b8190401b59131ca10082c20ce6444a6291b1130321806611420232516a9275b9e094608000f05),
(0x59815701b6010302c601e2030f08606f0319b0,0xc81ac0ef22908e10520b14f1c100e5c3008401803805810c11c00e00c64424e032caf718a493e0b6a0713b1c01056d449495a0062386c914e26854c839f200d2433971016487010b530811a4e84acae0486661168038c3391854b44f3855064a20089ea3b62c940020b4e0541d27b0c41ad25822510188548071449eb00130e),
(0x516154c1a78100c2f020621363026064c361b0,0x44e41234610c3582dc3963822de186018b1231a00c81c803007021823801c019cc95810e1c984601c51050d32540730e83056a2a58a700453b4d20c22f6ac8248643300ee2214b60d2b224f0199e0444c04388929d835844d2c5e0931506882a83d9201623224e85c4d2800a16880a83a4f62504598f07486000150d),
(0x52615419a0f10c021e2603033c198060c319b0,0x1118b71008e08d3807af58c6902800c01c02c03c08608e0070063219602b8f2620653010472d9239060594ce42987638092195208ca020dc8328ac3aca7582082346679d0b810b193c66089aa83d920262c0394908da42884a685208ba4f62ca830c90748e000110b),
(0x4a815181803d030261a19a0c3cd661830c6000,0x14e18f0e12010cd00440640240f40e407401803805810c11fe0c00e00c22580c519dd040d4c6c889801d10804e32067215641b589545d2800412a206048eb888c15c4a790110001306),
(0x140e0bc00803d980007c07df07c01e1e3cf7800,0x8ab70b78e50d5000c01401c02c03404405406606e006c0601062e53c8958c20728822acd0194ef3250c849a00904302a0b93a20089d15c0851a84458c2054251724e64359078245001007),
(0x51314c31b0610601cc1b01e001c0e0e1c73b80,0x371061048768e09158e4887807200c01402403408608e007006733d49448918018b70043234b20810521cce7b12a581cc088ad2286268c107accc885492a0c773e4401cc84b5e48a81051cc9292287c8074bd0a340b2880416b2300496f1886d58031749ec00110b),
(0x13800003e707fc1f9f01f03e007c3e3e7df0000,0x600a00e01204501a01e02202602e03270300303b03f10c206922c39563230a202e3268506381c98296f8a12a700cf3ca11000f04),
(0x803f383ff00001f1f01f03e007c3e3e7df0000,0xc01401c02407a03403c04404c05c06408608e00710642ac60135f260507339ea8a57002149800f1349cf000f03),
(0x42875807ac0d03026187830c3c1601830c61b0,0x23c2388ac5048b070c0391141288a03348a872000900600e0160430470038034a9c30824d2098e0316910ce4504a679d68906110044e0216a2b247315eb41e216c000105c65a8ec2a0c55a041881f2398e80bcb200a0b20dac844124bd4643d672c452801446a46c83a51014c740170149e100150c),
(0x1f800003e007e01f9f01f03e007c3e3e7df0000,0x600a00e01201a01e02202602e03203b03f00370308062214eb345b031c0f52d0c72465610206c64b121464bce09460e000e04),
(0x20590f01946126048824386001c0ef01c33980,0x1138f61028d3807203204a06a05a02205200c08608ff06007006d78e00148e6404a902d8a245c63846d12012741eb514e96918b898073308a041327950113d608b64e190ac728105c8e93a98901a2593c892a96c045d2390485846d8bdd201cc42a8104c9ac00110b)]

set_option maxRecDepth 9999 in
private def d18_3 : Ds := [
(0x55814b818f01038660083a070e0700e1c73b80,0x19a29a01ac5601eb1e4187c180300500900b00f021823801c019c0b625065148e4a9c010d0d3c8290394111da858c4d18221511307810c5a8e54988e10daa0820e93d262bd8b248f0880416a6030494f8acc42b0113c9e8001109),
(0x3e00e600238041f00f80f8e007e3f3e7df0000,0x83081853c00600a00e01201a01e02702b00348308a001c56f610a6438ea602516a420808ab8bcc320c452060f5ca20000d04),
(0x70c0bc00078078000fc0fc1f07c3e3e7df0000,0x2060106081af00680480380280180880a80cc0dc00d80c020c1e3310ee89cc8549206ae0c0805170e05411ea5a12c6825131c20888b07b944194821860f049d1000f06),
(0x121c09e00838101f78000fc1f87c3e3e7df0000,0x1911e918f00180280380480680780980bc0cc00d60c821be0189640694626802f84a2431d0c03a4a5c1283b8cc582504a8201362483cc5188851bc30049b1000e06),
(0x61e0f8000f0000f807c1f83f0fc7e1e3c00000,0x7b16068102808ae2800c01401c02c03c04c05c06e076006d061101f01b0cb894400c0668952f2180583c67220226254d02e47745074240d615707288228c01346507a1ae3b1464964b001107),
(0x7800607fc0fe3c01e001f83f0fc7e7efc00000,0x1e02202602e01601200e00a00603678300303f04341d3163c0a12e00105d12b48b30c661142023a516a55061d0f04a2b000e04),
(0x807f607ff0003c01e001f83f0fc7e7efc00000,0x1168f4000c01401c02402c03c04404c05c06c08608e00710620806673da721465310407064d7a149880f0649eb001003),
(0x1f800007f00fe3c01e001f83f0fc7e7efc00000,0x41a022c4e00c80300500700900b00f01101301701b01f821801bc18c22034d12a48e190a6105c093620105d12b48b30d8f82d4971db240cc22840474a2d001205),
(0x28b02e13301b00069809b130b0105820361a0,0x3a842c8304243388b002902100501503103903d00d01901d025043047f830038031012f3954e6a02b60cd069e20910a25212189e4f0006669c8f5a5cc095270094e93d020a9e74c0b24004129d2a7024f4186c490077c96d001608),
(0x30b02e13301b00069809b130b0105030361a0,0x3ac01503102103900d03d01d019025043047f8300380341c0a715326082b60e062223203501139278164a018647b00e4c96d199af5812e930822bd4104512724a14a1e23ba4a02d8688c878480d000f08),
(0x50b02e13301b00069809b130a0185030361a0,0x28e1d441845801281080a80e80c81c81480681e821823fc1801c0190c07b1ae88d691816e6990f0b08201dca0a1eb4954113ce98164802d83818888c80d388ae52221924012a4e0129d27a18d3446b4c2402044e79cb04c900001209),
(0x7c00cf00203c00f0c783800f83ee0e03cf7800,0x25c2d8022c4a2d000300500700b00d011015817801a8194ef32d40945ae00a214260c28c8410d910c132020c72b56a83c1270c444400964a21000f05),
(0x861f0e1f30c1b002078078c03c1e01e3cf7800,0x38a41e45c2ca39629a00300500700b00f013021823801c0194d16a0f0049cc005621a9cf291262c1cc3c4126a062229617a64e01910694f1049cc001005),
(0xc01f0e1f30c1b002078078c03c1e01e3cf7800,0x20f1e72291cb14d001802803805807809810c11c00e20c020bd23710eb520ed800b1749860094f58d2e690241ad4e0a5f20084322dea726400990d800b174987000f06),
(0x2e1c0273301b00069809b130b0185830361b0,0x33c03d01d00601903900e043047f83003883590c36c1d10498009dc9121eb514453a82093d0e4944a7a009748e128909004ef9394468cd16024f5c02273ce58aa4801163800d16c9cc000c08),
(0x7980de00031c007183803c078e07070e073b80,0x871120c3800c01402402c03c04c05e066006b061102284c0643a843520014c25138c22428103ca295b58e33d043c8a5311ec5c5a093843522213c2490398b694c821e4f000d07),
(0xc01f481f30c1b002078078c03c1e01e3cf7800,0x3d83c79c7148a400e00a00601601e026043047003803845ac41d464c8a21916f539320042053d634b9a223630618aa4264720c224a9c092de00ac43539e5224a831e117301268c891002a7496f000f08),
(0x58079861430d0f01861e03c00cc661830c61b0,0x8c10918d20d18320122d00640180380580c40780980b810c11c00e00c0b634412186e2b4c1100ab449873140d41d825bc2c02ca110ccf7352a8c1e4438f2184e8009aa32605304456818792d005b0262b9a3788647ba2a641724844869410648e600130a),
(0x3e01e60110cc8cc0660198cc3c1e0060cc61b0,0x19a11245c18e28228644201a80300701480b00f013021823801c01a40a6844f5b06e0ac4e03526928a379c89045487304d72ca151a4903d840292869e432acc00890d3c1c74422c219e590c0b6852a2b8cc129a95b80c149e14a80b7346263c25305d01024d5c48363e0854412388c15b8b06ca2000120d),
(0x5f00f300083c00f23803800f1c01f1f3cf7800,0x16c14b1ae14e12a12d001802803805806808c09c00d00d4c6c823709002082083151215a34b90f31dab648ae4bd6d419472b0441c5406864c814c75a1307824e000f06),
(0x6a015601803c0f0119a198cc33198060cc6000,0x100804207207a01203200c04a01c02c03c08608ff06007006534647786025204b496415400e310718310168a473a230610cd2c865019e251d680a441329698ba4502cc5129300c9e0001007),
(0xaa015601803c0f0119a198cc33198060cc6000,0x1ae00840a40f44300240640e401809403805807810c11fe0c00e00d076b2047c412198b05a0e20062f3a230610cd2c860315e251d280ad46289699062f0056612550748a0001206),
(0x1581c08706318303062061c340c6060f0319b0,0x72c28c4806200c05201c07a02c08608ff0600710613b12f121d2680e263d01939a90116354600938a63156a88c12792023a1cc025f2684417b9808a24d394cb80151249e3000e07)]

set_option maxRecDepth 9999 in
private def d18_4 : Ds := [
(0x140e03f00863de00007c07c0f03ce0e03cf7800,0x12e0045f120f0105c500e52a1a800180280380580680880a80cc0dc00d80cc503dd0509670bd6d51cd204585189240ba3092009444041a9cb08883089098024e8b1ab518e92a24f001406),
(0xc0f0fc00001e00780f80f9e07803e3e1c70000,0xe81680694e45800300545402082280900d01101501901d81f801b81a1a9639f1382466350071d468bd23115500ae32201ee399092b0926b5cf624eb32a48001305),
(0x7c001c3f387e01f00f8f01e07803e3e7df0000,0x42244231a00d00f01101501700900700500301b3c180181f8218c450b1512480b31d117242f10203230a20ae32500c7702096c54f4213071ccf04a2d001105),
(0x803f1c3ff80001f00f8f01e07803e3e7df0000,0x600a00e01203d01a01e02202a02e036043047003883291631064f628063a4116bd4883928740078be4d320e9880d06c9ee000f04),
(0x1fc00003f007e01f00f8f01e07803e3e7df0000,0x63804589c82800600a00e01201a01e02202a02e03603f04300378319185105719280742600349af8b8442b0011aa515be0e6a12c3ae46001204),
(0x50b02e1604d3c001626032c048065030361a0,0x8b409c7ac6282a00350b063402502103901501d029005031043047f83003803499f220cec881441bdc93419250006639442bc491896d414f004a212192c7824e8a86f50d064c0f2201a72ac08886491044d62cb074900001508),
(0xb900c72f01cc0089809a2c04c585801001b0,0x2d82da016b501d600480300a80c82180e823fc1801c01a883335923ba002346c01a0a93cf14256a809a1930414b9658be4800562400b13c9e9000f05),
(0x2f01872c0dc030a60262b01316018c0f4000,0x10241a25c2de4183da01895c15e08801481a81c81e80a810803004821823fc1801c019c8b7a472744206c98b3404f09626429cd2c5f2601ac32145906300044900cea5b244415a23024c0bd4c088082a5ab929aa62206048258a8ad60110148c1001709),
(0xf00ec3c00062018bc03c00781e00e0e1c73b80,0x3504501504100600a01201a02202a03203b03ff83003703634f2015d079887499058b88f90107498a47c5d2008615b5e09298e001004),
(0x82b0781c10c73049834604200c186630c41a0,0x44c05200c9da41e34401ea8c01480a80e812802816821823fc1801c0184e20152d33a4c330a14824283cef525055c47230047624018964e31982384b104a093258f0962b91c0f59469541123012651d658864f004a61241064967001309),
(0x28290781c13073049034184803006780c319b0,0x731030c78032062d2005a57802a06a05203a04a00c08608ff0600700674958a30e32010c46246588250398af62d321c14020cad6020e918e7498850459250cc51ad8083e444a90f101716c921001307),
(0x1c3800c70601f807be03e000701c7070e073b80,0x6b06001b150f8000c01402402c03c04405406407607e006e06c6c40119606908430c1076a6510212700c4b82a4173cea4a0922c1653124a5b1ed8b94b7c8854c50e30c22040ed4458910460825a76490941e000b84f50d6a201c73262f4212782dc09054f00110b),
(0x443f243f38014604c000f81f7803e3e7df0000,0x2983ce3d045e00900700500300d011021823801c0199113b13003e4b1002f215c3429a0089ea1b4862b845510201be4d724f07b11104966000e05),
(0xc03f243f38014604c000f81f7803e3e7df0000,0x7987a083c01200e00a00601a0220430470038034a00f599d0130e63a620441927ac40784836a8c5708aa204037c9ae000d04),
(0x7c00a0c09e0001f00f8f001f87e3e3e7df0000,0x4501e23da3cc2e000900700500300d011015817801a819482644030c9f01040f23223340a9438eb5024d818020c1e389504608652003064a2f000f05),
(0xc03fa03f38014604c000f81f7803e3e7df0000,0x1ab00d5a620e004803802801806808810c11c00e00c02784ae6a8e3218f15a5120360c1002d20d455b9e8498f05824f644400bc8570d0a68c822b40e0c94f000e06),
(0x50c0a0c09e0001f40fbc001f87e3e3e7df0000,0x4502e200900700500300d011015817801a818c442b011849e1088111960f4308942da7328119380263e030c4c52104c184058c9f0000c05),
(0x443f243f29814604c000fa1f6003e3e7df0000,0x39041c45e00900700500300d011021823801c018ca4101ae7c9410044f28dc4429a84acf08824c798016a865138cf214441840d549ee000d05),
(0xc03f243f29814604c000fa1f6003e3e7df0000,0x39801cb9041c41e00900700500300d011021823801c01a50c82cee3481131e2b4a2406c180089ea1b4ab238016a865138cf214441840d549ee000f05),
(0x50c0acc0860001f40fbc001f87e3e3e7df0000,0x4502e200900700500300d011015817801a8190b110403649f0088111960f4308732da84a80f9382263ca3044d02104c184058c9f0000c05),
(0xa03f443f29814604c000fa1f6003e3e7df0000,0x39801cb9045c41e00900700500300d011021823801c01a191498f203a0b59cd0621a990220089ea2b5cb190016a865138cf214441840d549ee000f05),
(0x7c00607fc0fe1c00e001f83f0fc7e7efc00000,0x662718d00780880a80b80580480380280180d9e0c00c0fc10d0979d4b8023260c020b491724a6198450808e945ac5a80f4b90d91c400b6257114618c853082e049b1001106),
(0xa06046600c3d00f660187f0fb01801e3cf7800,0x1180d29170a71039138c8864800c01401c02c03c04c05e066006b0622062d1c132028ae349e849d406216c71df134a050045050e243a5a862ce5341f19388312831682504814d4904589823001207)]

set_option maxRecDepth 9999 in
private def d18_5 : Ds := [
(0x861f0e1f50c0b30187a078c0301801e3cf7800,0x28a45c3dc38e3ce41e19200300500700b00f013021823801c018c241012e5496f0804e48de43a967434d18024c714821a8205a64e7814b4904579823001105),
(0xb86046600c3d00f060187f0fb01801e3cf7800,0x28a32046040e44e31a19200300500700b00f013017819801ac1906208130549b10045050e243a5a743cac5824e8188312831682504a8096c44521823001105),
(0x233183c13860e787300039806000e0e1c73b80,0x58883081002d01d00600a01201a02202a04304700380301cc54256453d8b544c30b0078096a81061600b1118e42b0095490b089c08a9ab7c0631060f72e4a0448c594068224a38c418296d93811000f08),
(0x2cc198c10e60f984cc00380701cc0c01c73b80,0x1dc25641a448012ad001680300500900d011021823801c0190ac52c06448e942550614311008052c8732588695092020260d510948a5a13261e002a50a61240845631062d7224904085432095c80a88c418250e93411001009),
(0x173000ce0983c070307f07d806001e1e3cf7800,0x2406b87245943a800600a00e01601a02202a033037003603398af636290490208c8a0423272d89434a7849cf328115888571c23001004),
(0x7e100ff0fc03f003f83f87f03c1e1e0000000,0xa40740180280380580680880980b80c80e810c11c00e20d8b03509741e5531ab839e89241162db0021ea8b92c5b4117a42a83864104e6881f22b1b05a55103e48001006),
(0x180fc00f1f018383e01e003801c0e70e073b80,0x291b483468481c89c8b400600a01201601e0260430470038036b1f221850080a5334104bd4c890a6241496c980890a6031aa0a60f104603a1ab7c9c3105c05bd1261d075ba0a1c452494c45360092591001108),
(0xf00ecf8000e2038b1c31c00701c7e7efc00000,0x6af58033060b2008a00c01402402c03c04405406407607e006e064316000c45250ce9429cf04a2c598a40406b12a4118a120b0ce281a74240b5308d7c4c5200625c1520a5075b5c09298f001207),
(0x1300ec38018e2638b1c31c00701c7e7efc00000,0x25802080cc48016c183e200300500900b00f01101501901d81f801b81c98f68829821c3040aa188cd5902052e3021ca94194b880a64c0f220a030182d2b244314900816354446214021c60a9058d081c71a44f425078b5c09298f001309),
(0xc01f07e10fc03f003f83f87f03c1e1e0000000,0x113003a00c01401c02c03404404c05c06407408608e00700620906f71a45041285018d3b8d158443041e75988e6b1608a9e97490a4241159da62b1498a18d380d25906209cd02ba40001007),
(0xc3c0fc0000620188c38c39f87e000001c73b80,0x1280d02281100500302081501901d81ffc1801b819ca62412d4324041d26291f074801121501ba2f480620bd285c940708615bdc09450a000e05),
(0x71c0703fe07e70038038001f07c3e3e7df0000,0x2110056291c600840180280380490c00680780980a80c80d9e0c00c0fc10d6a4a20f048f13398d00ca621e415a54081e260bd0410cac6c5d2004e8301eb729b2481ac70c4629c24001406),
(0x31312c3170613980039b01e001c0e0e7df0000,0x1dc01aa4845241814229e15200a80300500900d021823801c018861590b103a4c00823291eb72584015626342a40c4e1820f599910b0620949003a4b49dea41a4d8c0063bd118024a72443730208124f5844e5c060931f1001109),
(0x32612c6170c0c3c0661019033319866cc001b0,0xe68428479060a7860910861803200c01c02c03c08608e0070060539a911ca8785e788dc2400900a84e4bc322b62041de080dcc4c48e13d2a0c9b0881071b2240496f834a64a80c14961301a9594430a9820bd4e4c9b1800227254081a4f68d076460092de400110b),
(0x11991c19363158c5218180436c08606c0f7800,0x72218e60d79049108c48408d1915914900846802200c01c02c08608e007006532600445f25b5841a4e25850a00447939e38915042da020ccc2c92e13c2a3c191901694358430cb200c8c0082952247299a88c0125bd21139507b2403c44171c0a80e4f634c55c220921e900150b),
(0x1800000fefe0007f83fc3f87f1fcfefe0000000,0xc01401c02402c03404404c05405cd0600606e0762190a0098f28bd288a96d0402c7314b7010d84a29000e03),
(0x80ff20ffc00007f7c003f87f1fcfefe0000000,0xc01401c02402c03404404c05405d00600608608e0104663a48a7b4653100138a4f6a96c88110749e9000e03),
(0x1e00000fe3e0007f83fc3f87f1fcfefe0000000,0xe7914800c01401c02402c03404404c05405cd0600606e07641c405385e9308e62be222064302968635c094609001003),
(0x13000cf0001fe07f83f83f87f1fcfefe0000000,0x2202602a04501a01601200e00a00603270300303b03f4255162c6e101eb531e043a326a423100b181d86214861840714a30000f04),
(0x80ff40ffe00078003f83f87f1fcfefe0000000,0x2202602a03d01a01601200e00a00603280300304304718041339e5490ea5b200445f26a42010ce673d842946730024149cf000f04),
(0x1f0000f0001fe07f83f83f87f1fcfefe0000000,0x1d02202602a04501a01601200e00a00603270300303b03f4a16a9380c8b5e1008703448829c23100b181d86214861840714a30001004),
(0x10700f80001fe07f83f83f87f1fcfefe0000000,0x1d00600a00e01201601a02202602e03270300303b03f6b1cb425e08c94200c268c0e8290620808589d66818a3208070ca11000f04),
(0x80ff40ff8e01c0003f83f87f1fcfefe0000000,0xe80300500700900b00d011013017019401801821823b56c54a008a1e95212c8c80d5ba021840473ccb29c43004ef719052146430807749e1000f05)]

set_option maxRecDepth 9999 in
private def d18_6 : Ds := [
(0x3ff03ff07fc1ff0ff8ff9ff7fc00000000000,0x4a307b9ac5a928398a418820003000ffc09600c0180280380480580680780880a80b80c80d80e810c00c11c05188c9205483a0a93044704864011202),
(0x103c03c007f83fe080f80f81f07c3e3e7df0000,0x1501a01e0226c404102a02e03201200e00a00670300303b03f6b1609254889cc308a0f280868b823145c50115078c857002f8ca02001104),
(0x19c116c139806674fc0039182600e0e0003b80,0x1cd0660e422a2040e1001802804807406810c11c00e00c07311890944a4086d50031349eb08c4a31e206c9603b10a314244aca87112081a4f6054312c113c9a6000f06),
(0x11e11c6136c05bc539806043630860630001b0,0x7348248a823c8ac6240313042148a488430c00600e019016043047003803191288b4b232e041b528040b17ac2272a0f04987880c5611214086b400a34accd3b08b20d262c50d900e27040a8164f60d0920170349a5001408),
(0x214320a944312036000e1a3c7006038a0219b0,0x8888ac0358a402901d03903d043047f8300380359dee082299090811d2f5b612004a3231a68a9d200cae8809251ccc6146a7022f910c80be071193202d624c0018be474308e88070548c5000d08),
(0x814320a944312036000e1a3c7006038a0219b0,0x6a03b802903503903d043047f830038033314f1820e910a602983285cf691847440382a4628caa8818d748c428e2e510e6935880be071193202d624c0018be474288c880706c8c5000b08),
(0x814340a944312036000e1a3c7006038a0219b0,0x19c41845c01a80c821823fc1801c01882b81d2f6c80828d91329cd90081436004c96638944698a3932110202f81c464c80b28e2e510e0935880ae004bdb23894464403836462a44d801115c8e1000a09),
(0x274126a14cc13c06000e623303006268cc61b0,0x2d22d809e3161de21e01a91a34219c34644e7c1803007021823801c019c645b53143e4020deb69e0972002639e504151305ee88563101902352041543910e6028c5435871052d028a84846231c417198592a1102c8f40c104c9c7191e75822993901638b0102467c46b79e110490e2304e30030549e500130d),
(0x258925614b812636000b1a9c401380660c19b0,0xe40278971038968251020c58378052a09130e48d20578a6006a00c08608e007006f58589801ca144a82024a199cc6c22b4b1c22064f020a3329c7231ab8a42e8198293c65620807364f5290d28072618e4104ed5a6465400523983045527a140695030b0c72388f2b0724460058926844123bc2463c6e2c1128812259a11048ef0a44b384106c9e600160f),
(0x250b25614a4d2536000a9aac4015880b0361a0,0x28e39239025a1d43ce40440844a44c3161de204348014c4444829821c01081a821823801c01c5ee626063924b7ba30331634c88712c292c1b2880222a9209350b39d2b094506ca206a90101467918450b4e20297242503500cc0b9b22010d09065608ca3a5620062d83ca1134a7021725248e60e2f04906809270c56d900b03892582db20062c238d07a2401c427488a082a4b6b1cf1c60091964001911),
(0x200f0cc145c13c060006990c04c06583036180,0x5b003903d02533853c01d00900d03502d019029006043047f83003803088ad58208938ef741821c404904226c80782c654300a7986872d245192c6822491c6c23d4e1c8d18008c719e38aa500150d100f05c921001308),
(0x200f0cc145c13c060006e10307018460cc1980,0x1028549171049068022a78d20b6007202a07a04206a01201a03a03205205a00c08608ff060070065411ab3c0728800b2b90433d871882f7299030e4022cae4022f91c672a16d0449248c8b43ca08ba47190656ac10449c7001a07),
(0x208b0cc145c13c060006990c04c065820361a0,0x4a307b9ac5a928398a4188200038082562214f22800862916c06e0c500e40f40740640b40a40340d410c11fe0c00e00d80339432bd692144b304f16b9003a0ab6824a0a4482b522802270c84b43ca093a27094400a50b838ed088ae4020f93569328871c40c934a8684e082e491288c480716c9e601150a),
(0x82e19861c0004c3586061b0c30d061830f7800,0x45e80cd1ae08f1e11e300180640380580f410c11c00e00d49639e029246190708a5426064e0a04d7822780d620c60b410e3934097a8a61b887600ef598a1689286288e7822690d220a1706be403c4837254c93e11020413c5af9017000100a),
(0x2215208b45c13c0600069b2c04c025820360a0,0x82001989c43c71802100503903d01d02500d009035043047f83003803120ab68201924e93114d1c0ec900ca19c808a64c6918a798107492341c2568a295c80a3112d1c0ec900482a4208364b3942b380516c9c8001308),
(0x19e0020668331c30186061cc3b0d8660c0c61b0,0x32481c02113c7c004569c00989488c24472463400e00601601e02602f03300358341e32710306807108808394666b84d880c143cf2281077363011061089a041dee34a295406b6024e790c57b4015c589119e56a9809092b001608),
(0x2b801d80e3004381038838070e0700f1e73b80,0x6288b08104c042404589000600a01201601f023003383290cd3a20b04983089508a4127b8207c462838895188d29d8094168000f04),
(0x1f01cc0e1805181438438874610e001e7bb80,0x1068a59020751160770f2007b16882074008a00c01402403603e00660630a8407ba124444143e005464e191a929960941870820f10d0a23a200ba2a1c1ed408a469c09930d05886a4002e84a2f001307),
(0xd141d0a1440d40c4603019304f18038b0319b0,0x1689c29e44e29a2423c63823d419a0923d601c81e803007021823801c01b1e031dc490ca820da549a4c8c005601ed1b8c7490a6600897b5d21a0ee0044c5be4a300a3730886a5e61918d4c8af8000873c4a32d813c22d4a84391161490668b5920160112cea445d28008369611048cb4a1425b8f07c82000140d),
(0x4b30a430b6010070f013c26001c0f0f1c73b80,0x1e820b5615a40c4602c825831c44c1e200300500900d011813801a01886c6840b7ca112140e519a95bce5310e973e40520ea239e0445253082c00dae7c171725072920692d43145b063d72080e5324049390f5390929ccb24a0a001309),
(0xaa21a98128317804062380031c0d8780c319b0,0xa19048a58f0903027866806b140b18d30450f7005a07a00c01c08608e0070069405ea009726340d7ac48328a14812d0a14f6156201d6f2190e68ca502de4325cd19c6471630048ec3212d1280f64961608298c012439441b8e62c57280048505208be4c694c472cf07c86000150b)]

set_option maxRecDepth 9999 in
private def d18_7 : Ds := [
(0x4bc0a130b1810071b01cc21801c0e0e1e7bb80,0x2a241235641421a3483d231c4602d04481621d800300500900d80f8019819cc9710ab4424a2a9c8224ef9180208db063d72880018b60c7ac821882d5c460821ec3992a7220492ca3132200c1f25b4882a8e67a41271dc64292b2ca04001409),
(0x405304a958315044603018304818678a021930,0x22c14e1e902d0eb00340f40b40140740540a40440e410c11fe0c00e00c046acc9530251bd0e81d828841229984025cd93c671216e0c4127a90e7880792a0c0b465524925c4c06912b2820a9186c311c9049f0195017094782df20094b38411749a800130a),
(0xac021b0b0603c078001380709c0e4e1d83fc0,0x4143ce4163d041815a15c01e82080300500980b801901ad8a2813239208081ed80cce38a28290ea635728a4018bdc269903808236c1ee34a20000f05),
(0xe00f601f05604305800783c003c0e1e1cf3800,0x5946a071c6947246987288ac8b003503900600a0430470038034a9078c1c6048a208d6e6349278001735847ad031292744600938c53a93102246838a10308f5b9a910c017b1a2711435846b101ac7488f001108),
(0x4063405915814c058006c21809c0e4e1c03180,0x6982b42bc5a000502901d02d03100d02503d011035039015019043047f8300380308c0c699f2709693a20452e5101507844a9591b252507242209156a60c4f3022192dc113dae040d260c23618027364f594893200e6c947001608),
(0x1cc02c309e000780f00cc00781e0e0e1c73b80,0x2242061e416d2081c816c16e1e622800f41041140180280480680880ac0bc00d40cc5228079256f42507580d22aa042a12452e26048e1041c21c5a87b043732006be510a0e64aca09408a001606),
(0xa221a181280d6034062c00701c0c66630c61b0,0x4b812c0310390297987ac03503d00600e043047f830038031058531e4d8441152c62811889052823d4b7364300c8972c107c948308ac904113b6041ad09045d253cc261ca19363002d2453d106c860001008),
(0x10780c060403dc0c078181f038f0781e3c31800,0xe88032f8808a052d49039f0600c01c02c03c04c05e066006b06a4ca0f4080d71da28040354649210706882c8ae4020e2d00570614446c0620b22b9016c2c2233b506218b178d803b88b191b0881815944533cec5ba408a0648b4cb04825619e58a16e900ec00110b),
(0x2b81178183c180c101a0183c0f0781e3c31800,0x117005b160f58012022c7807b070e2804206a04a00c01c02c03c08608e007006113d71901c92416a700223bd124a96973c470a2408c243088af338806a50362cc7795076354932cb203c640444d532011922c104a0341e03a1a53246b73083645a57c240318ac6c4888024300150b),
(0x280701a94ac11e04063c007010c260620c41b0,0x20c0ae0ef20d18412614600462606c00c40f40940e40a40240b408407405403401810c11fe0c00e00c22618078364f29ca6634110c9024a90d8c970010cf63a0320642045cc7c0640c8408b9f062c5101241001b06),
(0x290301a94ac11e04063c007210c260420c41b0,0x8a81b00b80bc41003503103903d01500d01d005021043047f830038035116e4c8111a201280486b24e31da6395281283203045184117b8c773e02206408ad8629dac148288818f740640c8408b982044811960f0898601e0d93ca41b94f0453262dcf6442224860808ac384116c9c600130c),
(0xa40f244f02e12584c022c2276004e0e9c03b80,0x7b06ac72c6242a83108b083c00600a012043047003803500cd1888f2b02208ccf634125380f0b9435892d604437980c549cd8a608215877496a019ac111e508c8b29e306a41240c4a7b00d748c1000f08),
(0x4f8098608f010304079e000f03e1f1e3cf7800,0x9021116e2251af22d0d1001802803805807809c0ac00d20ce86c16a038254a1a753cb03240b334a902e4853ce410c31039f28312851cc5736125840c8b88f81443001006),
(0x1278090709b01038403b6010701c700f1e73b80,0xe019821c39430800300500900b00f8118019c1b01178444499c31882e7820c92624299a743d4092c0c7c522238c1190ad3214093d67000d05),
(0x13c038c0a061360043803b1821c0e301e7bb80,0x1e922d0ef1091ed1f000f62b01062f10c2240e8011401802804806c07c00cc0c207c0624392b891aa2b0c094527189cb8062f9010012dcf0a20c1c4628bd618224e01927635482c9e4001506),
(0xe00fd00f098070050c26002701db04e1d83b80,0x1068c2002a950770670f40638072f48650f2113007a00c01402408608e00700611258f199d2680620b5803264e794883c2209396a7b80c684822a063119c9005f26b0207b1a271883490a85c22f50247001507),
(0x13c038c0a1e1300043803b1821c0e301e7bb80,0x1051150f6877102008275807b17086112074008a00c01402403603e00660645140664131934405c50e7c1a308c317b80244a0b31d8d2156a939263b1ca2ae486906242c01746507802873c4b8b070001407),
(0xd007e0070ac06605062c001300ce68630c61b0,0x15c30635045a44e44a01495401099801681a803007021823801c019cc06b0ab905425460b1a0e931482095c7035f23314480d68901914a1698914d84803590710264883d420b5c62bd923810322611728125844763405748cf0818e309ed19ca9191708bd409215182d2430cf24460b5110749a4300120d),
(0x601f121f016053051826000f43d801e1cf3800,0xc30c51068968f68428f30438f5117807a00c01408608e0070066540e85c41279401624432b4c47840e7904d4a06c42a0559a2093ce103d8d4b88a188620b58f20249728d079571048e8001107),
(0xe00f121f016053051826000f43d801e1cf3800,0x4984ac7307a08384947b07a821c7ac83c03d00600a04304700380332cb002a2f91d03111c9005f26b0027a5836916e0840d23d2e61c620058920ded3384b31e00445f22a8626382f2364902d0a880d03c9e5001208),
(0x224f124f01e051850c26002749d804e1c03b80,0x62883431c7a08b87300397203387ac3108bc00600a01204304700380310469731a693c07520b08824472c017b44e4996c18462799c9649a03a20a2922074961039a333d28608433392163e406c51059d4f2c9c4001308)]

set_option maxRecDepth 9999 in
private def d18_8 : Ds := [
(0x604f124f01e051850c26002749d804e1c03b80,0xc70d40e40968d58072e50620c2106914917800c01402408608e00700630992c035f2708411b58971a4f0040f6344e328695a1448c0123bca00b0c2725a478ca4544e86424058c4f4b02d349c0001307),
(0xe00f124f01e051850c26002749d804e1c03b80,0xe38e40968d58072e50620c2106907107800c01402408608e007006208d2e634d278107540ab746402002f6b1cb125432922b42a404c0e009983725e4688a4544e86424058c4f4b02d349c0001207),
(0x501f221f016053051826000f43d801e1cf3800,0xc31168c50f68428f30438f5117807a00c01408608e0070066544af59c1282001624432b4c47840e7904d4a06c42a0559a2093ce00b1c413daa48c611358f20249728d079571048e8001007),
(0xd00f221f016053051826000f43d801e1cf3800,0xe50e41071168d58f40f48428d40f68f50438f5907807a00c01408608e007006208d8d4b892780611358f202497002f68c4e22189005ed6392458861039e21b12a23443625c0236417ad0a880d03c9e5001507),
(0x504f224f01e051850c26002749d804e1c03b80,0xe38e40c50d58072e50620c2116914917800c01402408608e00700630992c035f2708ea82085901d1585e06b1cb125432922b42a404c0e00b0c2725a478ca4540e86464058c4f4b02d349c0001207),
(0x604f224f01e051850c26002749d804e1c03b80,0x18e18520e1241a818a1ab22c001802804810c11c00e00c411a5cc69a4f02d0a2460091de5005861392d23c6208dac4b8d2780207b1a2719434aa112ad0c3c9e4000f06),
(0xd00f224f01e051850c26002749d804e1c03b80,0xe38e40c50d58072e50620c2116907107800c01402408608e007006208d2e634d278107540ab74640205e06b1cb125432922b42a404c0e009983725e468945240e86464058c4f4b02d349c0001207),
(0xe00f224f01e051850c26002749d804e1c03b80,0xe38e40c50d58072e50620c2116107107800c01402408608e00700620a4c0635d278cea82085901d15802f6b1cb125432922b42a404c0e009983725e4689442c0eb6464040c4f4b02d349c0001207),
(0x33028f0a1e1300043a43b0021c0ec01e7bb80,0x1170848788b79180d78f88e21060b6907075800c01402403603e00660630bd708a1d200801838688ad8f131aa49cc0912250050e7897120e03145eb0c112700cc3954d7265121da62a98b24a29001307),
(0xa20f604f01e051850c26002749d804e1c03b80,0xc70d40e40c50d58072e50620c2116117107800c01402408608e007006208d2e634d2780411b58971a4f0040f6344e328692162a42e00648e009983725e4689442c0eb6464040c4f4b02d349c0001307),
(0xe00f604f01e051850c26002749d804e1c03b80,0x18e18514e00e5a81241a918a1ab22c001802804810c11c00e00d6489548801323802f6b1cb125435949051d289022208dac4b8d2780013306e4bc8d116115116c3c928001106),
(0x2f02980a301318013a13b1809c0e4e1c03fc0,0x1c801060922a1ed20a0b01ea1c722d0af0a6011401802804c05c00c80c411b9eb81a51029a9390a0931e80820f19a2b538400bd661c5cd8084372e0033e418a8856b12f44a07001306),
(0xa20f920f016053051826000f43d801e1cf3800,0xc50c70f40062e38f50c28438f5906917112007a00c01408608e00700611a58d111d203c62239200be4d6214b800d23c5e50812c7888e2b460091c9135e71b0f08950a21a4e58c496b0047482f001307),
(0x2f02980a361300013a13b1809c0e4e1c03fc0,0x2da4544184142ce45816014c02280300500980b801901a9a861ca094524005d058e2f608c1041e33456a7084359a200c24e7918551d106c9c9000f05),
(0xe00f920f016053051826000f43d801e1cf3800,0x4ac4987286287207a003171c7a861421c7ac83483889003d00600a0430470038034194b81c12796221b12e011b20bc027b92d611430a14b800d23c5e5005ed189c4431283aa062ba3202c01239226bce360c496b0047482f001608),
(0xd00fa20f016053051826000f43d801e1cf3800,0x4ac4987286287207a003171c7a861421c7ac8b483889003d00600a04304700380332d4881c12796221b12e011b20bc027b92d611430a14b800d23c5e5005ed189c4431275220b2ba3201801239226bce360c496b0047482f001608),
(0x3f028f0a1e1300043a43b0021c0e001e7bb80,0x1900105910085041e81ea1641eb1cc1ed0ee001802804806c07c00cc0da5230c70292b9080e884707b10b10e010222b93dc00a1cf12e241c06243dc15c64081ca66248e6c90a001306),
(0x221f121f096053051826000f41d801e1cf3800,0xc28438f30c31068f4045117800c01408608e007006551912880eb6402313584781d24a0cb54600915e7005ed189c443123089ac790124b801624837b4ce14228328ef5c9c5000e07),
(0x501f121f096053051826000f41d801e1cf3800,0x25641c30a45a10e3cc1143d011a45e003005021823801c0188236352e249e059a08516207c8e7441662c40d9282313584781d24802f4886c219cd8c107599a593d41039e46352810c620b58f202497221132cef2c9aa001009),
(0x601f121f096053051826000f41d801e1cf3800,0x4987b021c7b871c6a02280110357200392147286ac8348a48bc00600a04304700380318829701ed930811a58d111d203c204b1e2238ad198ab8a90984807005ed63924588683aa0b2b8d204401624837b4ce10c497b40c74881001708),
(0x37002830a0611e0003a039e01e00f0f1c73b80,0x22418a20712f01162600f5f11e616f20c164130001802804806808c09c00d00c2312a2b8024e784028a870799cb0055078dd162c431296f0ba32800e6430a4482126a0e9634d02c9e4001506),
(0xa20f920f1a0051850c23000741cc0f01c73b80,0x1ca22e1e51c61ee10a10b1e622800f401802804806810c11c00e00ce68a965901d02040f60c444152e189217810e93581035c813d8648e0a8ace64124e298e52460f5824a001206)]

set_option maxRecDepth 9999 in
private def d18_9 : Ds := [
(0xe00f920f1a0051850c23000741cc0f01c73b80,0x35ca1241e51c620e10a10b1e622800f401802804806810c11c00e00ca492d47881303040f60c444152e3aa0621640745631242f021d26b0206b9027b0c9198e52460f5824a001306),
(0xd00f121f096053051826000f41d801e1cf3800,0x69c72071c4ac0112144946a00354982286ac8b483883c00600a04304700380342ce584406536410258f111c568c62239200be4d61d0b828ad8c806005ed63924588662ae2a4261201c01624837b4ce1086e6342f4c804001508),
(0xe00f121f096053051826000f41d801e1cf3800,0x72800d7b072071c6380112144946a00354982286ac83483883c00600a043047003803514c88c8075b2010258f111c568c62239200be4d61d0b828ad8c806005ed6392458866596274261202801624837b4ce1086e6342f4c804001708),
(0x37002830a661060003a039e01e00f0f1c73b80,0x2301f022601152a14c2241ed00e5cc1e612e001802804806808c09c00d00c411bdcb82a510380b088648162a31d8d42412240a3138208a9f282c207416253d838a588298ee6ca04001406),
(0xd00fa20f1a0051850c23000741cc0f01c73b80,0x35ca1241e51c620e10a10b1e622800f401802804806810c11c00e00d719160a498883840f60c444152e51e0659240744a31242f021d26b0206b9027b0c9198e52460f5824a001306),
(0x12c02980a361300013a03b1809c0e4e1d83fc0,0x1ed1cc1ea2281c80ae22a0cc0b1001802804c05c00c80d8a4b485048f04040673c708b04b291884a9cd940e3089ee01a125c4018ae0f719031110551d914c9cd000f06),
(0xd00f221f096053051826000f41d801e1cf3800,0x72800d69c72071c4ac0112144946a00354982286ac8b483883c00600a043047003803514cb84807432210258f111c568c62239200be4d61d714155203606005ed6392458866596274261202801624837b4ce1086e6342f4c804001708),
(0xae002e60a0c13c0007a078c003e1f1e3cf7800,0x83c33872c79c89459489c44400600a00e01601e02702b00348369d28332407a8a41022f0ba5058c2203e2458dae808837060b049f10383110cc42ae062b5895011159cc83a80c935312a92d31d0b649e5001108),
(0x802f8187f00014c0279580b313d6618c0c4000,0x12816ad439601aa9230244e01cb1a29e45038244844c09809c01e804803021823801c01882f00ce6622448ad2c540ee249a0385eb2092860e2b4b150238f268c8963cf012e4082d897446a249a2081ec2146871c2279c03432452082f198a7711008b5ca64109349620bca040dd23994e696300490b3258b1c60091da400180d),
(0x1e1800a0604cca0c11e099a3c30d9861c2001b0,0x19122b1032051cf0ce0d0006401803805807c08c00ce0d6e104e84bc12698b102862806441053170166934a60446a28a01490e87b1cd184905b56e09d00925e24882e89972680af640874024a68d0772e0f1303268c103314e895e429811705421c13063c683824a691cb685070492f120f0639a458e4f000f0e),
(0xe015e00b12c06606c003600c63026064c360a0,0xac53c3342b86987a488c12c0257244304143a869c79c7207b00430470038033912678e0d44803010cf6a14971caa58a3004826630ab404517414041cc38241222e2b514518024133211414eb62a49346065216764925001508),
(0x80b986197000acc1660982c30c1866080319b0,0x8a48988202182b401d62c8a073c79878423003d01100600e04304700380302182229af08ced74609588a1918c55b88983db2024ab3106e7b64051d0f0886e2300d742255892191948604878bc52014c97ac0e1c9a44082c7822a838e65953068223748077a0640b045520275404f8824c105078b1ed02a0532dc34c9f02002242a0c7c807889013c58093d50001410),
(0x29862e06f00c14c0061580301316018c0c5833,0x7406448a85241ac41c7301102b48308380417a08b800700b003083f831900c7c4f25c12a33911285e2900ec224411b4125844d62cee21909729a6104122ad093ad81102432358b6a4410106e3844d6256e2494749c810324d10d68519c2095609342269d694124a6044b7354c3492800130c),
(0xe015e00b14c05c07800298032b01826b0360a0,0x15619a0d621231221e29c14c3ce35005211640838a3983d43d801a81c81e821823801c01ae0961d46920b173404088d2195e4039ac1950233c012b8e233da95452551a0161e4b8a4e5440265497059905890ec924cc592280486981ca90c14090971001809),
(0xfe10e1f1c3c70f3f83f8000000001e3cf7800,0x2103d8b800600a00e01601a01e02602a03203a04304700380310c246b1315824a5a4020a06591041011ac5452e1a0e533dc9928105a92031468104e11904903571629073154b825d201062045ab0aa4c001108),
(0x300fc00f26616600cc33001f07ccece6180000,0x1c8ca45e0cc1421c201ac4844c00680300500900d011015021823801c0184062b44a611e3638a340244124263a9f0586406c528845855b9522297183ce96a24610c20398af649a110daf030f27188563a091c43241ccd7c1638824a001409),
(0xcc0ef07007021c08e38e39f87e000000073b80,0x32515aa0f73528398a4188200040c0e057000340d4115e200b41040180280480580940780880a80c80ec0fc00dc0d4b7c8236c18e120e9890102c8263a50034464848a20a8608392f59cc4616207a5cd39d2800c4609650011406),
(0x606606670ccef0078000780f301801e3cc6000,0x20b15100454300240e5c50cd00a40640380580780180980b80d80fc10c00de0c41011cd549251ad9191d0a8240f7c25141c8b1b98c5a247899e50404102464348ad50402714c33914d735120160279cc60156e6a4ec0a0054998b0a04a384451b5ca224c000150a),
(0x186619e0f300033819d8030003c1e1e3cc6000,0x7c478c02901903d00600e01601e02602e03703b00368301ca87a57161941009e3216265c1075480572da9304406408592de37365141c69231402b0c30a1e75898b24802719a3094063882a625eb2980b5244863ceb622402b44e398835c04173dac02931821a093cee000f0c),
(0x2a1926190f300fc0781e1ac30c0600000319b0,0x25183dcd62d4941cc520c410002406833058d0805316001204303805a04a02206a00c01c02c03c08608e007006742a40208b148c8052183498ed2bd8b71a008b4b26812e20c2c129620a9c88820d3c9411250770db10012a69c815890320c066ace5425832012c5a24a334095342223c6873409589c478d41180c47b0ed41563201263ae4d2a00419d6c5190d2958b339e38901001130f)]

set_option maxRecDepth 9999 in
private def d18_10 : Ds := [
(0x60670667c0ccf0078000780f301801e3cc6000,0x2103902901901600e01e00602602e036043047003803080492986b2394a4bc122302b88c051186e51d2168402714c33914d1040473552494660156e6a4ec0a16c0192a448ef2ad8f400b13414700444525af7186c5bd283c4aa8016c7c4e84c94082920590658b02f000f0c),
(0x2f2a810f0c0cf047999a330301860c0c4000,0x25183dcd62d4941cc520c410002c0aa0328c1ec5b9a83a924198a208001404b019460f7358b5250731483104000a01a40a8e212214010c52014c4e45445044c2901d401e80680a80481681a80e812803021823fc1801c019945925a28840e1050a1c0e54924462de888e003c98b2440f3b5037316f692403b871498b253451081c951a40139112850461c6188970020e45882c4c460524cd105c78940b8b1a83bd2e2484101cca1a085489494142081cd238103509646242440e4c58a3001cca4c8226c2202844750d0082492031a11),
(0x1e6006660bccc3c47e0018c3031980102001b0,0x5206203204a05a00c01c02c03e047f06006706c2160b1a1e7301422b921434e6018ac50d000a48741cb15088e19821128c83a640714cc2a8885c803394cc21d0b90143000d07),
(0x34812a810fc00f305989e23c00c061830001b0,0x11941ee6b16a4a0e2098a41800140006b4280090110194a003502d02501d02900600e016043047f83003803280c911c6b50509518e3049a82162530c414bc8881065729316c0c01914594131038c62c2435093141041419878960b014c83c02990222400e2495865a8232460933d4e91441416503980c898a98a8688480401120c),
(0x55012a810fc007305989e23c00c061830001b0,0x23283dcd62d4941c41314830002c000d694003a02203206a04a04205200c01c02c08608ff0600700692994419da88822530c414bc8780828914cc8ac1020ca972a2d34007299020a56a8804129d888acd0014d08a043392413151038951900232262a3361201464516504c40e318b181c4440e4101100b),
(0x802b2a810f800f305999e23c00c061830001a0,0x21428e1ca21224a44c00cc1c01ca904484444180189d401081480680281681e81a80e80a812821823fc1801c01a04c880f03482b121818c80659e0a498ad22067880c50c80782462414c85060718052510c9848ae00e28328e32c42980106289520c407804482b0123c16651909292233c00628547041231218b035027c5c13a88971a43834b120cb0499ee9014d7016a23e2c1a6053048343c4a9262a6a0e45b8d2001e11),
(0x1986019e0f30cf05f800630c00e070000f7800,0x3ca45e00880cc1c01882089c01089801680481e80300700b00f013815801a4194d06494f42e2910460921cb690ee681e4146501858532d07805e9040a68ac096a98f7818e3143112e062b10a4824b81ca66214900d70399858212b93cea40187088c42ac66282083bd315b12a3c58524068319853a92b9020800150d),
(0x34072a070f0c0cf0660f82f0030180000f7800,0x84a2f7358b52507104c520c000901303c5600881c81080c81281480481a80300700b00f021823801c01a8a64a0ee0b6006812e104ac32962081682264d38d0784546224722a0e3040c450625316304a1ea748e10088d59c684b0220258d448ea584075a923691020804c1914f6a16209d8900da44284049d615110d1a0e9544c28024501110d),
(0x66728670ccc30f1861f83c0000001e3cc6000,0xc92e307b9aa4a0e6290620800180286703101102d01900903500e00601601e0260430470038031052b20ccc2a802080cc5a4aa1b40d2b841430e65b1eb23a2080db241dd20362683ca208123216465a8c5029071482d48820331699146d018a85b52e508e62a5a20a167501a0299ee1202b388206292d22ca3088054a972690c2095691988d500c53b521409ca000c553901389a9010f10),
(0x666061e3c303f07e0019c33800001e3cc6000,0x728c1ee105ac5a928398a400034140cf28c1ee6b16a4a0e6290620800180066702903901103501900903d01600e00601e02602f0330035831052d20cce2a80f040ce69c488940d08a0f1948e308206906593d4e440f203d865c4a2080695364e290a6029070c84f494c0141ea9050d380a86bd3151a02005a928dee5180579a300a04d390697082c6ad4031401525f26a042095a91988f500c53bd2140a0a014c07a4e183548021010),
(0x798019862f0c03318180630c0c26160c0c61b0,0x7c401100963403143403969c0216b063802d01903500600e01601e02702b0034831b9120354f49c841b90f6a8e98018742c41715a9038878346a7a5005b00d09cce28907431c15006d125076052a0496e139076112d92c6a001608),
(0x1e0729873c0c30f18606600c3018060c0f7800,0x9460f7358b5250731483104000f01c03b24b8c1ee6a928398a41882000700a61da500840c40a40640d40240b403801805807809810c11c00e00c41031074ad436b9ed894c881c126012d3144e0a9600a04e591833b40b2b12a689c6088202292792163299906b93152e462b20d7aa2903822011a85486b3882b4a0ec1a9a0008246a12752c6d02ce6285e8638083bc4170dab220e01b5c28856f02110e),
(0x4c612a613f001c31618198030301860c0c61b0,0x25811e008b14298018812a16010ace01480c81680300700b00f021823801c01a4015a8e561848089320190f8a8a32464c3bd6d820646380b83e486c61238c82605e849d0a105855c406281eb68a414b82292a3029ccf42809584c873045280cf5b4430a5c9029612a1ac1190754122646400a0f18244450e4100150d),
(0x6606061e3c300cc606061cc3b018060c0f7800,0x9460f7358b5250731483104000e03303c0e3e201c81ea9a352014804b8209c01a80700300b00f013017819801ac195c64b40b0b20a4a8720058e590406886f0a90971ca67256c049b0520e08b5e391030315d0531b27a5674022223e5008cc57300a80d6d4b92653dac0aca07292368162618203a22d78ca4140ce4c0a063d6a6b8c54b16d9020a01140d),
(0x380729873c0c30f18606600c3018060c0f7800,0xc5ca307b9aa4a0e6290620800200380789c01103101952c0290215a403500900602d00e01601e02604304700388320e4279d404c5083808d10e4f584e803c44749a1181077882e1b5640880920d7261d4d581c24324609c415a50760d4d0254c914cb888100316d3142f125c01048d424ea58da059cc50bd0c720e07106b8b44f01140c),
(0xe023e01919805c0780023807260700e6073180,0x1a214e00962212f00e5e80c71092021c61ec00d40f410c11c00e00ca0219ed5858872a114c8ec0acc2101a77050a33c6b8198789528928a43390063e4b6c0e95222130a4b014cd610ef42dc4019ac2a1e75ba113992a931025b08833cb172e4089d49340681496a824ec884c292d716193021e4854607499626494800120e),
(0x839e03919805c0780029803230582631301b0,0xd39178550a7006206a03a07205204a07a05a02200c01c02a08608ff06007106662e40241ca40c64621c05b6467b9af10cb20c480191cf300a89358642e401c1a7610417a5a589e4e0082e534b13c9e0001507),
(0x1e6000066300c0cc6060784f0bc1e0060cc61b0,0x9460f7358b525073148310400110f300a22020b9e01481cbd229e01a81e80700300b00f013017819801ac19d008b4a490de60b9a2824cb281474023021a4578ca6045c23c90d0b92a688302bd608254f20dc76ac095382c5b6408094980d8b7c80e2292e8056d1804c011209),
(0x7e0129e1fc0003300186600c3c1e0060cc61b0,0x18b9460f7354941cc520c41000480fc02c92e307b9aa4a0e629062080022029e102103103900902901902d03500e00601601e02604304700380341e4d794801c4c6281ec0a24758932541ae1102c1844b629268141241c0f710d22b468381eb28e44699a03b8c51b08859c0d4316430dc57340441d3252c606adc74308928ce8034c52486f5a5ca1ac103918d280cf5b4480b0eb03587338294140e68d0753d2b220e32b9b15bc80021110)]

set_option maxRecDepth 9999 in
private def d18_11 : Ds := [
(0x2067186730cccf066018030003c1e1e3cc6000,0x7048ac00968c02102901903500600e01601e02602e04304700388320e516b96f60a011016e19646690c50204b4c94160440594c490dac1040d190b2331ca7a6083b64e044220188c6c8a35b5cf00c8912a01524e083ccd2a1c97c143720078b4400b56430cac7254f72200934f100120c),
(0x2a8107e10fc00f305999e23c00c061830001b0,0x9460f7358b5250731483104001704015ca307b9ac5a928398a41882000a8154065183d8b73507524c510483000500960328c1ee6b16a4a0e6290620800280348141e5183dcd62d493148310400130154081081481e80880480c81681a80e81280300700b021823fc1801c418c89928ad8b80652480915c768cc628104506421a4229456c33ca7818a9900e311148105913a1e682e4a190062b8ed8a464545ae2c0c093d8b13a00885b27b9a4640111ae4e20da55412f8804141dec280d159d00128cb9312520dd14a9e6836441aa2d79606039ae1820f52d2463022041e871e2b051211),
(0x2a0707870f0c0cf0661f82f0030180000f7800,0x4a307b9ac5a928398a41882000c00d01d499460f7358b41cc520c41000580540e052d2807204203205a04a01206a00c01c02c03c08608e007106a4810e28a47699ec5b890045a39044b0488d425836812e104ac32961100e32264a5a0c5945ae3bd09808204b1689286d080446ace34258a299283b82d880411a58b434e4008205a0ed22543088092217268ce100c4f61da822c41021834914b3bdd068d860162b02110f),
(0x2a611f813f003c31618198030301860c0c61b0,0x25183dcd62d4941cc520c4100068098c2a4ca307b9ac5a0e62906208003202a618a88b800903902903101102103502501902d00600e01601e0430470038833a24c12620185432322d722075c9ee6c864344a0831630490d4b8873140f505b272445301e90ba4d5092a02c263c9822ac0d618a3511c96b9e020cac341662812e686427ad4742441615710240a098a77a1623142d5260b78805019eb688614b80a484c53bd0b118a0139e9829a1021410),
(0x61e6066b0cc0cc666180700bc1e0060cc6000,0x20904301140240840a40380180580780980bc0cfe0c00d60ceb640c824472298ae59e224040c299d10b1a7009674408b63e4088cce2896c049b10a0f18196093cac001006),
(0x56012e010c3c4334198660cc3c1e0060cc6000,0x22d20300648100e40440f40240862122300a403801805807809810c11fe0c00e00e113202590de2398b08b04859e413a1cf241b100e441c60d409c191c647360854532384508b0c458e45001606),
(0xaa012e01083cc334198660cc3c1e0060cc6000,0x40900901803204201202205a06a07a01c00c04a02c03c08608ff06007007181ca41a04670630088c524867620ef71a008b4b21b887944086aa0e20da15212788083748e86c5208044354220925848464820cc7289cc315710be40808c5602070a17178c8e6c0ea9262800140b),
(0xd2012e01083c4334198660cc3c1e0060cc6000,0x20320100640840f40b40240440e403801809405807810c11fe0c00e00e2321c416950a818b08b04859e4150c89105ac744083c60d219c590c838c1a813832384508b0c458e45001306),
(0x60666067c0cef0078000780f3c1e01e3cc6000,0x9458b525073148383c41734001200f1181481881c91a00f00b01300700301701b01f821801bc198a071d029058d5452f1919258205320127304b3b441034642c8c9729311841013d647c2325b0881a4f07c52b612433a92a8c0835c9807ad9181d0a9240f8a5505b067201eb8b20a49c6803c01688832a8ce4a551611e092c70010f0d),
(0x2e01061f0c3cc334198660cc3c1e0060cc6000,0x22100662e00240b62300840f403801805807809810c11fe0c00e20d49009a40c98e1a0f0715f1048cd41de08b8c42c0662ac107850261c016092a290cb1bca60410c72e2731591589f28002871e2d1be50011e62c56c3c900818af81d0b9301100120a),
(0x1866019ec30cc0ce065e03c003c1e60c0c6000,0x42219201898200c88a01e80300700b00f01301701b81d801b418c829010c8ac2782925735f2044c5300304ada27a80b63c2521862814cb03e0250589526112b407799cb600c413e501862a4c10d049e7729302b9af90226001109),
(0x3819186730cc0cf0619e03c003c1e60c0c6000,0xd28012d4910807203205202206a00c01c02c03c04c05c08608e007106532c0e68941625497b630048a8718ae9018a145ab299b272591581483be0a492430458b034442c8c11ad803104d9386120c0b41da263c283bc0322849804e81820f0a8444bd078292490c1100130b),
(0x61996067c0ccf0078000780f3c1e0060cc6000,0xc40f40240a40440840580380780180980b80d810c11c00e00ca6702480b04d3906d04847521c13a00b20cb0639e4181aa49c48785497c18b1c8808b5c04106691447004623b925511a4180ea4b60e13da0710a240ce6081076b16428de600110a),
(0x6e013e010c3c8330198660cc3c1e0060cc6000,0x1a700e40660100862300f48100240444300a40b40d401803805807809810c11c00e00d49038445c9a11a0e32b9b17c080035cf524ec40d67411d1801ed1c8c5606515c00f125401882e935644a80c734321116f29810431cb89cef40226731b02ac0c2a92f119a100170a),
(0xa819381920cc0cf0619e03c003c1e60c0c6000,0x1899a41e35240201488a00498201e80c80881681a80300700b00f013021823801c0194ce52c116c1891900f62d12385a3011ec59dc81354973e306a00690c804302f91d62614cb105c36c406724a06c570530c5638515c0019292e8bce641410001709),
(0xaa01601f803c0f0078199a3333198060cc6000,0x4a307b9ac5a928398a41882000e02d005499460f7358b41cc520c410006c154031941e6290620b9ac5a92838002e000ab03901902102502d01100903d00e00603501601e043047f830038831054e02643899b23162f808e1522483c5f01948b325469002f740a2191d15b0480b64532a004c4f20bc64039076c42b620eb041e3311854316481c111be462c229520477c8a65020f0a0493a0ec041e33116503120c),
(0xa819606780cc3c01e00678c303c1e60c0c6000,0x31728c1ee6a928398a41882000e82a0640e62e00a40240f40640440b40d401803805807809810c11c00e20d077c92a2446082c0c7b9aa224c36b8051057260cce299a20b06b881497c1075c580901ae598a34902c53166824112be4323c1259dc8834c5701890a9b1590604384f91da120c085bc30134ed03961219ec10ce81820f0a8444a54c040e64162f01120e),
(0x60666199c332f0078000780f3c1e0060cc6000,0x3930403104502900911401102100e01601e00602602e03603f0430037835c592524ef402107c92b60a212a907045cd611651a551931638100f73407314722050d7004419646385cd008c524867090606a927122216b8043a0520986d038851206730401188ee495446a0ed014c460dcb00140c),
(0xae01061f003cc334198660cc3c1e0060cc6000,0x128c1ee6b16a4a0e62906208003e0d60162e5183dcd5250731483104001e0570081080c80480881681a81e80300701480b00f013021823801c41a9240484e5b4615b002315524bc200a84f58cc44b0a67c0e85c580925407906c72c4d4a80d62c92185ec12e412a62a018095346459de27390d240e088df22996083c480b0e83b41078cc4714a660207121717a0ee8bca33101002110d)]

set_option maxRecDepth 9999 in
private def d18_12 : Ds := [
(0xb819186700cc0cf0619e03c003c1e60c0c6000,0x1cd9460f62d4941cc520c41000801703206a03201205204202207a06201c02c00c03c04c05c08608e0070063011eb61dc813483009075c98f098ad9394c8ac09315d2031428b56953e083ba2d0496c010416c9e5180837882d42d8720deb41da16400f1901269d68830e81820f0a8444940c33dc15096d6002d2986e2096a4ba2f399050418b69483704cf00166625c1788ad01120f),
(0x1061e01e00fc0c335998663cc00201060cc6000,0x2100900600e03d01601e02702bf83003483604468164b4a801130c95024b816040b9e353522008306494032c894a82780cae3088470d095364081d820952a04970310701254f901c1000c08),
(0xb401aa01803c0f0078099a3333198060cc6000,0x1481680881081e81280480300701a80b00f021823fc1801c01c601214e2438c320dc25b6018b0020b8896c071500417114d88e0901d1182c86616431918b821b1048e62c22a12127904835c5887424038451824c450e45001109),
(0xfc0c43037811e060390c01801c0f0f1c73b80,0xc7001ae58a70e20d88960c31161180b5112058800c01402403404604e006806a291b24012f31d805c1c3344e11082383a3262de0701f1088ac2286313220741f25848553509798123a507534cb2ca04001507),
(0x1186607803f000cf66180640c83c1e60c0c6000,0xcf04600e41040259000a40640d40f40180380580780980bc0cc00d60cc559e025012c099c55316093609041ed09865209c53402c5be407082244804641671ad814c0c772045814cf105c36ac10315c25be400b0413c00463d68198ae8296093d2c00130a),
(0x6066019ec30cc0ce065e03c003c1e60c0c6000,0x4a307b9ac5a928398a41882001000619e2721114f00640f6290044c104501140c40380580180780980b80dc0ec00da0dae928c53c10248c80888eb93c2883c11325726154b6005028e44798c50c18b73da202d80094c490de220d7109d887880c58051196417918b79483804d10412552c0e8b4cf01150a),
(0x181e6066b0cc0cc666180700bc1e0060cc6000,0x398b820463802164001900901103510c04500600e02901601e02602f033003583919857090d3ac2a48db00062223d2a0360f148238a40e6c141788715b24441c50094695006113e506900d7442a2bcc24b822914c9629ab0242a2b471209c41860a4b1eb1020f04489448e35240351de18889000160c),
(0xd601ae01003c4334198660cc3c1e0060cc6000,0x878638a1805aa0916801202221807a00c01c05202c03c04c08608e0070067190288a4a06c1495b1af138320045182cc460e454a80c6bc520adc9500620b64e591078c1a4338b21812a1348c1adc1701af1a50c391462c22c121679042262e065453228c8d7450a8024700140b),
(0x15500ab64319030782182cc4cd800208440a0,0x6248b809853c01102d02903903d01901d00500d015009021043047f830038036a4231022492d8112405331ed92de572ce69062803cc811cb00c9c071ca33222493c0f339672c032401c8310a780e4f015e1388d144960001508),
(0x35100ab64319030782182cc4cc800608441a0,0x2251cb08d02f18710c06e00e40b40a40f407405401403406408409410c11fe0c00e00d6113d208964d311884a8126c0e37956e09a2790808710c3040b251de509d668ba42038e519911249e0001706),
(0x134100ab64319030782082cc4cc800608c41a0,0xf5092092837007a67002a03a00a01a04a04203206208608ff060070071941ae5086b7912c00c41448866b0880492a69e03400a379d2a699cf300282ae4271ccf5b82081e42291884a8126c0e37214f18205910e91198b0c9b0280a1788c08a6475b8e32a8117c88800130b),
(0x114302a964319030782082cc4cd00040cc41b0,0x350393248bc60883803d49001501d025021019031043047f83003803030e9510cd1206533c274080b939071b1c09194520c0a63902235e71056d3024c8152773d454487130162494208be4d3114c40c10749a7304497ae456400e38caa045f2220cf0a16583a4200c874a8116c9cc00130c),
(0x485100ab64319030782182c44cd800608441a0,0x11204c0148dc0109d801e95001c80a80680880c80280e821823fc1801c01b5832452082832381cf228ac30d0f284eb345d21006a61c048ba4d4390f514f01c8c0720c429e0393c0a41d8e04472791e672ce580648020e32a8117c98e001409),
(0x485102a964319030782182c44cd00060c441b0,0x8182201b46040291303983b002103d00d01532003901902501101d006043047f8300380341dc6191ec2a807039e4515861a06c3a5448b6480286c41012745a732de2282498382a41d8e0449278dc8310a780e4f020e32a8117c98e001808),
(0x1180e67803ce0c38e1c4600c001c0e70e073b80,0x14c1f100354700c5c918100480580280180780980b80dc0ec00da0c804a8c53b1115948932d91849405900c314490c1405b20a304a2490411b80f921b03b9a838c4a7a641001206),
(0xd190a9913310cc78001e03010d0660c0319b0,0x128c1ee6b16a4a0e62906208004205e018a48281346284b00090397b453c6244bc0215300315b802501102902d00600e01604304700380341c0d5887223024181ab4164651c0b731a251d2f098ae90151241e91900d499123a8ae7c22a2852261864035453c90933e2e3060969592845ed604d22b85183dc209a456b00323567304a943e0e098ac68951011a0c),
(0x1b810b991c3130c66001e0303c060060c319b0,0x29825a45400ca4244601ebda01881cadc008a1e01680481281080300700b00f021823801c419d06049c3610af105ed740124b223201ab4964642a2d929f018486114ce900f01c5e87c22e908ac33423201a83264a3950701923749eb218af6a0f11c1c02810648ded71c811314e802297c864028c55c5276a8226ad301c58000190d),
(0x5e010a9913310cc78001e03030d0660c0319b0,0x23283dcd62d4941cc520c410008401a33050053178012032073040f6897807a06202204a05a00c01c02c08608e00700620a1b281de06442201dcc6c90f5882d040a77222f105103b592702211419143cee6c8a64c94e1c08078c8d048a851e265818752424138605246f72ca4618c57b54980e2e010604a0e5929ab794d04b9aa8824209deb635d14010d3c8221c080894c06a9c38112f105ac3a1eb84403200c86a62a3948329d498ada6020e010dab8b081011513),
(0x59810b991c3130c66001e0303c060060c319b0,0x20a1e700a5ed22f00640f40c62900e52d00450f00b402409408401803805807810c11c00e20ce82824e230667b1607284891d215492d088901ae241a6403a8d15a10702dee2492660064418a972da7105ec6a60a744116aa41111e34c00b61d49711021a5605206c904e42810648ded71c862bda83c07170083024ad44566528226ac101c58900190e)]

set_option maxRecDepth 9999 in
private def d18_13 : Ds := [
(0x38189818c30033c19807833030381060c319b0,0x31c3603a2022c0229844e11a3462de00881aa2201681080300700b00f013815801a41c22590109728c702d83735e7208220c240729898b4c580d0751131025517c8266160229a32021444c0e4180cc79d285952a794411c08c88c8f6194092ca9001709),
(0x840b48a164c190306626022c708186080319a0,0x4580148168d030424c00280680a80e821823fc1801c01844942c0c7c1a76b202306408a92968811304ab831220b4eb81588031a911a20904b04b586140122862471caf1c5524010f185c082e443b1a988445918106a590298321022c4b446882412c0647a8ee8164801d0e58df10c880000f0d),
(0x38069806c300b3019800630c303811e3cf7800,0x7083400318bc0096c053003974402d03500600e01601e02702b003483844d20214e494e7440ce04971694417824c234695a931794c460e1241c116b8b232e0208daf6116e480e80418674a2b280e8594ce7b62c5262f20cc22c24324601025aa7b9491be11098442844f6112092c6a00130c),
(0x59811b811c3130c66001e0303c060060c319b0,0x2d8bc02558c01180c02100600e01601e04304700380341c06638922adeb601ca11e4848403220c54b96d3906d498b13aa0029066534f0402232360951a450440323569284c75106d894c992810000f08),
(0x59811b811c0d303660118030030181e3cf7800,0xce0c900840460e12500240c60a12d18f00b409401803805807810c11c00e00ce8030ce4c9657a0e05bdca924cc525a0914480c4cd106232264a040c5548088ba09394ca6a0f17c1200894080d245c5a16c44551003824416a89104923809a1512009247100150a),
(0x20669866cc00cf066018070083c1e1e3cc6000,0x9019100e40a4024045a500d40640180380580780980bc0cc00d60d8b13c832c4c19292043a06915b1315ec41c520816839a4f5a62a2b16c0be432c4c22044f198ab6918041df12a58a59807299017a58a02ca67ac223c900619e512160904ec00120a),
(0x895088b15410c36061e02800cc466080c60a0,0xe2814027803247824046002a04a06206a04207201202203a05a01a00a07a08608ff060070063521e9249d138083038ea7a5885906a71d2f5c900089af2810c91cd08b54593dc832464021697c94e384456340b7c8e6001907),
(0x2067de01433103378000780f3c1e0060cc6000,0xca0601c818c5e00480881081490e7c180300700b00f013017021823801c41a9207902e92c627a40a5b031115c62b412121e7805076c064344a0931eb04546716490804d524a433c6f5818a496260b96c038c54a14f3b9514bd8400e4b001509),
(0x6199de01433003378000780f3c1e0060cc6000,0x10b00244300c40440840a4064c100e44500380580180780980b810c11c00e00cc57824b12031610606a84e91d21941a2298911a027401ac33a4459422836261bc92281cd414c460c2701d0e32daf215832360e38a41020227c4a65412093d8b8b946914095818e2a1ed498e9029e41ac4c704c501c415c10f68440498a38a9af00150e),
(0xe198e0663c00f00f8040780f3c1e0060cc6000,0x61c12488421c11400e01600601e02602e03703b00368373c2731468209ae6bc4629243385cd79cc51c881439af1882891cc4735e441c52094657980d12067705cd7a04524861321e7219a090cae000f08),
(0x987088f0550c0c2618198300fc5678a000000,0x7b08a48b05a88b860c00d0217243b061049413813c009006043047003803105eb30103938853347088241711b14b1d01be455258a900f01c50b08805590d273c71838af6a49251a30791cd6164a3460e7a5a6648aa001408),
(0x4187088f0550c0c2618198300fc5678a000000,0x12b08c1ec00840c5641871eb22512322f1e10ec06d12520822b1cd04f00e40740f40b403402401810c11c00e00ceb00d4c14828490c5900317c062531e88c0095b6506c4aa491c66482201564349cf1802f12906391cb104ee580af90d06235e30c4502822d824c560d449082f598081c9c4001e0a),
(0xaa060604c0c0c30660798a33f1580000001f8,0x1041160b22e0055c51c61671ab05005112e23021100f402401803c04c00c60d2d0296e148256106671df15c90520cf032171915e323971796123306439a0f2c64b410708ade8748ec001506),
(0x418709870550c0c2618198300fc5678a000000,0x1178e50f31148f69070928760b20918e48460278f6007a05a01200c08608e0070071831246c8aa78c2230de092cae236054906e648d100563788e66208113dcb018f2222301b0c44be456c60c225af2c943001607),
(0x890741870550c0c2618198300fc5678a000000,0x3dc00cac83d83920d824645c41e39a4480c215201280a9ca1d808601c80e81e816806804803021823801c018446049e540c8e8b4a920dcc51a111c0ac498e46c822791c059648336254906e648d0311a3006028bcad811851bd32344417acc040e4e204461bc055c9c4001d09),
(0x319e10115403300078798a330c060030c6000,0x11411645800494200aa0a00c80e81c81e80881280301a807010821823fc1801c019ca614a008a1212006e785885a84400dee0b10a588413b8c08be454082679c11748a8001605),
(0x2ae019e000fc1f3141981a030f018183008400,0x108209da360022814c1211601ac5001881e80300700b80d801941c6007046a93c4420c2c844ce28811801430ba4f209ac19dcb33ca4010708b5c2606404a0e6509722802531d0d584624b0830b630338a20196d624a440e473a1212981252c494056a399e5100a64258b134323adac390a093c6600120d),
(0x86601e183030f30f98401803301801e3cf7800,0x9460f62d4941cc573483104002204313a1e3ce39e00481e810c563d200cb2201481880700b00300f01301701b81d801b4190605082b4b22f20c11530520a566281e83a64a6416c0250721471318a03b16f9412808892025cf68d51736411208780dcd844413910f910604ad8190a2a014cc524e343d605a9812162648c411921153520735c18be0440c4701160d),
(0x2a6119e170c00f3061981a03331980000c61b0,0x20d0024ca00e62c12f00d40840b406401803805807810c11c00e20c830312e3ad0f69071641c76a1f20bc514a90e382083c5ec2080190c417a5078155101d0f0448260643105ea41e054c40113e2952247041070822f310a218c917b11003a4700120a)]

set_option maxRecDepth 9999 in
private def d18_14 : Ds := [
(0x29871f8173003cc18600780c00c0660c0f7800,0x1925c60f7354941cc520c410008803f02f49160f09068032278042a7805205a01c00c02c03c04c08608e0070067021635058d224226c80770e0b4292f044a460e462980e525716b1e5332204b9f25a907024645c981520e958c2a1308002da733029438a62c5ec5400e9254900cc53c50b788207106b8350f01130b),
(0x26611e614cc0f0c606001803301801e3cf7800,0x39e282456008b1e01c81a81e80481481880300700b00f013017021823801c4198a06a0ea9256e62de091c861c50323e4112e0c044a0619e84b94b398a04296d9392c1bc808058e5c44c580683a62433c8302c415458978c8f8844c92c10001509),
(0x8b8101f940f03f01e0199a3303018060c001b0,0x20b20c00940d4c100262a16d00f406408401803805807810c11c00e20c0862d4722465794cd0444351241191b15b0b2301c0191a7599854380321cc56296d41d00330899156320c0b321b2614e5301aa08e24388c5029a13c5231082a880d06c92500130a),
(0x8e6107994330fc078001e00c00c0660c0319b0,0x45801089c34e004b4a19a00300700b00f013021823801c018c80698a891d4e1900a299123b5253014d1be4b7114959cc560d0f020e01ad8d4902a5240819172618e7400241b22b4b58112d07825f10082c881106c967001009),
(0x86601e18f030330998401803301801e3cf7800,0x7a022012680032a08052a58062e5800c01c02c03c04c05c06e076006d066281e83aa495c0e8648066bdcb280644ad822862a20e2d10572601c38b887604026ad7163883385006b171221c090ced001407),
(0x83300f0e801c6603c3fc3c18060c0c01c73b80,0x1b11c40095240a80ea00180280480680880a80cc0dc00d80c0b54523308e808462444095c9ca0810e58d3122847336052301193c620ad288aa4e0016a0a5061c5e2001006),
(0x1815500b24c078068612006004c06d84c360a0,0xa6917047914847003a00a02a04a04206a03205201202205a06207201a07a08608ff060070061115ab439f2601050c80b6a6226204b794326c1808a8e96c06833e4a4920332e3201c833bd2a72e46010667280c7c927001907),
(0x1815180b24c078068612006004c06d84c360a0,0xa6917104914847847003a00a02a04a04206a03205201202205a06207201a07a08608ff060070068115ab049f06048352cc97b247031604850490c458c1aa2c8e979909228cb1c187900643bd2072e4651066728ec7c920001a07),
(0x5015500b24c078068612006004c06d84c360a0,0x548a6857117847803a00a02a04a04206a03205201202205a06207201a07a08608ff0600700641998a4b972381108bcab509a99202b794126c582845127a8a74ada92194c1c167900643bd2a72e4600c8a798eb74920001907),
(0x8815500b24c078068612006004c06d84c360a0,0x83c2381bc01d00501502502103501902900901102d03103900d03d043047f830038033aa06591a08bd263a870882446a4604b0e65b82a2142c720526c5602890d6060e92c0321de90397232869331408ae4720c8a798eb74920001708),
(0x18231819268078068c12006001c0eb01c73180,0x5bc81463888801d01902901503503103902d01103d043047f830038032154b301ec91d27328b1802446a4ca3c0896ca20294866292e5c8e0524c4844122a0ee7c031694723894649630048883b9ed1c220904e2001308),
(0x50231819268078068c12006001c0eb01c73180,0x2de4444122d400e81280a81081481a81881c81680881e821823fc1801c0199474b5058901083da70ba2550a47328b1802446a5492920604567939e0385a481462524c4844122a0e52198a4b97238146496300488838c4b7b01174901001409),
(0xc0231819268078068c12006001c0eb01c73180,0x2022221c618e16f00740940840640d40a40540c40e40b40440f410c11fe0c00e00c416a1c08324f1a8c93a20569251189a87064c8bc0a29de9241723004173583821f2028e64b505890107b8070889028da7328b1802446a48553cc05ba493a8c9242209150700160a),
(0x2a183860b0c11031600818c34cd801932c61b0,0x8c14f22c13018d00c4900114094065c50ce001803805807c08c00ce0c83025505c9ae7906b0494d8258e3a230089d2515ed02d262904360464029ab849c9641e05082341131180906a54172df1105107964601ce88b846849412a0f133c2e9160200130a),
(0x50235019268078068c12006001c0eb01c73180,0x40444440c2d43d62ca3d400e81280a81081481a81881c81680881e821823fc1801c01c6084b54b38a464988589c1062a4a844f2334af4262a31e4d4bc88828c74b50481411545274408d92cc52198a4b97238146496300488838c4b7b01174901001709),
(0x88235019268078068c12006001c0eb01c73180,0xb81bc01d7a880883c88802501502103503103902d01103d043047f83003803290cc525cb91c0a3912f29a1102d4939a51020a48148a798eb74920324912a990900e112dec1c1d240146496300488838c4c72c117c901001508),
(0x4309005717806605b020381826030061c43a00,0x53096107801ae08908052c7806204a07203202201204200c08608ff0600700663a24c2a62b01142098608ae4f4bda4101d11c8a15a9233020291c2208d2b038d26a8225b54093e26189e120c116c94e001507),
(0x51210247163070c58620186038080064d061b0,0x105105803a66802207201204a02a04206200c01c03208608ff0600700620bd4d045723154900c4b64485085a2314117c96e20d4c5a608944032216c041523a50c390c09260e19069330113c948001307),
(0x57420f17806605b0203818260300e1c43a00,0x41a41e14c3903d801a81e90e01081881281c80c808804803021823fc1801c41b9af1903111640105ae58c897c80a480cb09e4c1896a48cc088a470a0ac80092345c72150d6020f91dc5231e8041b23b8e86400689649208234ac0e349aa001509),
(0x79422717806605b020980c23018264c301b0,0x1ec16816d20f00d40840f40c40640180440e409403805410c11fe0c00e20c226adf12a80e939af10cb20c4805a407128d1414241a1ac041f23b8224b9458be4b00c8c7a0106c8ee001406)]

set_option maxRecDepth 9999 in
private def d18_15 : Ds := [
(0x58210b818c3106064198620c20c06603cf7800,0xd62f1ed00440c40f40540e40840740940b401803810c11fe0c00e00ca7325e092d4c694cf6ac104c987191ca140114864a6a486882033c9aa498833c0a088c8a8b82d12410089cc0224f81162405ee045721b0e64b5658bd520090e0ad8478e4000130a),
(0x52214381163060c58623000320c06603cf7800,0x4987186206a04305b453c01900901102d03502903d01503102101d02503900600e043047f8300380300c8c5a4450a14c0888e041237a031809637a1a62306412410705481810c5a42a11c863bd4d04971714417b2307100d91ccd5b8114c9e51040d221d17b063246081298b904830a90c8a602008237a19174080001b0c),
(0x133c0800ef80018700c40c5e078030301c73b80,0x1e81282280681680a80300500900d01101501981bfc1801b0195c459812844ea2920e5a8f1348031052c6824f5a062522216bd8b00c4162d499200d001105),
(0xa81826608cc1403460219ac000d861932c61b0,0x3d831e01499602299c38a012aca01680c80300700b00f8118019c18c04829cb8bd2c20c0e7c13252d862c541401c911ce8145f0330a1914c1520ed7005141e2e29a12605420960d5a1e73000b0b60f310a219d113082e92a05001209),
(0x2f811f813f017c040381c0380e00e0e1c73b80,0x16ac224801a812b5e41a00c80300500900b00f011015021823801c01be11910c2685c508c5274570531f1742420918578cc42b407821ee4ad4c02123686474a1a75a8cc248070250b510256b12869c0a2b0c4598a46a5103be40001309),
(0x91e189e1cc004f0478281a0c30c781830319b0,0x10912a1451e116d18e1e308f20c001803805807810c11c00e00cc5780645a8f261c0f5850649582021e7584c96144802de538582498c56010752c72784405b92f8a0ed1052b41e2f6c8003a1e5308615b0645322e048cd825b172c5002a4100110a),
(0x88998619e0001cc0f83019b03c006060cc61b0,0x73000963413c01978479403d00600e016043047003803315c0830480c4f1341c860921915093b1e02164330c8f01d0a62e498ba01934ca2b0493a1e629023600a60a1d0031e28882a73c0d34565315078b1f2026020b9508824b2b528331e788e450082e818ad92c11000f0c),
(0x180066618f030003801d98330301801e3cf7800,0x45cb00f41040640841140240a40c40380580180780980b80dc0efe0c00da0c83882495898e52d8039070720314aa246b8120986a1a485889a1038838ad497058d039a894565218ec001506),
(0x4a0707878c0c0cc6079e02c00301860c0f7800,0x128c1ee6b16a4a0e629062080048058079460f7358b5250731483104002302a03c1a41c30a3ce2de30201a80c81ca1e01089801281680480300700b00f021823801c41c5f26b20732065104081913252ce5341cf6480d8ac20111cb3b1091b8a65a9300b1a020c0c409f259c241bd883c02b880a683dcc881b258d8b215e188810021709),
(0x5807066780cc30c607998330301801e3cc6000,0x1cd9460f62d4941cc520c41000940b00f1941ee6b168398aa49062080048048277a489483801153488c03902153c01903100900600e01601e02602e04304700388362de08206e248e6281a14ba481290783dcb8824d60c805304f925615b00f71c7020505301283862a7356c039e70c043420f07b9910364b021608),
(0x100666618303c033819d98330301801e3cc6000,0x881481889600480300700b00f01301701b81d801b41a0f27b1b08996e1052091870228b1191ca4adec0340951483788d108c040ad8a8262220e2b525c1634041c5c952e4c03471710ec5012d5b1716906891c0e000f09),
(0x4a0746078c0c0cc6079e02c00301860c0f7800,0x81c5bc03132c82c43c0118b002549c02113002d00900600e01601e04304700380383e32190c86b0e97014530a415b4221a58b3b90400c8f8ad8891c1020df041d726022379010431ab89c6c590af0c44080c8f4320091d71001608),
(0x5807406780cc30c607998330301801e3cc6000,0xc720914f00a40640c40240180380580780980b810c11c00e00c8303c4b4c941634c58b8e99280862c6083c28110e91a88d786020452a8c9f0290cd1a0e06b166815cf4a80f31471209a62b62e42a4901ca6025070c54e691e38254c92c1100110a),
(0x4067181f80cc30c607998330301801e3cc6000,0x7365183d8b525073148310400260203380889201cc5201081480c81880480300700b00f013017021823801c419060789699282c20c02525925bc25301ae3a60a0a18b1822f0a044395c031d018096d29a0d3a1404c9c7401cd2ae0c7982201483728cb499c5041023864d011309),
(0x8619406780cc30c607998330301801e3cc6000,0x20d00d40e60900840a40c44b00662100240180380580780980b810c11c00e00c640052a6496f12d9091d03711f141e2d641cf2ae4323c124ac4c828a6745a70c84040c800b169929e23a00e6957163cca481a4196060bc834ac01831ea12d83041e24048700150a),
(0x118060798c03ccc05e000630c00e0760c0f7800,0x70432c33434402159c8bc53859402d44401113013803500900600e01601e02702b0034833a192009e44ac232002e69e488898b03c48848c13a54f8c8a772186525f141ca43324951e2c790c34150703c836296188c9172140934e9001808),
(0x54074a078c0c0cc6078e02c00301860c0f7800,0x881a99428a4564183ce2de31e21e012a4e01c816a8e01080c81481880480300700b00f021823801c0194cd901d05c549088e09248e1a1507c64741865690a65312082e4d7012a2882d5990e3a0927c42d10e041bceb0c04860041011cb3c869620e0690698a82f001c09),
(0x58074a078c0c0cc6079e02c00301860c0f7800,0x44619241801499635e24a21e01080ca4e01ca8209401281680480300700b00f021823801c019d1253e026a47120d1200a0c89c241804c5a24778422011485c8693be3091d06215a353531718f2400b08b5e7418855494d28227321d04a0e0690698a82f001909),
(0x100666618303cc03e01d98330301801e3cc6000,0x85888804208203222801200c01c02c03c04c05c06e076006d064184126262a12c830444a5c9814c5cd92547221e3524a3105c4698062bda83aa49039cd4c4cf1a08a3b9af3254891e25001107),
(0x865012b0bc09b03d830604100c860430c41a0,0x16810b14e1e920600456f1ec06d00940f40740e40540340140840b410c11fe0c00e00daf744018124218827639a6796405914e4824f820645a5ea1c9d0400a6400275895260c8a725717c9004a06a596262480d0bd8e044f218949598688164400d44401712c9c900170a)]

set_option maxRecDepth 9999 in
private def d18_16 : Ds := [
(0x2119082b0bc09b039830604200c860630c41a0,0x1071170c4883813086003205204a06207203a04200a02a08608ff06007006111dcc045f23358531e51009090a92642cb21c2205a4aa40e24348063b2202c0524054532d0088e474b0e2880302c9a6001407),
(0x118908270b0c9833c1b040600c0e06020c61b0,0x41445445a1dc31e40c01a81080a81c80481e81681880e806803021823fc1801c01a54b88c8280512191e97020a935611254c044eb3212850c2b912020292892c448c00173db0298921822d7181079467891a67b1c581e51034ce3bcb264220001609),
(0x210708390b3098c3863018600c0e0600c319b0,0x10c21600ca0e2183d239400e81881080a81a808803007021823fc1801c01ad49189110924020d2c5222732c0629e201c9ee230224bd4b83a4801c8c88072515065a9240a243888041a58a044f25a0871c40c5164831d86880b0249a3001409),
(0x218908270b0c983381b060600c0e06020c61b0,0x4a307b9ac5a928398a41882001380c4456f1ec1e90ea0ee00a40940340d40540f40240b407408401810c11fe0c00e00c2291e255310b3250a205721c0401900973d1052da629e4c1362e004834bd4b83a48004494198a3ae205914e4824f8a06a4910b0c043880645392b83e4800449629113c96001150a),
(0x118909270b0c9833c1b040600c0e04020c61b0,0x8842208288b41ac3b863c03501900903d01502d03901d02103100d006043047f830038837b9a32820b91883229c9049f042c4191d2a30191439ed814c490c11699ec716478440d338ef2c9908814b010411c5c84882b2a9113c920001808),
(0x212909270b0c983381b060600c0e04030c41b0,0x6af48f6003257057803a06201200c05a02a04208608ff060071067005062a9a27306e235608164a7bdc45b4722c6004ac04128717a0220a0a702cd2530414b1688964a0082a3ad112c920001207),
(0x55902b91c308cc1e61818c3040402080319b0,0x42a38678c4075105067114857806205b13915906105916007207a03a05202202a03200c01c08608e0070070939a112e2653c0352ce4315c84906b4b0aa3c8c06c5d02c82c13d6178a4e6a207044605b12431daa2b84193daa8a41020d87595099180419d2c029724140349d644302a28c8b3240c448aa001d0b),
(0x16184c1878318b00818019030cd601efc08400,0x878042980d1846801206a08206208a04a03a00c01c02e037f0600650641ac2a01526638411c1c933ca4014cd0a20478d916350b314045406d5b0862aa4040e0f8a045048e1334cc5c0a488e48001307),
(0x480b11a10b309883c631004200c860680f7800,0xc18b29150360013110751068022b2005206a04a00a07a04206203a02a05a01a07208608ff06007006e6bc26048f02880173ce25b0c36bda0588258198e01c4e20daa0b1041a54c440eb901484c80429ccb180671208e4854c0358f188ae49c2d13d8e0c8f18012852cc523c710106a49c1062c48105c36820c93ce23b1a3045d22056a018642c1c84a08a3a47264560001b0f),
(0x314121a10b3098c38630804300c860680f7800,0x42517b9ac5a92839062098a001380206de912c12f08b16e0ea00d40940240e40440540740c408401803810c11fe0c00e00c0111ded1948c746121a561209ea1c48b1054f49e0a492005c8d140c834b14881e4b02cca724127c1051902a61e288080111dcc045e32344161e046c41219067530114c84801160a),
(0x80f31a10b0c983381b10048030981880f7800,0x128c1ee6b16a4a0e6290620800500216163c5a08a47b00198908a03a862402502900d03500903903d02d02103101d015006043047f8300388352126082458896f719b0914805c4229410a2246759c0c6846871444030e8209a928c220a54c440eb900a6539208be485a92642c3111600011b08),
(0x216131a10b3098c38631004300c860680f7800,0x23283dcd62d4941cc510483000a001037158f4807a77001204a07206a02203a06204202a00c01c08608ff060071060604a43bd0d10c8361d288a85200820710ed8bd831046f3b22d8100b518034b885822241c182549670c44181c8f93983011407),
(0x16184c1870f18b00818019030cd601efc08400,0x5346c06c40250398303c47448ac02d0450354c002901d00600e01701b00328320d40939826ad203be0b425ac544418480f338b14b8095046f59c44316305a04c0c9ac6a1662808a80cc562e08244726b16d194ca9010429a305b44c0c9041858e49945100a68458d12c324316d410ca9006500150c),
(0xab140718f18cc0998981c3700186080001a0,0x4a307b9ac5a928398a418820015000d465183dcd62d4941cc520c41000a4002aa808f7013043044060881004a82081833014043907023034001202a03a01a05206200a08608ff06007006a32dc32c4322002901502748cf3a44e794113c8c13a1ed08203925862adc354032201c6508a08a64b09d036859079240021c07),
(0x2a9140718f18cc0998981c3700106080001b0,0x46507b9ac5a927414c32082001500054d6e1af0c40470a110404520f0e100940d40654d0870084850a410318b0e408608800440540740a40c402403401810c11fe0c00e00cce508059262b0a0ec9348183c03718a95024282c2532a4b18a01010417b8e989648040642a0eb499b2012306),
(0x82b15811e31e3002780784200ce66600c4000,0x51051803d82422832822c00932c83403939001100502d00d01502901d043047f83003803089ee28203918e23bdc5044723058651da093e2b28067120854854e299ed3820a909841a5ca040f25a10451d2393a2b004451bc10748c7001808),
(0x67819e0c33033099858630c30180060c319b0,0x25183dcd62d4941cc520c41000ac130c204261918008201205206265803207a00c01c02c03c04c05c06e076006d0683c9842b40b1992a040c37c82523c095c045899411062b6b9f2041915840d3890f7310758cc0691cc2b171409a091c2e011407),
(0x386126610cf0cf006618630c30180060c319b0,0x39b2845ea4b164198a83882001580e185d26c60f62d4941cc520c41000ac04cc207201313805206203206a00c01c02c03c04c05c08608e007006321a4049dc82a9070196c1c88f281ab4bc45719815b00f321b2114ea7262d10e4400507248058b2033082e7b4116414b5b00f31428134ef08a005b8f16b18b7c1a13c900114c301d096288b02110b),
(0x67819e003f0333999d8630c30180060c001b0,0x4a307b9ac5a928398a41882001600619e300104500c31e900c40a5850cb00640240380580180780980b80dc0ec00da0c0a4c0a11888678c88900ce534e54a81010492199eb644123bcc17218b3c4a1409a603168898ae0b4e0105eb52625640083ac662b88d6016c8bd0d04827731607a0e1708d101150a)]

set_option maxRecDepth 9999 in
private def d18_17 : Ds := [
(0x186706670cf0cf007e18630c30180060c001b0,0x39b2845ea4b164198a83882001600619dd26c60f62d4941cc520c41000b000cce06206a27802207205203201201c02c00c03c04c05c08608e007006b601e111e48334416ad497958e0292371424144c0088ad5018e59921101aa4b24b338643c8058aa083316f048ed306080804d2a969799c8392402c5901992a019a22486e0ad803882f2a1a6280e67b06222169028a4188e171805598e80904c1b1606a0e1808af02120f),
(0x1f81007f071c1c70e381f83f0fc7070e000000,0x3d48400600a01201601e02202a02e03603a04304700380341d32530301016e7b410595849296a64007721ed4948600c4e3b62152d8041dc16c12310411324879158b82909781b2394d123dc30064d001008),
(0xb801f00100f04331e01818cc0f07866cc001b0,0x1681c80701e80b01880301a80f013021823fc1801c01a54f938eb88808299b2588702002e41e2f51243024e87458354920220e91bdd16414020dd23a1b060229505718024f388225a650045e6520ee5122083c72000f09),
(0x30f030ce7e01e070004004781e0cece0003b80,0xa81280680300500902280d01e81101501981bfc1801b01ad48884491c1a029106839af62409416408362c2386151a206bd8b10c413ad809194d001005),
(0x162115811e0d98c301a0180c030c0603cf7800,0x1661a62062261cf00d5a900440940540840740a40c401803810c11fe0c00e00c83845217a1b2146033082f5b48e8c02620dcd589e14080322d8a8a5a323d2c8960802504604125344368c8f432078a404185a944590100e67b9858aa4d01cc062d4f935c520d30409b19002208d6944550200414c1045c64018c884c44c8024100150e),
(0x2a2115811e0d98c101a0180c030c0603cf7800,0x251839eb5358941cc510483000b41009728c1ee6b16a4a0e62906208005a0404b84a2f720e629061125ac5a8002a00065c2327b8e8298641242d62d400148002ae1193dc7414c3224416b16a000a8000d6d30b3103113004a07202a05206204203a05a06a00c01c08608ff060070068191220b14d881282342092d82190614b11068a201912194011434420a51222e2a80c830a1a98b05001ccf734b15c98020c298c01243c420a5102022a1c8a66ad8782a4f01ccc534b15c9e005140b),
(0x402b15811e319a03062060300c08606f0311a0,0x11941ee6b16a4a0e41882530005a02a054ac4b48386a458482c43480841489042c5a00a80b05a403d0250b402d03501d03900d015005021029031043047f83003803634053bd3240825699e96483040250284837ada6724c86906c8440590c855b90132a08626206c8ea299262c9a81c6006044f730f0549a0491065c4102aa4d7b031102053c9ac3144f48511008ea638117c96101210c),
(0x40a915811e319a03062060300c08606a0319b0,0x118344b00355a442c0254a800902d3b403900d02903101502100601d043047f83003803105ab61e2a83c0051c235b082438033a1cb690a1531af31c11448452b4cf432079240b51dc818881901ed61841040a78844c53cf1749a0001808),
(0x3078879810cc3332619e1b0c0020160c0001b0,0x2ca10e02081080880c81c80300700b00f013815fc1801a4188272c56a825004a86179cd1291041b4aa4824c799078852a0496f1106f6a12e930ea001005),
(0x1866181e3c30cf07e00004008cc661e3cc6000,0x39460f7082d62d4941cc520005c3e00101102102900901903504103903d04500600e01601e02602f033003583800e86bd26544a08a9c838de44c00d0bc832c4c2725528a0e301190701a48444a0bc641ba40889416a40d08a2e30caf23cc590201389a829a4f104e042da20c9a3218055b811829ae38d0f481f0339a7122250452a7c0881b8e068450790a37180f69a301202e298a70c1ec6ad00681ee28603898441a431731ab50220838ea78da84a0e92c40c7ad50011314),
(0x2cf08f30019c6670c3bc3800802c0c00003b80,0x3a08a02a00c01402403404405605ff06006a06732da3114045050b53c69288920954493569321e718906885705240f291a953a4c42c430ad283c8c0508613ad4094126000d07),
(0x1681d60113310f00878079330cd00060cc6000,0x110004a4a19001ca4601e80880c80e80701880301480b012821823fc1801c4188251bd31740c0315a088502641e62bda9044f20b0835b8ea8a648010615a5d154040001505),
(0x2678879810cc3332619e1b0c0020160c0001b0,0x30c59c42c03540c03d01932c02101159403103900600e01601e02702b0034837008f5a19168ce41bce95024e6a1070812313e2a208272c56a825003142d5c14c4880f20da853a4c3a48d195496480f30c8d79920938aa001508),
(0xdc01d60100f10cc0998199c330c1860c0001b0,0x248508718322d0c30c910300e40840652500940c40a40f401803805807810c11c00e00c0f4b028735423c23240c82384ad41d3203e2d1058c035e34292b21c0f624e8509cd08c8d5c60c32912089317a0b2300ee025412bd6c119220c5c6448e0288272bd317410000180a),
(0x33c0bcc0061d98700c40c59866000001c73b80,0x1a08204a74003a05a75008a00c01402403404405406606e006c0620a4648362c400ef3494b230a06ad4c30c4f01da152c0f189cc34423129110b60c580430a5ac04a0a40c4162d499200d001207),
(0x50b02e16300fc038000982c048065030361a0,0x15e19a3c401681881c80e81280a80c81a81080681480281e821823fc1801c01844d400b058dc700c8971985535e1288ee02cc87b6121b98d0c5e8200283b9aa12c651918d5024e824cc521241acc780167495488864c031275188b1a220191ea01a0c93921135002c17271d68505278164c03127321511c96000150d),
(0xd601fc0100f00cc0998199c330c1860c0001b0,0x456004bc230610e18624a012a0600c81081881c81481e80300700b00f021823801c41844981d0689412601af1a169710e07a581439aa11d071b611049812106b2ca2a801a60893079cd22810e025412bd6c119220c1c6448e0288272bd3174100001709),
(0xccc0f0c00662198b0c30c1806000e0e1c73b80,0x4501502d0413a801201a00a00602202a03203b03f0037032900831e128ad24020a7345704a82258c90745ea01480329699220710c2d7b8128ad820980e5346c7ac6262a217c1cd00c417ad4c9340e001008),
(0x1e000181e3c30cf07e00004008cc661e3cc6000,0x2205268804207a08a01203201c00c02c03c04c05e067f06006b066289800c8eb6c56c2c641391061004d2906f899c13a125644068296c5a249518853c56c3c64548948344c56044891c0b001207),
(0xf800286600cc00f1860783c00ce671e3cc6000,0x9460f7358b5250731483104002f07c00c6042231c39601eade01880cb5801cbda35e01681a80300700b00f013815801a4188208b4a39116631411588f243421008ac5c5c62350e3ca0f6a4a0541ee50d87220090044c3148d1c569541e321e4e8b149845c81c88f3a60a620e37122f52611610f243c620aca41b6266002014583340ab2414f3912e8a18301160d)]

set_option maxRecDepth 9999 in
private def d18_18 : Ds := [
(0x78018067f00000f1860783c00cc661e3cc6000,0x112910905906802204207a05206207201203201c00c02c03c04c08608ff060071062080cc5be452344103da51c88b31d006a925819ee281a14196f138e951e0f1b888044e88a8af902064a54f4122081c72001607),
(0x1f800001e0c300f01e0019c338cc661e3cc6000,0x9e3c234a31a01c820fc180300700b00f013017819801ac1a93261d038122b62e0a6b8e343d25301e20a2478b4062b5070bc5180402790666962e524e382e2e0218b641ea3ba4d4a16c73544849e91ad907214f934e9001009),
(0x3e010a677c0053301980780c3c1801e3cc6000,0x29328c1ee6b168398a41882001800f8040840440c40a40240640d40940b7e0c01803805807810c11c00e20c0b2b0493a9060a40b68825230ca20e4a78a007442d5492e2300b80d8b034a74c946418af0490158a273140f61c520ad005b0ca4a027694a603d213c90b10c807082d8a92f02d2c29948688e62bd6838582880a602c223c98f488254bc6622e20280cf5b028124e53002838a295bc6403d4d14029720ec7180d7c165011212),
(0xff00ff01fc07f1f81f83f003c1e1e0000000,0x41ee945ac5a928398a4188200188003fc0d40448b00740180280380580680880980b80c80e810c11c00e00d49449cf3c0a0894e6008292290310c246b0d2281600904d61dc61aca73006450912090620940d3b166011206),
(0x381f00ff01fc07f1f81f83f003c1e1e0000000,0x3a07a05200c01401c02c03404404c05c06407408608e007006c6ac021bc2e91062090a661d60929288bdc69141052131015e6838e84a8062bc2e89c8008963334e562931418f003a45001107),
(0xf80028660ccc30f1861f83c0002011e3cc6000,0x128c1ee6b16a4a0e629062080064200678c003d22c00958c68401902d59403500600e01601e02702b00348341cd28a5b07154534407405a24b805699ee0a04b398a76c4281392029a293a05208142095711988d480418a483348a0518b112140904e9011208),
(0x80673e017c0053301980780c3c1801e3cc6000,0x1524c60f7358b41cc520c41000c807c0201225803264804207205206292914806ab0804b15805bf0600c01c02c03c08608e00700605b0ca4a0276940b2b0493a9060a40b68825230ca315e09090b3c029501630b64c2084103d442c8c9194c07a427921625a40a3b051099ac3a011699455b8c503d871482b41d005b9a6895ec3a18b734d2282253016111e4c7a4412a5e33117002c0c49ccd0a90501180f),
(0x1f800018e0ce003f81fc1f83f31d8e70e000000,0x378043139148f81f06a8800c01402402c03c04c05c06e076006d06a4b211234ae5812a800a464572318b1229238064041de0189915c826214031422990422180e832c917b1cd93d6a4260710471299003c8852180950d628c0803442249d4518023890a74a04600120b)]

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
private theorem g18_2 : ∀ p ∈ mp d18_16 ++ (mp d18_17 ++ (mp d18_18)), StV 5 [(11, 2286572151)] 18 T19 p :=
  stV_append (batP (w := 129) (by decide) d18_16 (by decide +kernel))
    (stV_append (batP (w := 129) (by decide) d18_17 (by decide +kernel))
    (batP (w := 129) (by decide) d18_18 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem e18 : (mp d18_0 ++ (mp d18_1 ++ (mp d18_2 ++ (mp d18_3 ++ (mp d18_4 ++ (mp d18_5 ++ (mp d18_6 ++ (mp d18_7)))))))) ++ ((mp d18_8 ++ (mp d18_9 ++ (mp d18_10 ++ (mp d18_11 ++ (mp d18_12 ++ (mp d18_13 ++ (mp d18_14 ++ (mp d18_15)))))))) ++ ((mp d18_16 ++ (mp d18_17 ++ (mp d18_18))))) = (T18.take 387) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem f18 : ∀ p ∈ (T18.take 387), StQ 18 2286572151 T19 p := fun p hp => (stQ (by decide)).mpr ((e18 ▸ (stV_append g18_0 (stV_append g18_1 g18_2))) p hp)

set_option maxRecDepth 100000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f17
  rcases List.mem_cons.mp ht with rfl | ht
  · exact f18
  exact absurd ht List.not_mem_nil

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1.H3 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H2_R1_H4_R1_H3.leaf
