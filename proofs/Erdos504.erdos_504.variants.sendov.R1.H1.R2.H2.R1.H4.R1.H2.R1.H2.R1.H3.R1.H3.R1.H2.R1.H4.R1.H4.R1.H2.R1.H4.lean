import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
The opposite pairs (a, a + 4) and (a + 3, a + 7) cannot coexist when e = a + 8,
e < n - 1 and only the class (true, a, a + 4, e) is empty, for the end positions of this leaf. Contracted
layouts, each refuted by a kernel-checked propagation certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4
lemma beqf {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

def allb : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allb n f

lemma allb_spec {n : ℕ} {f : ℕ → Bool} (h : allb n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [allb, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1



def FT : ℕ := 1099511627775

lemma FT_tb (t : ℕ) : FT.testBit t = decide (t < 40) := by
  have : FT = 2 ^ 40 - 1 := by norm_num [FT]
  rw [this, Nat.testBit_two_pow_sub_one]

lemma lor_tb (a b t : ℕ) : (Nat.lor a b).testBit t = (a.testBit t || b.testBit t) := Nat.testBit_or ..
lemma land_tb (a b t : ℕ) : (Nat.land a b).testBit t = (a.testBit t && b.testBit t) := Nat.testBit_and ..
lemma xor_tb (a b t : ℕ) : (Nat.xor a b).testBit t = (a.testBit t ^^ b.testBit t) := Nat.testBit_xor ..
lemma shr_tb (a k t : ℕ) : (Nat.shiftRight a k).testBit t = a.testBit (k + t) := Nat.testBit_shiftRight ..
lemma shl_tb (a k t : ℕ) : (Nat.shiftLeft a k).testBit t = (decide (t ≥ k) && a.testBit (t - k)) :=
  Nat.testBit_shiftLeft ..

def cm (x : ℕ) : ℕ := Nat.xor FT (Nat.land x FT)

lemma cm_tb (x t : ℕ) : (cm x).testBit t = true ↔ t < 40 ∧ x.testBit t = false := by
  rw [cm, xor_tb, land_tb, FT_tb]
  by_cases h : t < 40 <;> simp [h]

def r1 (x k : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x k)
def l1 (x k : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x k)
def sr (x : ℕ) : ℕ := r1 (r1 (r1 (r1 (r1 (r1 x 1) 2) 4) 8) 16) 32
def sl (x : ℕ) : ℕ := l1 (l1 (l1 (l1 (l1 (l1 x 1) 2) 4) 8) 16) 32

lemma r1_dn {x k t : ℕ} (h : (r1 x k).testBit t = true) : ∃ a, t ≤ a ∧ x.testBit a = true := by
  rw [r1, lor_tb, shr_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨t, le_rfl, h⟩
  · exact ⟨k + t, by omega, h⟩

lemma l1_dn {x k t : ℕ} (h : (l1 x k).testBit t = true) : ∃ a, a ≤ t ∧ x.testBit a = true := by
  rw [l1, lor_tb, shl_tb, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨t, le_rfl, h⟩
  · exact ⟨t - k, by omega, h.2⟩

lemma sr_dn {x t : ℕ} (h : (sr x).testBit t = true) : ∃ a, t ≤ a ∧ x.testBit a = true := by
  obtain ⟨a, h1, h⟩ := r1_dn h
  obtain ⟨b, h2, h⟩ := r1_dn h
  obtain ⟨c, h3, h⟩ := r1_dn h
  obtain ⟨d, h4, h⟩ := r1_dn h
  obtain ⟨e, h5, h⟩ := r1_dn h
  obtain ⟨f, h6, h⟩ := r1_dn h
  exact ⟨f, by omega, h⟩

lemma sl_dn {x t : ℕ} (h : (sl x).testBit t = true) : ∃ a, a ≤ t ∧ x.testBit a = true := by
  obtain ⟨a, h1, h⟩ := l1_dn h
  obtain ⟨b, h2, h⟩ := l1_dn h
  obtain ⟨c, h3, h⟩ := l1_dn h
  obtain ⟨d, h4, h⟩ := l1_dn h
  obtain ⟨e, h5, h⟩ := l1_dn h
  obtain ⟨f, h6, h⟩ := l1_dn h
  exact ⟨f, by omega, h⟩

lemma r1_up {x k a : ℕ} (h : ∀ t, t ≤ a → a < t + k → x.testBit t = true) :
    ∀ t, t ≤ a → a < t + (k + k) → (r1 x k).testBit t = true := by
  intro t h1 h2
  rw [r1, lor_tb, shr_tb, Bool.or_eq_true]
  by_cases c : a < t + k
  · exact Or.inl (h t h1 c)
  · exact Or.inr (h (k + t) (by omega) (by omega))

lemma l1_up {x k a : ℕ} (h : ∀ t, a ≤ t → t < a + k → x.testBit t = true) :
    ∀ t, a ≤ t → t < a + (k + k) → (l1 x k).testBit t = true := by
  intro t h1 h2
  rw [l1, lor_tb, shl_tb, Bool.or_eq_true, Bool.and_eq_true]
  by_cases c : t < a + k
  · exact Or.inl (h t h1 c)
  · exact Or.inr ⟨decide_eq_true (by omega), h (t - k) (by omega) (by omega)⟩

lemma sr_up {x a t : ℕ} (h : x.testBit a = true) (h1 : t ≤ a) (h2 : a < 64) : (sr x).testBit t = true := by
  have h0 : ∀ t, t ≤ a → a < t + 1 → x.testBit t = true := by
    intro t h1 h2; rwa [show t = a by omega]
  exact r1_up (r1_up (r1_up (r1_up (r1_up (r1_up h0))))) t h1 (by omega)

lemma sl_up {x a t : ℕ} (h : x.testBit a = true) (h1 : a ≤ t) (h2 : t < 64) : (sl x).testBit t = true := by
  have h0 : ∀ t, a ≤ t → t < a + 1 → x.testBit t = true := by
    intro t h1 h2; rwa [show t = a by omega]
  exact l1_up (l1_up (l1_up (l1_up (l1_up (l1_up h0))))) t h1 (by omega)

structure Cf (P U D : ℕ) (df im : ℕ → ℕ → Bool) (ex : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (rm₀ : ℕ) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ) (R : ℕ → ℕ → Prop) : Prop where
  mb : ∀ p, m p < 8
  dr : ∀ p q, p < P → q < P → df p q = true → R p q
  rs : ∀ p q, R p q → R q p
  rv : ∀ p q, R p q → ∀ t, t < 40 → Z q p t = !(Z p q t)
  tr : ∀ p q r, R p q → R q r → R p r → ∀ t, t < 40 → Z p q t = true → Z q r t = true → Z p r t = true
  fl : ∀ p q, p < P → q < P → R p q → ∃ e < 39,
    ((∀ t, t < 40 → Z p q t = decide (e < t)) ∧ U.testBit (40 * (8 * p + m p) + e) = true ∧
      D.testBit (40 * (8 * q + m q) + e) = true) ∨
    ((∀ t, t < 40 → Z p q t = decide (t ≤ e)) ∧ D.testBit (40 * (8 * p + m p) + e) = true ∧
      U.testBit (40 * (8 * q + m q) + e) = true)
  ip : ∀ p q, p < P → q < P → im p q = true → 4 ≤ m p → 4 ≤ m q
  rl : ∀ a b t p q s, a < P → b < P → p < P → q < P → t < 40 → s < 40 →
    R a b → R p q → ex a b t p q s = true → Z a b t = true → Z p q s = true
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (5120 * i + 40 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (5120 * i + 40 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 40 ∧ st.testBit (5120 * i + 40 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 128) (hq : q < 128) (hx : ∀ s, x.testBit s = true → s < 40)
    (h : (rd (wr st i j x) p q).testBit t = true) :
    (rd st p q).testBit t = true ∨ (p = i ∧ q = j ∧ x.testBit t = true) := by
  rw [rd_tb] at h ⊢
  obtain ⟨ht, h⟩ := h
  rw [wr, lor_tb, shl_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl ⟨ht, h⟩
  · right
    have := hx _ h2
    have e : p = i := by omega
    subst e
    have e : q = j := by omega
    subst e
    exact ⟨rfl, rfl, by rwa [Nat.add_sub_cancel_left] at h2⟩

/-- Entry of a table. -/
def en (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (40 * k)) FT

lemma en_tb {T k t : ℕ} (ht : t < 40) (h : T.testBit (40 * k + t) = true) : (en T k).testBit t = true := by
  rw [en, land_tb, shr_tb, FT_tb, h, decide_eq_true ht]; rfl

def b1 (x k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1

lemma b1_tb (x k : ℕ) : b1 x k = x.testBit k := by
  have h : (Nat.land (Nat.shiftRight x k) 1) = (x.testBit k).toNat := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [land_tb, shr_tb]
    rcases t with _ | t
    · cases x.testBit k <;> simp
    · have a : (1 : ℕ).testBit (t + 1) = false := by
        rw [Nat.testBit_succ]; simp
      rw [a]
      cases x.testBit k <;> simp [Nat.testBit_succ]
  rw [b1, h]
  cases x.testBit k <;> rfl

/-- Union of the entries of point `p` that are not removed. -/
def un (T r p n : ℕ) : ℕ :=
  Nat.rec 0 (fun c y => Nat.lor y (bif b1 r c then 0 else en T (8 * p + c))) n

lemma un_tb {T r p c t : ℕ} (ht : t < 40) (hr : r.testBit c = false)
    (h : T.testBit (40 * (8 * p + c) + t) = true) : ∀ n, c < n → (un T r p n).testBit t = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    show (Nat.lor (un T r p n) (bif b1 r n then 0 else en T (8 * p + n))).testBit t = true
    rw [lor_tb, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with g | rfl
    · exact Or.inl (ih g)
    · right
      rw [b1_tb, hr, cond_false]
      exact en_tb ht h

/-- Words of point `p` that do not fit to the slots `X` (true) and `Y` (false). -/
def nr (U D p X Y n : ℕ) : ℕ :=
  Nat.rec 0 (fun c y => bif Nat.beq (Nat.lor (Nat.land (en U (8 * p + c)) X) (Nat.land (en D (8 * p + c)) Y)) 0
    then Nat.lor y (Nat.shiftLeft 1 c) else y) n

lemma one_tb (s : ℕ) : (1 : ℕ).testBit s = decide (s = 0) := by
  rcases s with _ | s
  · rfl
  · rw [Nat.testBit_succ]; simp

lemma nr_tb {U D p X Y c t : ℕ}
    (h : ((en U (8 * p + c)).testBit t = true ∧ X.testBit t = true) ∨
      ((en D (8 * p + c)).testBit t = true ∧ Y.testBit t = true)) :
    ∀ n, (nr U D p X Y n).testBit c = false := by
  intro n
  induction n with
  | zero => exact Nat.zero_testBit c
  | succ n ih =>
    show (bif Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0
      then Nat.lor (nr U D p X Y n) (Nat.shiftLeft 1 n) else nr U D p X Y n).testBit c = false
    cases e : Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0 with
    | false => exact ih
    | true =>
      rw [cond_true, lor_tb, ih, shl_tb, one_tb]
      have e := Nat.eq_of_beq_eq_true e
      by_cases g : c = n
      · subst g
        exfalso
        have := congrArg (fun z => Nat.testBit z t) e
        simp only [lor_tb, land_tb, Nat.zero_testBit] at this
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at this <;> simp at this
      · by_cases g' : c < n
        · simp [show ¬ c ≥ n by omega]
        · simp [show c - n ≠ 0 by omega]

lemma nr_lt {U D p X Y c : ℕ} : ∀ n, (nr U D p X Y n).testBit c = true → c < n := by
  intro n
  induction n with
  | zero => intro h; rw [show nr U D p X Y 0 = 0 from rfl, Nat.zero_testBit] at h; cases h
  | succ n ih =>
    show (bif Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0
      then Nat.lor (nr U D p X Y n) (Nat.shiftLeft 1 n) else nr U D p X Y n).testBit c = true → _
    cases Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0 with
    | false => intro h; have := ih h; omega
    | true =>
      rw [cond_true, lor_tb, shl_tb, one_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      rintro (h | h)
      · have := ih h; omega
      · omega

def w8 (rm p : ℕ) : ℕ := Nat.land (Nat.shiftRight rm (8 * p)) 255
def aw (rm p x : ℕ) : ℕ := Nat.lor rm (Nat.shiftLeft x (8 * p))

lemma w8_tb {rm p c : ℕ} (h : rm.testBit (8 * p + c) = false) : (w8 rm p).testBit c = false := by
  rw [w8, land_tb, shr_tb, h]; rfl

lemma aw_tb {rm i x p c : ℕ} (hc : c < 8) (hx : ∀ s, x.testBit s = true → s < 8)
    (h : rm.testBit (8 * p + c) = false) (h' : p = i → x.testBit c = false) :
    (aw rm i x).testBit (8 * p + c) = false := by
  rw [aw, lor_tb, h, shl_tb, Bool.false_or]
  by_contra g
  rw [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at g
  have := hx _ g.2
  have e : p = i := by omega
  subst e
  rw [Nat.add_sub_cancel_left, h' rfl] at g
  exact absurd g.2 (by simp)

section run
variable {P U D : ℕ} {df im : ℕ → ℕ → Bool} {ex : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
  {rm₀ : ℕ} {Z : ℕ → ℕ → ℕ → Bool} {m : ℕ → ℕ} {R : ℕ → ℕ → Prop}

def Snd (P : ℕ) (R : ℕ → ℕ → Prop) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ) (st rm : ℕ) : Prop :=
  (∀ p q, p < P → q < P → R p q → ∀ t, (rd st p q).testBit t = true → Z p q t = true) ∧
  ∀ p, p < P → rm.testBit (8 * p + m p) = false

def ru (A B : ℕ) : ℕ := cm (Nat.lor (sl A) (sr (Nat.shiftRight B 1)))

lemma ru_tb {A B e : ℕ} (he : e < 39) (h1 : ∀ t, A.testBit t = true → e < t) (h2 : ∀ t, B.testBit t = true → t ≤ e) :
    (ru A B).testBit e = true := by
  rw [ru, cm_tb]
  refine ⟨by omega, ?_⟩
  by_contra h
  rw [Bool.not_eq_false, lor_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨a, a1, a2⟩ := sl_dn h
    have := h1 a a2; omega
  · obtain ⟨a, a1, a2⟩ := sr_dn h
    rw [shr_tb] at a2
    have := h2 _ a2; omega

/-- Ticks where the value is true for each remaining slot: up slots `X`, down slots `Y`. -/
def nw (X Y : ℕ) : ℕ := cm (Nat.lor (sr X) (Nat.shiftLeft (sl Y) 1))

lemma nw_lt {X Y t : ℕ} (h : (nw X Y).testBit t = true) : t < 40 := ((cm_tb _ _).mp h).1

lemma nw_up {X Y e t : ℕ} (he : e < 39) (hX : X.testBit e = true) (h : (nw X Y).testBit t = true) : e < t := by
  obtain ⟨h1, h2⟩ := (cm_tb _ _).mp h
  rw [lor_tb, Bool.or_eq_false_iff] at h2
  by_contra g
  rw [sr_up hX (by omega) (by omega)] at h2
  exact absurd h2.1 (by simp)

lemma nw_dn {X Y e t : ℕ} (hY : Y.testBit e = true) (h : (nw X Y).testBit t = true) : t ≤ e := by
  obtain ⟨h1, h2⟩ := (cm_tb _ _).mp h
  rw [lor_tb, Bool.or_eq_false_iff, shl_tb] at h2
  by_contra g
  rw [sl_up hY (show e ≤ t - 1 by omega) (by omega), decide_eq_true (by omega)] at h2
  exact absurd h2.2 (by simp)

/-- Closure step for one pair. -/
def oC (U D i j st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun X Y ri rj => (fun Uj Dj => (fun ri' => (fun Ui Di => (fun rj' => (fun Uj' Dj' => (fun Fu Fd =>
    k (wr (wr st i j (nw Fu Fd)) j i (nw Fd Fu)) (aw (aw rm i ri') j rj'))
    (Nat.land (Nat.land Ui Dj') X) (Nat.land (Nat.land Di Uj') Y))
    (un U (Nat.lor rj rj') j 8) (un D (Nat.lor rj rj') j 8)) (nr U D j (Nat.land Di Y) (Nat.land Ui X) 8))
    (un U (Nat.lor ri ri') i 8) (un D (Nat.lor ri ri') i 8)) (nr U D i (Nat.land Dj X) (Nat.land Uj Y) 8))
    (un U rj j 8) (un D rj j 8)) (ru (rd st i j) (rd st j i)) (ru (rd st j i) (rd st i j)) (w8 rm i) (w8 rm j)

lemma lorf {a b c : ℕ} (h : a.testBit c = false) (h' : b.testBit c = false) : (Nat.lor a b).testBit c = false := by
  rw [lor_tb, h, h']; rfl
lemma landt {a b c : ℕ} (h : a.testBit c = true) (h' : b.testBit c = true) : (Nat.land a b).testBit c = true := by
  rw [land_tb, h, h']; rfl

lemma oC_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {i j st rm : ℕ} {k : ℕ → ℕ → Bool} (hi : i < P) (hj : j < P)
    (hr : R i j) (S : Snd P R Z m st rm) (h : oC U D i j st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  refine ⟨_, _, ?_, h⟩
  obtain ⟨S1, S2⟩ := S
  have hri := w8_tb (S2 i hi)
  have hrj := w8_tb (S2 j hj)
  have mi := C.mb i
  have mj := C.mb j
  have rv := C.rv i j hr
  obtain ⟨e, he, hf⟩ := C.fl i j hi hj hr
  have At : ∀ t, (rd st i j).testBit t = true → Z i j t = true := S1 i j hi hj hr
  have Bt : ∀ t, (rd st j i).testBit t = true → t < 40 ∧ Z i j t = false := by
    intro t ht
    have a := S1 j i hj hi (C.rs _ _ hr) t ht
    have b := ((rd_tb _ _ _ _).mp ht).1
    rw [rv t b] at a
    exact ⟨b, by simpa using a⟩
  have At' : ∀ t, (rd st i j).testBit t = true → t < 40 := fun t ht => ((rd_tb _ _ _ _).mp ht).1
  generalize hX : ru (rd st i j) (rd st j i) = X
  generalize hY : ru (rd st j i) (rd st i j) = Y
  generalize w8 rm i = ri at *
  generalize w8 rm j = rj at *
  -- the conclusion from the two words and the two pairs of slot sets
  have fin : ∀ ri' rj' Fu Fd : ℕ, (∀ s, ri'.testBit s = true → s < 8) → (∀ s, rj'.testBit s = true → s < 8) →
      ri'.testBit (m i) = false → rj'.testBit (m j) = false →
      (((∀ t, t < 40 → Z i j t = decide (e < t)) ∧ Fu.testBit e = true) ∨
        ((∀ t, t < 40 → Z i j t = decide (t ≤ e)) ∧ Fd.testBit e = true)) →
      Snd P R Z m (wr (wr st i j (nw Fu Fd)) j i (nw Fd Fu)) (aw (aw rm i ri') j rj') := by
    intro ri' rj' Fu Fd a1 a2 a3 a4 a5
    refine ⟨?_, ?_⟩
    · intro p q hp hq hpq t ht
      rcases wr_tb (by omega) (by omega) (fun s => nw_lt) ht with ht | ⟨rfl, rfl, hu⟩
      · rcases wr_tb (by omega) (by omega) (fun s => nw_lt) ht with ht | ⟨rfl, rfl, hu⟩
        · exact S1 p q hp hq hpq t ht
        · have l := nw_lt hu
          rcases a5 with ⟨z, f⟩ | ⟨z, f⟩
          · rw [z t l]; exact decide_eq_true (nw_up he f hu)
          · rw [z t l]; exact decide_eq_true (nw_dn f hu)
      · have l := nw_lt hu
        rw [rv t l]
        rcases a5 with ⟨z, f⟩ | ⟨z, f⟩
        · have := nw_dn f hu
          rw [z t l, decide_eq_false (by omega)]; rfl
        · have := nw_up he f hu
          rw [z t l, decide_eq_false (by omega)]; rfl
    · intro p hp
      refine aw_tb (C.mb p) a2 (aw_tb (C.mb p) a1 (S2 p hp) ?_) ?_
      · rintro rfl; exact a3
      · rintro rfl; exact a4
  have l37 : e < 40 := by omega
  rcases hf with ⟨z, u, d⟩ | ⟨z, d, u⟩
  · have x : X.testBit e = true := by
      rw [← hX]
      refine ru_tb he (fun t ht => ?_) (fun t ht => ?_)
      · have := At t ht; rw [z t (At' t ht)] at this; simpa using this
      · have := Bt t ht; rw [z t this.1] at this; simpa using this.2
    have dj := un_tb l37 hrj d 8 mj
    have e1 : (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8).testBit (m i) = false :=
      nr_tb (t := e) (Or.inl ⟨en_tb l37 u, landt dj x⟩) 8
    have ui := un_tb l37 (lorf hri e1) u 8 mi
    have e2 := nr_tb (U := U) (D := D) (p := j) (c := m j) (t := e)
      (X := Nat.land (un D (Nat.lor ri (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8)) i 8) Y)
      (Or.inr ⟨en_tb l37 d, landt ui x⟩) 8
    have dj' := un_tb l37 (lorf hrj e2) d 8 mj
    exact fin _ _ _ _ (fun s => nr_lt 8) (fun s => nr_lt 8) e1 e2 (Or.inl ⟨z, landt (landt ui dj') x⟩)
  · have y : Y.testBit e = true := by
      rw [← hY]
      refine ru_tb he (fun t ht => ?_) (fun t ht => ?_)
      · have := Bt t ht; rw [z t this.1] at this; simpa using this.2
      · have := At t ht; rw [z t (At' t ht)] at this; simpa using this
    have uj := un_tb l37 hrj u 8 mj
    have e1 : (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8).testBit (m i) = false :=
      nr_tb (t := e) (Or.inr ⟨en_tb l37 d, landt uj y⟩) 8
    have di := un_tb l37 (lorf hri e1) d 8 mi
    have e2 := nr_tb (U := U) (D := D) (p := j) (c := m j) (t := e)
      (Y := Nat.land (un U (Nat.lor ri (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8)) i 8) X)
      (Or.inl ⟨en_tb l37 u, landt di y⟩) 8
    have uj' := un_tb l37 (lorf hrj e2) u 8 mj
    exact fin _ _ _ _ (fun s => nr_lt 8) (fun s => nr_lt 8) e1 e2 (Or.inr ⟨z, landt (landt di uj') y⟩)

/-- Transitivity step. -/
def oT (i j l st : ℕ) : ℕ :=
  wr (wr st i l (Nat.land (rd st i j) (rd st j l))) l i (Nat.land (rd st l j) (rd st j i))

lemma oT_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
    (h1 : R i j) (h2 : R j l) (h3 : R i l) (S : Snd P R Z m st rm) : Snd P R Z m (oT i j l st) rm := by
  refine ⟨?_, S.2⟩
  have b : ∀ a c d f s, (Nat.land (rd st a c) (rd st d f)).testBit s = true → s < 40 := by
    intro a c d f s h
    rw [land_tb, Bool.and_eq_true, rd_tb] at h
    exact h.1.1
  intro p q hp hq hpq t ht
  rcases wr_tb (by omega) (by omega) (b _ _ _ _) ht with ht | ⟨rfl, rfl, hu⟩
  · rcases wr_tb (by omega) (by omega) (b _ _ _ _) ht with ht | ⟨rfl, rfl, hu⟩
    · exact S.1 p q hp hq hpq t ht
    · have l := b _ _ _ _ _ hu
      rw [land_tb, Bool.and_eq_true] at hu
      exact C.tr _ _ _ h1 h2 h3 t l (S.1 _ _ hi hj h1 t hu.1) (S.1 _ _ hj hl h2 t hu.2)
  · have l := b _ _ _ _ _ hu
    rw [land_tb, Bool.and_eq_true] at hu
    exact C.tr _ _ _ (C.rs _ _ h2) (C.rs _ _ h1) (C.rs _ _ h3) t l (S.1 _ _ hl hj (C.rs _ _ h2) t hu.1)
      (S.1 _ _ hj hi (C.rs _ _ h1) t hu.2)

def frc (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun n _ => k (n + 1)) x
lemma frc_eq (x : ℕ) (k : ℕ → Bool) : frc x k = k x := by cases x <;> rfl

def f2 (c : ℕ) : ℕ := Nat.land c 3
def f7 (c a : ℕ) : ℕ := Nat.land (Nat.shiftRight c a) 127

/-- One step of a certificate, 24 bits. -/
def stp (P U D : ℕ) (df im : ℕ → ℕ → Bool) (c st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun o i j l => Nat.blt i P && (Nat.blt j P && (
    bif Nat.beq o 0 then df i j && oC U D i j st rm k else
    bif Nat.beq o 1 then Nat.blt l P && (df i j && (df j l && (df i l && k (oT i j l st) rm))) else
    bif Nat.beq o 2 then im j i && (Nat.beq (Nat.land (w8 rm j) 15) 15 && k st (aw rm i 15)) else
    im i j && (Nat.beq (Nat.land (w8 rm j) 240) 240 && k st (aw rm i 240)))))
  (f2 c) (f7 c 2) (f7 c 9) (f7 c 16)

lemma mask_lt (x n s : ℕ) (hx : x < 2 ^ n) (h : x.testBit s = true) : s < n := by
  by_contra g
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp g)))] at h
  cases h

lemma t15 : ∀ c < 8, (15 : ℕ).testBit c = decide (c < 4) := by decide
lemma t240 : ∀ c < 8, (240 : ℕ).testBit c = decide (4 ≤ c) := by decide

lemma stp_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {c st rm : ℕ} {k : ℕ → ℕ → Bool}
    (S : Snd P R Z m st rm) (h : stp P U D df im c st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  unfold stp at h
  generalize f2 c = o at h
  generalize f7 c 2 = i at h
  generalize f7 c 9 = j at h
  generalize f7 c 16 = l at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨hi, hj, h⟩ := h
  have mi := C.mb i
  have mj := C.mb j
  cases o0 : Nat.beq o 0 with
  | true =>
    rw [o0, cond_true, Bool.and_eq_true] at h
    exact oC_ok C hP hi hj (C.dr _ _ hi hj h.1) S h.2
  | false =>
  rw [o0, cond_false] at h
  cases o1 : Nat.beq o 1 with
  | true =>
    rw [o1, cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hl, a, b, c, h⟩ := h
    exact ⟨_, _, oT_ok C hP hi hj hl (C.dr _ _ hi hj a) (C.dr _ _ hj hl b) (C.dr _ _ hi hl c) S, h⟩
  | false =>
  rw [o1, cond_false] at h
  have sj := w8_tb (S.2 j hj)
  cases o2 : Nat.beq o 2 with
  | true =>
    rw [o2, cond_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, b, h⟩ := h
    refine ⟨_, _, ⟨S.1, fun p hp => aw_tb (C.mb p) (mask_lt 15 8 · (by norm_num)) (S.2 p hp) ?_⟩, h⟩
    rintro rfl
    have b := congrArg (fun z => Nat.testBit z (m j)) (Nat.eq_of_beq_eq_true b)
    simp only [land_tb, sj, t15 _ mj, Bool.false_and] at b
    have := C.ip j p hj hp a (by simpa using b.symm)
    rw [t15 _ mi]; simpa using this
  | false =>
    rw [o2, cond_false] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, b, h⟩ := h
    refine ⟨_, _, ⟨S.1, fun p hp => aw_tb (C.mb p) (mask_lt 240 8 · (by norm_num)) (S.2 p hp) ?_⟩, h⟩
    rintro rfl
    have b := congrArg (fun z => Nat.testBit z (m j)) (Nat.eq_of_beq_eq_true b)
    simp only [land_tb, sj, t240 _ mj, Bool.false_and] at b
    rw [t240 _ mi]
    by_contra g
    have := C.ip p j hp hj a (by simpa using g)
    simp at b; omega

def run (P U D : ℕ) (df im : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ st rm k => k st rm) (fun _ f c st rm k =>
    stp P U D df im c st rm fun st rm => frc st fun st => frc rm fun rm => f (Nat.shiftRight c 24) st rm k) n

lemma run_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {k : ℕ → ℕ → Bool} : ∀ (n c st rm : ℕ),
    Snd P R Z m st rm → run P U D df im n c st rm k = true →
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  intro n
  induction n with
  | zero => intro c st rm S h; exact ⟨st, rm, S, h⟩
  | succ n ih =>
    intro c st rm S h
    obtain ⟨st', rm', S', h'⟩ := stp_ok C hP S h
    rw [frc_eq, frc_eq] at h'
    exact ih _ _ _ S' h'


lemma t255 (s : ℕ) : (255 : ℕ).testBit s = decide (s < 8) := by
  have : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
  rw [this, Nat.testBit_two_pow_sub_one]

inductive Tr
  | L (n c i j : ℕ) : Tr
  | LM (n c i : ℕ) : Tr
  | M (n c i mask : ℕ) (a b : Tr) : Tr
  | R (n c a b t p q s : ℕ) (next : Tr) : Tr

def ck (P U D : ℕ) (df im : ℕ → ℕ → Bool) (ex : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Tr → ℕ → ℕ → Bool
  | .L n c i j, st, rm => run P U D df im n c st rm fun st _ =>
      Nat.blt i P && (Nat.blt j P && (df i j && !Nat.beq (Nat.land (rd st i j) (rd st j i)) 0))
  | .LM n c i, st, rm => run P U D df im n c st rm fun _ rm =>
      Nat.blt i P && Nat.beq (w8 rm i) 255
  | .M n c i mask a b, st, rm => run P U D df im n c st rm fun st rm =>
      Nat.blt i P && (Nat.blt mask 256 &&
        (ck P U D df im ex a st (aw rm i mask) && ck P U D df im ex b st (aw rm i (Nat.xor 255 mask))))
  | .R n c a b t p q s next, st, rm => run P U D df im n c st rm fun st rm =>
      Nat.blt a P && (Nat.blt b P && (Nat.blt p P && (Nat.blt q P &&
        (Nat.blt t 40 && (Nat.blt s 40 && (df a b && (df p q &&
          (b1 (rd st a b) t && (ex a b t p q s && ck P U D df im ex next (wr st p q (Nat.shiftLeft 1 s)) rm)))))))))

lemma bit_tb {t s : ℕ} (h : (Nat.shiftLeft 1 t).testBit s = true) : s = t := by
  rw [shl_tb, one_tb, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; omega

lemma ck_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) : ∀ (T : Tr) (st rm : ℕ),
    Snd P R Z m st rm → ck P U D df im ex T st rm = true → False := by
  intro T
  induction T with
  | L n c i j =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h'
    obtain ⟨hi, hj, hd, h'⟩ := h'
    have hr := C.dr _ _ hi hj hd
    apply Nat.ne_of_beq_eq_false h'
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.zero_testBit]
    by_contra g
    rw [Bool.not_eq_false, land_tb, Bool.and_eq_true] at g
    have a := S'.1 i j hi hj hr t g.1
    have b := S'.1 j i hj hi (C.rs _ _ hr) t g.2
    rw [C.rv i j hr t ((rd_tb _ _ _ _).mp g.1).1, a] at b
    cases b
  | LM n c i =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    rw [Bool.and_eq_true, Nat.blt_eq] at h'
    have h1 := w8_tb (S'.2 i h'.1)
    rw [Nat.eq_of_beq_eq_true h'.2, t255, decide_eq_true (C.mb i)] at h1
    cases h1
  | M n c i mask a b ha hb =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨_hi, hmask, h1, h2⟩ := h'
    cases hm : mask.testBit (m i) with
    | false =>
      refine ha _ _ ⟨S'.1, fun p hp => aw_tb (C.mb p) (fun s => mask_lt mask 8 s hmask) (S'.2 p hp) ?_⟩ h1
      rintro rfl; exact hm
    | true =>
      have hx : ∀ s, (Nat.xor 255 mask).testBit s = true → s < 8 := by
        intro s hs
        rw [xor_tb, t255] at hs
        by_contra g
        rw [decide_eq_false g, Bool.false_xor] at hs
        exact g (mask_lt mask 8 s hmask hs)
      refine hb _ _ ⟨S'.1, fun p hp => aw_tb (C.mb p) hx (S'.2 p hp) ?_⟩ h2
      rintro rfl
      rw [xor_tb, t255, decide_eq_true (C.mb p), hm]; rfl
  | R n c a b t p q s next ih =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨ha, hb, hp, hq, ht, hs, hab, hpq, hbit, hex, hnext⟩ := h'
    rw [b1_tb] at hbit
    have hrab := C.dr _ _ ha hb hab
    have hrpq := C.dr _ _ hp hq hpq
    have hzab := S'.1 a b ha hb hrab t hbit
    have hzpq := C.rl a b t p q s ha hb hp hq ht hs hrab hrpq hex hzab
    refine ih _ _ ⟨fun u v hu hv huv w hw => ?_, S'.2⟩ hnext
    rcases wr_tb (by omega) (by omega) (fun s' hs' => by rw [bit_tb hs']; exact hs) hw with hw' | ⟨rfl, rfl, hw'⟩
    · exact S'.1 u v hu hv huv w hw'
    · rw [bit_tb hw']; exact hzpq
end run

def cd (Q p : ℕ) : ℕ := Nat.land (Nat.shiftRight Q (16 * p)) 65535
def ei (q a : ℕ) : ℕ := Nat.land (Nat.shiftRight q a) 15
def hs (a : ℕ) : ℕ := Nat.land (Nat.shiftLeft FT a) FT

lemma hs_tb {a t : ℕ} (ht : t < 40) : (hs a).testBit t = decide (a ≤ t) := by
  rw [hs, land_tb, shl_tb, FT_tb, FT_tb]
  by_cases h : a ≤ t
  · simp [h]; omega
  · simp [h]

def p1 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 4 + 3 + 2 * (c % 2) else 3 * ei q 4 + 2 + c % 2
def p2 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 8 + 3 + 2 * (c / 2 % 2) else 3 * ei q 8 + 2 + c / 2 % 2
def p3 (q c : ℕ) : ℕ := bif b1 q 1 then 1 else 3 * ei q 12 + 2 + c / 4 % 2

def wd (q c : ℕ) : ℕ :=
  Nat.xor (bif b1 q 0 then FT else 0) (Nat.xor (hs (p1 q c)) (Nat.xor (hs (p2 q c)) (hs (p3 q c))))

lemma wd_tb {q c t : ℕ} (ht : t < 40) : (wd q c).testBit t =
    (b1 q 0 ^^ (decide (p1 q c ≤ t) ^^ (decide (p2 q c ≤ t) ^^ decide (p3 q c ≤ t)))) := by
  rw [wd, xor_tb, xor_tb, xor_tb, hs_tb ht, hs_tb ht, hs_tb ht]
  congr 1
  cases b1 q 0
  · exact Nat.zero_testBit t
  · rw [cond_true, FT_tb, decide_eq_true ht]

def us (S w : ℕ) : ℕ := Nat.land (Nat.land w (Nat.shiftRight w 1)) S

lemma us_tb {S w e : ℕ} (h1 : w.testBit e = true) (h2 : w.testBit (e + 1) = true) (h3 : S.testBit e = true) :
    (us S w).testBit e = true := by
  rw [us, land_tb, land_tb, shr_tb, h1, Nat.add_comm 1 e, h2, h3]; rfl

def tab (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k y => Nat.lor y (Nat.shiftLeft (f k) (40 * k))) n

lemma tab_tb {f : ℕ → ℕ} {k t : ℕ} (h : (f k).testBit t = true) : ∀ n, k < n → (tab f n).testBit (40 * k + t) = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    show (Nat.lor (tab f n) (Nat.shiftLeft (f n) (40 * n))).testBit (40 * k + t) = true
    rw [lor_tb, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with g | rfl
    · exact Or.inl (ih g)
    · right
      rw [shl_tb, Nat.add_sub_cancel_left, h, decide_eq_true (by omega)]; rfl

def bits (g : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun k y => bif g k then Nat.lor y (Nat.shiftLeft 1 k) else y) n

lemma bits_tb (g : ℕ → Bool) (k : ℕ) : ∀ n, (bits g n).testBit k = (decide (k < n) && g k) := by
  intro n
  induction n with
  | zero => rw [show bits g 0 = 0 from rfl, Nat.zero_testBit]; simp
  | succ n ih =>
    show (bif g n then Nat.lor (bits g n) (Nat.shiftLeft 1 n) else bits g n).testBit k = _
    by_cases c : k = n
    · subst c
      cases h : g k
      · simp [h, ih]
      · rw [cond_true, lor_tb, shl_tb, one_tb]; simp
    · have e : decide (k < n + 1) = decide (k < n) := decide_eq_decide.mpr (by omega)
      rw [e]
      cases h : g n
      · exact ih
      · rw [cond_true, lor_tb, ih, shl_tb, one_tb]
        by_cases c' : k < n
        · simp [show ¬ k ≥ n by omega]
        · simp [show k - n ≠ 0 by omega, c']

def sf (Z f : ℕ) (t : ℕ) : Bool := Nat.blt t (3 * Z) && (Nat.beq t 0 || (!Nat.beq (t % 3) 0 || b1 f (t / 3 - 1)))
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 39

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)


def bad (S q c : ℕ) : Bool :=
  bif b1 q 1 then Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) else
  ((aj S (p1 q c) (p2 q c) || aj S (p2 q c) (p1 q c)) || ((aj S (p1 q c) (p3 q c) || aj S (p3 q c) (p1 q c)) ||
    (aj S (p2 q c) (p3 q c) || aj S (p3 q c) (p2 q c))))

def M1 : ℕ := bits (fun t => !Nat.beq (t % 3) 2) 40
def M2 : ℕ := bits (fun t => Nat.beq (t % 3) 2 || Nat.blt t 2) 40
def mk (q : ℕ) : ℕ := bif b1 q 1 then M2 else M1

def df (Q p q : ℕ) : Bool :=
  !Nat.beq (Nat.land (Nat.land (Nat.xor (wd (cd Q p) 0) (wd (cd Q q) 0)) (mk (cd Q p))) (mk (cd Q q))) 0

lemma mk_tb {q c t : ℕ} (_hc : c < 8) (h : (mk q).testBit t = true) : t < 40 ∧ (wd q c).testBit t = (wd q 0).testBit t := by
  have ht : t < 40 := by
    revert h; unfold mk M1 M2
    cases b1 q 1 <;> simp only [cond_true, cond_false, bits_tb, Bool.and_eq_true, decide_eq_true_eq] <;> exact fun h => h.1
  refine ⟨ht, ?_⟩
  rw [wd_tb ht, wd_tb ht]
  revert h
  unfold mk M1 M2 p1 p2 p3
  cases b1 q 1
  · simp only [cond_false, bits_tb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beqf]
    intro h
    congr 1
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;> refine decide_eq_decide.mpr ?_ <;> omega
  · simp only [cond_true, bits_tb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq, Nat.blt_eq]
    intro h
    congr 1
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl) <;> refine decide_eq_decide.mpr ?_ <;> omega


def im (Z A C E Q p q : ℕ) : Bool := (fun a b =>
  !b1 a 1 && (!b1 b 1 && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Nat.blt (ei a 4) (ei a 8) && (Nat.blt (ei a 8) Z &&
      (Nat.ble (ei a 12) (ei b 12) && (Nat.blt (ei b 12) Z &&
        ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
          ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
            (!b1 a 0 ||
              ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) C) || (Nat.blt (ei b 12) E || Nat.blt E (ei a 12))) &&
               ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) C || Nat.blt C (ei a 12))) &&
                (!(Nat.beq (ei a 4) C && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) A || Nat.blt A (ei a 12)))))))))))))))))
  (cd Q p) (cd Q q)

def wn1 (A C x : ℕ) : Bool := (Nat.beq x A || Nat.beq x (A + 1)) || (Nat.beq x C || Nat.beq x (C + 1))
def wn2 (C E x : ℕ) : Bool := (Nat.beq x (C - 1) || Nat.beq x C) || (Nat.beq x (E - 1) || Nat.beq x E)

def nx (A C E q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) C && Nat.beq (ei q 12) E)) ||
    ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) C)) ||
      (Nat.beq (ei q 4) C && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) A)))))

def okc (Z A C E q : ℕ) : Bool :=
  bif b1 q 1 then (Nat.beq (ei q 4) A && Nat.beq (ei q 8) C) || (Nat.beq (ei q 4) (C - 1) && Nat.beq (ei q 8) (E - 1)) else
  Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) &&
      (((wn1 A C (ei q 4) && wn1 A C (ei q 8)) || (wn2 C E (ei q 4) && wn2 C E (ei q 8))) && nx A C E q)))))

def ckA (Z f A C E P Q : ℕ) (T : Tr) : Bool :=
  Nat.ble P 128 && (allb P (fun p => okc Z A C E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A C E Q) (fun _ _ _ _ _ _ => false) T 0 rm)

structure Lay (n Z f : ℕ) (κ : ℕ → ℕ) : Prop where
  z0 : 0 < Z
  z1 : Z ≤ 13
  k0 : κ 0 = 0
  k1 : κ (Z - 1) + 2 = n
  st : ∀ e, e + 1 < Z → κ e < κ (e + 1) ∧ (f.testBit e = false → κ (e + 1) = κ e + 1)

def ps (n Z : ℕ) (κ : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = 0 then 0 else if 3 * Z < t then 2 * n - 1 else 2 * κ ((t - 1) / 3) + 1 + (t - 1) % 3

section lay
variable {n Z f : ℕ} {κ : ℕ → ℕ}

lemma ps_c (e r : ℕ) (hr : r < 3) (_he : e < Z) : ps n Z κ (3 * e + 1 + r) = 2 * κ e + 1 + r := by
  rw [ps, if_neg (by omega), if_neg (by omega), show (3 * e + 1 + r - 1) / 3 = e by omega,
    show (3 * e + 1 + r - 1) % 3 = r by omega]

lemma ps_0 : ps n Z κ 0 = 0 := if_pos rfl

lemma ps_top (Y : Lay n Z f κ) {t : ℕ} (h : 3 * Z ≤ t) : ps n Z κ t = 2 * n - 1 := by
  have := Y.z0
  have := Y.k1
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · rw [show 3 * Z = 3 * (Z - 1) + 1 + 2 by omega, ps_c _ _ (by omega) (by omega)]; omega
  · rw [ps, if_neg (by omega), if_pos h]

lemma ps_unit (Y : Lay n Z f κ) {t : ℕ} (h : t < 3 * Z) (h' : t = 0 ∨ t % 3 ≠ 0) : ps n Z κ (t + 1) = ps n Z κ t + 1 := by
  rcases h' with rfl | h'
  · have := ps_c (n := n) (Z := Z) (κ := κ) 0 0 (by omega) Y.z0
    rw [Y.k0] at this
    rw [ps_0]; exact this
  · obtain ⟨e, r, hr, rfl⟩ : ∃ e r, r < 2 ∧ t = 3 * e + 1 + r := ⟨(t - 1) / 3, (t - 1) % 3, by omega, by omega⟩
    rw [show 3 * e + 1 + r + 1 = 3 * e + 1 + (r + 1) by ring, ps_c _ _ (by omega) (by omega), ps_c _ _ (by omega) (by omega)]
    ring

lemma ps_gap (Y : Lay n Z f κ) {t : ℕ} (h : t < 3 * Z) (h0 : 0 < t) (h' : t % 3 = 0) :
    ps n Z κ t ≤ ps n Z κ (t + 1) ∧ (f.testBit (t / 3 - 1) = false → ps n Z κ (t + 1) = ps n Z κ t) := by
  obtain ⟨e, rfl⟩ : ∃ e, t = 3 * e + 1 + 2 := ⟨t / 3 - 1, by omega⟩
  obtain ⟨a, b⟩ := Y.st e (by omega)
  have a1 := ps_c (n := n) (κ := κ) e 2 (by omega) (show e < Z by omega)
  have a2 := ps_c (n := n) (κ := κ) (e + 1) 0 (by omega) (show e + 1 < Z by omega)
  rw [show 3 * (e + 1) + 1 + 0 = 3 * e + 1 + 2 + 1 by ring] at a2
  rw [a1, a2, show (3 * e + 1 + 2) / 3 - 1 = e by omega]
  exact ⟨by omega, fun h => by have := b h; omega⟩

lemma ps_mono (Y : Lay n Z f κ) : Monotone (ps n Z κ) := by
  refine monotone_nat_of_le_succ (fun t => ?_)
  by_cases h : t < 3 * Z
  · by_cases h' : t = 0 ∨ t % 3 ≠ 0
    · rw [ps_unit Y h h']; omega
    · exact (ps_gap Y h (by omega) (by omega)).1
  · rw [ps_top Y (by omega), ps_top Y (by omega)]

lemma SL_tb (t : ℕ) (ht : t < 39) : (SL Z f).testBit t = sf Z f t := by
  rw [SL, bits_tb, decide_eq_true ht]; rfl

lemma ps_zero (Y : Lay n Z f κ) {t : ℕ} (ht : t < 39) (h : (SL Z f).testBit t = false) : ps n Z κ (t + 1) = ps n Z κ t := by
  rw [SL_tb t ht] at h
  by_cases g : t < 3 * Z
  · simp only [sf, (Nat.blt_eq).mpr g, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', beqf, Nat.beq_eq, b1_tb] at h
    exact (ps_gap Y g (by omega) h.2.1).2 h.2.2
  · rw [ps_top Y (by omega), ps_top Y (by omega)]

def Ct (Z p : ℕ) : Prop := 0 < p ∧ p ≤ 3 * Z ∧ (p = 1 ∨ p % 3 ≠ 1)

lemma ps_ct (Y : Lay n Z f κ) {p : ℕ} (h : Ct Z p) (t : ℕ) : ps n Z κ p ≤ ps n Z κ t ↔ p ≤ t := by
  constructor
  · intro a
    by_contra g
    have b := ps_mono Y (show t ≤ p - 1 by omega)
    obtain ⟨h1, h2, h3⟩ := h
    have := ps_unit Y (show p - 1 < 3 * Z by omega) (by omega)
    rw [show p - 1 + 1 = p by omega] at this
    omega
  · exact fun a => ps_mono Y a

lemma ps_in (Y : Lay n Z f κ) {p e d : ℕ} (h : Ct Z p) (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    (ps n Z κ p ≤ d ↔ p ≤ e) ∧ (ps n Z κ p ≤ d + 1 ↔ p ≤ e + 1) := by
  have a1 := ps_ct Y h e
  have a2 := ps_ct Y h (e + 1)
  by_cases g : e < 3 * Z
  · by_cases g' : e = 0 ∨ e % 3 ≠ 0
    · have := ps_unit Y g g'
      rw [← a1, ← a2]; constructor <;> constructor <;> intro _ <;> omega
    · have a3 := ps_ct Y h (e + 2)
      have u := ps_unit Y (show e + 1 < 3 * Z by omega) (by omega)
      rw [show e + 1 + 1 = e + 2 by ring] at u
      obtain ⟨c1, c2, c3⟩ := h
      by_cases c : p ≤ e
      · have := a1.mpr c
        constructor <;> constructor <;> intro _ <;> omega
      · have := ps_mono Y (show e + 2 ≤ p by omega)
        constructor <;> constructor <;> intro _ <;> omega
  · rw [ps_top Y (by omega)] at h1
    rw [ps_top Y (by omega)] at h2
    omega

def Ds (K : ℕ) (g : ℕ → Bool) (s : Bool) (a b c : ℕ) : Prop :=
  ∀ t ≤ K, g t = (s ^^ (decide (a ≤ t) ^^ (decide (b ≤ t) ^^ decide (c ≤ t))))

lemma Ds.p1 {K g s a b c} (h : Ds K g s a b c) : Ds K g s b a c := fun t ht => by
  rw [h t ht]; cases decide (a ≤ t) <;> cases decide (b ≤ t) <;> cases decide (c ≤ t) <;> rfl
lemma Ds.p2 {K g s a b c} (h : Ds K g s a b c) : Ds K g s a c b := fun t ht => by
  rw [h t ht]; cases decide (a ≤ t) <;> cases decide (b ≤ t) <;> cases decide (c ≤ t) <;> rfl

lemma Ds.no {K g s a b c} (h : Ds K g s a b c) (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2))
    (h0 : 0 < a) (h1 : b = a + 1) (h2 : b ≤ K) (h3 : c ≠ a) (h4 : c ≠ b) : False := by
  subst h1
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have e1 := h t (by omega)
  have e2 := h (t + 1) (by omega)
  have e3 := h (t + 2) (by omega)
  have i := isl t
  rw [e1, e2, e3, decide_eq_false (show ¬ t + 1 ≤ t by omega), decide_eq_false (show ¬ t + 1 + 1 ≤ t by omega),
    decide_eq_true (show t + 1 ≤ t + 1 by omega), decide_eq_false (show ¬ t + 1 + 1 ≤ t + 1 by omega),
    decide_eq_true (show t + 1 ≤ t + 2 by omega), decide_eq_true (show t + 1 + 1 ≤ t + 2 by omega),
    show decide (c ≤ t + 1) = decide (c ≤ t) from decide_eq_decide.mpr (by omega),
    show decide (c ≤ t + 2) = decide (c ≤ t) from decide_eq_decide.mpr (by omega)] at i
  revert i
  cases s <;> cases decide (c ≤ t) <;> simp
end lay

def Wc (n : ℕ) (f : ℕ → Bool) (s : Bool) (u v k : ℕ) : Prop :=
  f 0 = s ∧ ∀ m ≤ n - 1, f (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))

lemma dl {a b c d : ℕ} (h : a < b ↔ c < d) : decide (a < b) = decide (c < d) := decide_eq_decide.mpr h
lemma dd {a b c d : ℕ} (h : a ≤ b ↔ c < d) : decide (a ≤ b) = decide (c < d) := decide_eq_decide.mpr h

lemma fill {n : ℕ} {s : Bool} {u v k : ℕ} {f : ℕ → Bool}
    (h : Wc n f s u v k) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {q : ℕ} (hq : q < n - 1) (h1 : q ≠ u) (h2 : q ≠ v) (h3 : q ≠ k) :
    f (2 * q + 2) = f (2 * q + 1) := by
  have e : f (2 * q + 3) = f (2 * q + 1) := by
    rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring, h.2 (q + 1) (by omega), h.2 q (by omega),
      dl (show u < q + 1 ↔ u < q by omega), dl (show v < q + 1 ↔ v < q by omega),
      dl (show k < q + 1 ↔ k < q by omega)]
  by_contra hne
  exact hne ((isl (2 * q + 1) (Ne.symm hne)).trans e)

def lt (f : ℕ → Bool) (t : ℕ) : ℕ := (f (t + 1) == f t).toNat

lemma lt_lt (f : ℕ → Bool) (t : ℕ) : lt f t < 2 := by
  unfold lt; cases (f (t + 1) == f t) <;> decide

lemma lt_eq (f : ℕ → Bool) (t : ℕ) : f (t + 1) = (f t ^^ decide (lt f t = 0)) := by
  unfold lt; cases f (t + 1) <;> cases f t <;> rfl

lemma lt_one (f : ℕ → Bool) (t : ℕ) : lt f t = 1 ↔ f (t + 1) = f t := by
  unfold lt; cases f (t + 1) <;> cases f t <;> simp

lemma ex_std {n : ℕ} {f : ℕ → Bool} {s : Bool} {u v k : ℕ} (h : Wc n f s u v k)
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (h1 : u ≠ v) (h2 : u ≠ k) (h3 : v ≠ k)
    (hn : 1 ≤ n) :
    Ds (2 * n - 1) f s (2 * u + 2 + lt f (2 * u + 1)) (2 * v + 2 + lt f (2 * v + 1)) (2 * k + 2 + lt f (2 * k + 1)) := by
  have a1 := lt_lt f (2 * u + 1)
  have a2 := lt_lt f (2 * v + 1)
  have a3 := lt_lt f (2 * k + 1)
  intro t ht
  rcases t with _ | t
  · rw [h.1, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; simp
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [h.2 q (by omega), dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 1 ↔ u < q by omega),
      dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 1 ↔ v < q by omega),
      dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 1 ↔ k < q by omega)]
  · have b0 := h.2 q (by omega)
    by_cases c1 : q = u
    · subst c1
      rw [lt_eq f, b0, dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 1 + 1 ↔ v < q by omega),
        dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 1 + 1 ↔ k < q by omega),
        show decide (2 * q + 2 + lt f (2 * q + 1) ≤ 2 * q + 1 + 1) = decide (lt f (2 * q + 1) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 1) = 0) = z
      cases s <;> cases z <;> cases decide (v < q) <;> cases decide (k < q) <;> rfl
    by_cases c2 : q = v
    · subst c2
      rw [lt_eq f, b0, dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 1 + 1 ↔ u < q by omega),
        dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 1 + 1 ↔ k < q by omega),
        show decide (2 * q + 2 + lt f (2 * q + 1) ≤ 2 * q + 1 + 1) = decide (lt f (2 * q + 1) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 1) = 0) = z
      cases s <;> cases z <;> cases decide (u < q) <;> cases decide (k < q) <;> rfl
    by_cases c3 : q = k
    · subst c3
      rw [lt_eq f, b0, dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 1 + 1 ↔ u < q by omega),
        dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 1 + 1 ↔ v < q by omega),
        show decide (2 * q + 2 + lt f (2 * q + 1) ≤ 2 * q + 1 + 1) = decide (lt f (2 * q + 1) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 1) = 0) = z
      cases s <;> cases z <;> cases decide (u < q) <;> cases decide (v < q) <;> rfl
    · have e := fill h isl (q := q) (by omega) c1 c2 c3
      rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring, e, b0,
        dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 2 ↔ u < q by omega),
        dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 2 ↔ v < q by omega),
        dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 2 ↔ k < q by omega)]

lemma ex_x {n i j : ℕ} {f : ℕ → Bool} {s : Bool} (hj : j < n - 2) (hij : i < j) (x0 : f 0 = s) (x1 : f 1 = !s)
    (hw : ∀ m ≤ n - 2, f (2 * m + 2) = (!s ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (anti : f (0 + (2 * n - 1)) = !(f 0)) :
    Ds (2 * n - 1) f s (2 * i + 3 + lt f (2 * i + 2)) (2 * j + 3 + lt f (2 * j + 2)) 1 := by
  have a1 := lt_lt f (2 * i + 2)
  have a2 := lt_lt f (2 * j + 2)
  intro t ht
  rcases t with _ | _ | t
  · rw [x0, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; simp
  · rw [x1, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; simp
  rw [decide_eq_true (show 1 ≤ t + 1 + 1 by omega)]
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring, hw q (by omega),
      dd (show 2 * i + 3 + lt f (2 * i + 2) ≤ 2 * q + 2 ↔ i < q by omega),
      dd (show 2 * j + 3 + lt f (2 * j + 2) ≤ 2 * q + 2 ↔ j < q by omega)]
    cases s <;> cases decide (i < q) <;> cases decide (j < q) <;> rfl
  · have b0 := hw q (by omega)
    rw [show 2 * q + 1 + 1 + 1 = 2 * q + 2 + 1 by ring]
    by_cases c1 : q = i
    · subst c1
      rw [lt_eq f, b0, dd (show 2 * j + 3 + lt f (2 * j + 2) ≤ 2 * q + 2 + 1 ↔ j < q by omega),
        show decide (2 * q + 3 + lt f (2 * q + 2) ≤ 2 * q + 2 + 1) = decide (lt f (2 * q + 2) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 2) = 0) = z
      cases s <;> cases z <;> cases decide (j < q) <;> rfl
    by_cases c2 : q = j
    · subst c2
      rw [lt_eq f, b0, dd (show 2 * i + 3 + lt f (2 * i + 2) ≤ 2 * q + 2 + 1 ↔ i < q by omega),
        show decide (2 * q + 3 + lt f (2 * q + 2) ≤ 2 * q + 2 + 1) = decide (lt f (2 * q + 2) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 2) = 0) = z
      cases s <;> cases z <;> cases decide (i < q) <;> rfl
    rw [dd (show 2 * i + 3 + lt f (2 * i + 2) ≤ 2 * q + 2 + 1 ↔ i < q by omega),
      dd (show 2 * j + 3 + lt f (2 * j + 2) ≤ 2 * q + 2 + 1 ↔ j < q by omega)]
    by_cases c3 : q = n - 2
    · rw [show 2 * q + 2 + 1 = 0 + (2 * n - 1) by omega, anti, x0, decide_eq_true (show i < q by omega),
        decide_eq_true (show j < q by omega)]
      cases s <;> rfl
    · have e : f (2 * q + 4) = f (2 * q + 2) := by
        rw [show 2 * q + 4 = 2 * (q + 1) + 2 by ring, hw (q + 1) (by omega), b0,
          dl (show i < q + 1 ↔ i < q by omega), dl (show j < q + 1 ↔ j < q by omega)]
      have e' : f (2 * q + 2 + 1) = f (2 * q + 2) := by
        by_contra hne
        exact hne ((isl (2 * q + 2) (Ne.symm hne)).trans e)
      rw [e', b0]
      cases s <;> cases decide (i < q) <;> cases decide (j < q) <;> rfl

structure Mm (n Z S : ℕ) (κ : ℕ → ℕ) (q : ℕ) (f : ℕ → Bool) (m : ℕ) : Prop where
  lt : m < 8
  ds : Ds (2 * n - 1) f (b1 q 0) (ps n Z κ (p1 q m)) (ps n Z κ (p2 q m)) (ps n Z κ (p3 q m))
  c1 : Ct Z (p1 q m)
  c2 : Ct Z (p2 q m)
  c3 : Ct Z (p3 q m)
  nb : bad S q m = false
  im : b1 q 1 = false → Wc n f (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)) ∧
    (4 ≤ m ↔ f (2 * κ (ei q 12) + 2) = f (2 * κ (ei q 12) + 1))

section link
variable {n Z f : ℕ} {κ : ℕ → ℕ}

lemma Lay.inj (Y : Lay n Z f κ) {e e' : ℕ} (h : e < e') (h' : e' < Z) : κ e < κ e' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction j with
  | zero => exact (Y.st e (by omega)).1
  | succ j ih => exact (ih (by omega) (by omega)).trans (Y.st (e + j + 1) (by omega)).1

lemma Lay.ne (Y : Lay n Z f κ) {e e' : ℕ} (h1 : e < Z) (h' : e' < Z) (h : e ≠ e') : κ e ≠ κ e' := by
  rcases Nat.lt_or_gt_of_ne h with c | c
  · exact (Y.inj c h').ne
  · exact (Y.inj c h1).ne'

lemma Lay.top (Y : Lay n Z f κ) {e : ℕ} (h : e < Z) : κ e + 2 ≤ n := by
  have := Y.k1
  rcases Nat.eq_or_lt_of_le (show e ≤ Z - 1 by omega) with rfl | g
  · omega
  · have := Y.inj g (by omega); omega

lemma aj_no (Y : Lay n Z f κ) {g : ℕ → Bool} {s : Bool} {a b c : ℕ} (ha : Ct Z a) (hb : Ct Z b) (hc : Ct Z c)
    (h : Ds (2 * n - 1) g s (ps n Z κ a) (ps n Z κ b) (ps n Z κ c)) (n1 : c ≠ a) (n2 : c ≠ b)
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) : aj (SL Z f) a b = false := by
  by_contra k
  rw [Bool.not_eq_false, aj, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.beq_eq, b1_tb] at k
  obtain ⟨rfl, k1, k2⟩ := k
  have z1 := Y.z1
  have l := hb.2.1
  have e1 := ps_zero Y (by omega) k2
  have e2 := ps_unit Y (show a + 1 < 3 * Z by omega) (by omega)
  have t1 := ps_ct Y ha c
  have t2 := ps_ct Y hc a
  have t3 := ps_ct Y hb c
  have t4 := ps_ct Y hc (a + 2)
  have t5 := ps_ct Y ha 0
  have t6 := ps_mono Y (show a + 2 ≤ 3 * Z by omega)
  rw [ps_top Y le_rfl] at t6
  rw [ps_0] at t5
  have h0 := ha.1
  refine h.no isl (by omega) (by rw [show a + 2 = a + 1 + 1 by ring, e2, e1]) t6 (by omega) (by omega)

lemma mm_std (Y : Lay n Z f κ) {q : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = false) (e1 : ei q 4 < Z) (e2 : ei q 8 < Z)
    (e3 : ei q 12 < Z) (n1 : ei q 4 ≠ ei q 8) (n2 : ei q 12 ≠ ei q 4) (n3 : ei q 12 ≠ ei q 8)
    (h : Wc n g (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) :
    ∃ m, Mm n Z (SL Z f) κ q g m := by
  have D := ex_std h isl (Y.ne e1 e2 n1) (Y.ne e1 e3 n2.symm) (Y.ne e2 e3 n3.symm) (by have := Y.top e1; omega)
  have a1 := lt_lt g (2 * κ (ei q 4) + 1)
  have a2 := lt_lt g (2 * κ (ei q 8) + 1)
  have a3 := lt_lt g (2 * κ (ei q 12) + 1)
  have l3 := lt_one g (2 * κ (ei q 12) + 1)
  rw [show 2 * κ (ei q 12) + 1 + 1 = 2 * κ (ei q 12) + 2 by ring] at l3
  generalize lt g (2 * κ (ei q 4) + 1) = g1 at *
  generalize lt g (2 * κ (ei q 8) + 1) = g2 at *
  generalize lt g (2 * κ (ei q 12) + 1) = g3 at *
  have P1 : p1 q (g1 + 2 * g2 + 4 * g3) = 3 * ei q 4 + 2 + g1 := by rw [p1, h0, cond_false]; omega
  have P2 : p2 q (g1 + 2 * g2 + 4 * g3) = 3 * ei q 8 + 2 + g2 := by rw [p2, h0, cond_false]; omega
  have P3 : p3 q (g1 + 2 * g2 + 4 * g3) = 3 * ei q 12 + 2 + g3 := by rw [p3, h0, cond_false]; omega
  have ev : ∀ e r, e < Z → r < 2 → ps n Z κ (3 * e + 2 + r) = 2 * κ e + 2 + r := by
    intro e r he hr
    have := ps_c (n := n) (Z := Z) (κ := κ) e (r + 1) (by omega) he
    rw [show 3 * e + 2 + r = 3 * e + 1 + (r + 1) by ring, this]; ring
  have C1 : Ct Z (3 * ei q 4 + 2 + g1) := ⟨by omega, by omega, by omega⟩
  have C2 : Ct Z (3 * ei q 8 + 2 + g2) := ⟨by omega, by omega, by omega⟩
  have C3 : Ct Z (3 * ei q 12 + 2 + g3) := ⟨by omega, by omega, by omega⟩
  rw [← ev _ _ e1 a1, ← ev _ _ e2 a2, ← ev _ _ e3 a3] at D
  refine ⟨g1 + 2 * g2 + 4 * g3, by omega, by rw [P1, P2, P3]; exact D, by rw [P1]; exact C1, by rw [P2]; exact C2,
    by rw [P3]; exact C3, ?_, fun _ => ⟨h, by rw [← l3]; omega⟩⟩
  rw [bad, h0, cond_false, P1, P2, P3]
  rw [aj_no Y C1 C2 C3 D (by omega) (by omega) isl, aj_no Y C2 C1 C3 D.p1 (by omega) (by omega) isl,
    aj_no Y C1 C3 C2 D.p2 (by omega) (by omega) isl, aj_no Y C3 C1 C2 D.p2.p1 (by omega) (by omega) isl,
    aj_no Y C2 C3 C1 D.p1.p2 (by omega) (by omega) isl, aj_no Y C3 C2 C1 D.p2.p1.p2 (by omega) (by omega) isl]
  rfl

lemma mm_x (Y : Lay n Z f κ) {q i j : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = true) (e1 : ei q 4 + 1 < Z) (e2 : ei q 8 + 1 < Z)
    (k1 : κ (ei q 4) = i) (k1' : κ (ei q 4 + 1) = i + 1) (k2 : κ (ei q 8) = j) (k2' : κ (ei q 8 + 1) = j + 1)
    (hj : j < n - 2) (hij : i < j) (x0 : g 0 = b1 q 0) (x1 : g 1 = !(b1 q 0))
    (hw : ∀ m ≤ n - 2, g (2 * m + 2) = (!(b1 q 0) ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) (anti : g (0 + (2 * n - 1)) = !(g 0)) :
    ∃ m, Mm n Z (SL Z f) κ q g m := by
  have D := ex_x hj hij x0 x1 hw isl anti
  have a1 := lt_lt g (2 * i + 2)
  have a2 := lt_lt g (2 * j + 2)
  generalize lt g (2 * i + 2) = g1 at *
  generalize lt g (2 * j + 2) = g2 at *
  have P1 : p1 q (g1 + 2 * g2) = 3 * ei q 4 + 3 + 2 * g1 := by rw [p1, h0, cond_true]; omega
  have P2 : p2 q (g1 + 2 * g2) = 3 * ei q 8 + 3 + 2 * g2 := by rw [p2, h0, cond_true]; omega
  have P3 : p3 q (g1 + 2 * g2) = 1 := by rw [p3, h0, cond_true]
  have ev : ∀ e r, e + 1 < Z → r < 2 → κ (e + 1) = κ e + 1 → ps n Z κ (3 * e + 3 + 2 * r) = 2 * κ e + 3 + r := by
    intro e r he hr hk
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact ps_c (n := n) (Z := Z) (κ := κ) e 2 (by omega) (by omega)
    · have := ps_c (n := n) (Z := Z) (κ := κ) (e + 1) 1 (by omega) he
      rw [show 3 * e + 3 + 2 * 1 = 3 * (e + 1) + 1 + 1 by ring, this, hk]; ring
  have one : ps n Z κ 1 = 1 := by
    have := ps_c (n := n) (Z := Z) (κ := κ) 0 0 (by omega) Y.z0
    rw [Y.k0] at this; exact this
  have E1 := ev _ _ e1 a1 (by rw [k1, k1'])
  have E2 := ev _ _ e2 a2 (by rw [k2, k2'])
  rw [k1] at E1
  rw [k2] at E2
  have Dorig := D
  refine ⟨g1 + 2 * g2, by omega, by rw [P1, P2, P3, one, E1, E2]; exact D, by rw [P1]; exact ⟨by omega, by omega, by omega⟩,
    by rw [P2]; exact ⟨by omega, by omega, by omega⟩, by rw [P3]; exact ⟨by omega, by omega, by omega⟩, ?_, fun h => ?_⟩
  · rw [bad, h0, cond_true, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · cases r : Nat.ble 4 (g1 + 2 * g2) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true r; omega
    · by_contra hadj
      rw [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hadj
      have hj_eq : j = i + 1 := by rw [← k2, ← hadj.1, k1']
      have hg1 : g1 = 1 := by omega
      have hg2 : g2 = 0 := by omega
      exact Dorig.no isl (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [h0] at h; cases h

lemma Mm.rd (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {t : ℕ} (ht : t < 40) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 39 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 39 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {e d : ℕ} (he : e < 39)
    (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    g d = (wd q m).testBit e ∧ g (d + 1) = (wd q m).testBit (e + 1) := by
  have b : ps n Z κ (e + 1) ≤ 2 * n - 1 := by
    have := ps_mono Y (show e + 1 ≤ 39 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 39 by have := Y.z1; omega)] at this
  have i1 := ps_in Y M.c1 h1 h2
  have i2 := ps_in Y M.c2 h1 h2
  have i3 := ps_in Y M.c3 h1 h2
  rw [wd_tb (by omega), wd_tb (by omega), M.ds _ (by omega), M.ds _ (by omega), decide_eq_decide.mpr i1.1,
    decide_eq_decide.mpr i2.1, decide_eq_decide.mpr i3.1, decide_eq_decide.mpr i1.2,
    decide_eq_decide.mpr i2.2, decide_eq_decide.mpr i3.2]
  exact ⟨rfl, rfl⟩
/-- Order of two points with the direction `D` at tick `t`. -/
def Zo (K D t : ℕ) : Bool := if D < K then decide (D < t) else decide (t ≤ D - K)

lemma Zo_tt {K D t : ℕ} : Zo K D t = true ↔ (D < K ∧ D < t) ∨ (K ≤ D ∧ t ≤ D - K) := by
  unfold Zo
  split_ifs <;> simp <;> omega

lemma Zo_rev {K D E t : ℕ} (h : E + K = D ∨ D + K = E) (h1 : D < 2 * K) (h2 : E < 2 * K) : Zo K E t = !(Zo K D t) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, Zo_tt, Zo_tt]
  omega

lemma Zo_tr {K a b c t : ℕ} (ha : a < 2 * K) (hb : b < 2 * K) (hc : c < 2 * K) (ht : t ≤ K)
    (h : let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn a b
      let v := turn b c
      let w := turn c a
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K))
    (h1 : Zo K a t = true) (h2 : Zo K b t = true) : Zo K c t = false := by
  rw [← Bool.not_eq_true]
  rw [Zo_tt] at *
  intro h3
  dsimp only at h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> split_ifs at h <;> omega
end link
section close
variable {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}

lemma differ (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) {x y : Fin N} (h : x ≠ y) :
    ∃ t < 2 * n - 1, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
  have key : ∀ x y : Fin N, x ≠ y → d x y < 2 * n - 1 →
      ∃ t < 2 * n - 1, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
    intro x y h hk
    obtain ⟨f1, f2⟩ := fit x y h
    obtain ⟨g1, g2⟩ := fit y x h.symm
    have e : d y x = d x y + (2 * n - 1) := by
      rcases rev x y h with r | r
      · omega
      · exact r.symm
    rw [e, anti] at g1
    rw [e, show d x y + (2 * n - 1) + 1 = d x y + 1 + (2 * n - 1) by ring, anti] at g2
    refine ⟨_, hk, ?_, ?_⟩
    · rw [f1]; intro c; rw [← c] at g1; simp at g1
    · rw [f2]; intro c; rw [← c] at g2; simp at g2
  by_cases hk : d x y < 2 * n - 1
  · exact key x y h hk
  · have := rev x y h
    have := bd x y h
    have := bd y x h.symm
    obtain ⟨t, ht, a, c⟩ := key y x h.symm (by omega)
    exact ⟨t, ht, a.symm, c.symm⟩

lemma step (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k : ℕ} {x y : Fin N}
    (hx : Wc n (b x) s u v k) (hy : Wc n (b y) s u v (k + 1))
    (hk : k + 1 < n - 1) (h1 : u ≠ k) (h2 : u ≠ k + 1) (h3 : v ≠ k)
    (h4 : v ≠ k + 1) (hh : b x (2 * k + 2) = b x (2 * k + 1)) : b y (2 * k + 4) = b y (2 * k + 3) := by
  have odd : ∀ m ≤ n - 1, m ≠ k + 1 → b x (2 * m + 1) = b y (2 * m + 1) := by
    intro m hm hne
    rw [hx.2 m hm, hy.2 m hm, dl (show k < m ↔ k + 1 < m by omega)]
  have nk : b x (2 * k + 3) = !(b y (2 * k + 3)) := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, hx.2 _ (by omega), hy.2 _ (by omega),
      decide_eq_true (show k < k + 1 by omega), decide_eq_false (show ¬ k + 1 < k + 1 by omega)]
    cases s <;> cases decide (u < k + 1) <;> cases decide (v < k + 1) <;> rfl
  have hne : x ≠ y := by
    rintro rfl
    cases h : b x (2 * k + 3) <;> rw [h] at nk <;> simp at nk
  have fy := fill hy (isl y) (q := k) (by omega) (Ne.symm h1) (Ne.symm h3) (by omega)
  have fx := fill hx (isl x) (q := k + 1) (by omega) (Ne.symm h2) (Ne.symm h4) (by omega)
  obtain ⟨t, ht, d1, d2⟩ := differ bd rev anti fit hne
  have : t = 2 * k + 2 ∨ t = 2 * k + 3 := by
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · by_cases c : q = k + 1
      · left; omega
      · exact absurd (odd q (by omega) c) d2
    · by_cases c : q = k + 1
      · right; omega
      · exact absurd (odd q (by omega) c) d1
  rcases this with rfl | rfl
  · exact absurd (by rw [hh, fy]; exact odd k (by omega) (by omega)) d1
  · rw [show 2 * k + 3 + 1 = 2 * (k + 1) + 2 by ring, fx, show 2 * (k + 1) + 1 = 2 * k + 3 by ring, nk] at d2
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] at d2
    revert d2
    cases b y (2 * k + 3) <;> cases b y (2 * k + 4) <;> simp

lemma chain (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k H : ℕ}
    (full : ∀ m, k ≤ m → m < H → m < n - 1 → m ≠ u → m ≠ v → ∃ x, Wc n (b x) s u v m)
    (_huv : u < v) (_hv : v < n - 1) {x : Fin N} (hx : Wc n (b x) s u v k)
    (hh : b x (2 * k + 2) = b x (2 * k + 1)) : ∀ (j : ℕ) (y : Fin N), k + j ≤ H → k + j < n - 1 → (u < k ∨ k + j < u) →
    (v < k ∨ k + j < v) → Wc n (b y) s u v (k + j) → b y (2 * (k + j) + 2) = b y (2 * (k + j) + 1) := by
  intro j
  induction j with
  | zero =>
    intro y _ _ _ _ hy
    have : x = y := by
      by_contra hne
      obtain ⟨t, _, a1, a2⟩ := differ bd rev anti fit hne
      rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
      · exact a2 (by rw [hx.2 m (by omega), hy.2 m (by omega)]; rfl)
      · exact a1 (by rw [hx.2 m (by omega), hy.2 m (by omega)]; rfl)
    subst this
    exact hh
  | succ j ih =>
    intro y h0 h1 h2 h3 hy
    obtain ⟨z, hz⟩ := full (k + j) (by omega) (by omega) (by omega) (by omega) (by omega)
    have := ih z (by omega) (by omega) (by omega) (by omega) hz
    have hy' : Wc n (b y) s u v (k + j + 1) := hy
    have g1 : k + j + 1 < n - 1 := by omega
    have g2 : u ≠ k + j := by omega
    have g3 : u ≠ k + j + 1 := by omega
    have g4 : v ≠ k + j := by omega
    have g5 : v ≠ k + j + 1 := by omega
    exact step bd rev anti isl fit hz hy' g1 g2 g3 g4 g5 this


lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {a c e A C E q : ℕ} (hAE : A + 2 < C ∧ C + 2 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (C) = c ∧ κ (C + 1) = c + 1)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e) (_kC : κ (C - 1) = c - 1)
    (h : nx A C E q = true) (h48 : ei q 4 < ei q 8) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z)
    (n1 : ei q 12 ≠ ei q 4) (n2 : ei q 12 ≠ ei q 8) :
    ¬ (b1 q 0 = true ∧ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ) = {a, c, e}) := by
  have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
    intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
  rintro ⟨hs, heq⟩
  have mem : ∀ z ∈ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ), z = a ∨ z = c ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (κ (ei q 4)) (by simp)
  have m2 := mem (κ (ei q 8)) (by simp)
  have m3 := mem (κ (ei q 12)) (by simp)
  have e1 : ei q 4 = A ∨ ei q 4 = C ∨ ei q 4 = E := by
    rcases m1 with m1 | m1 | m1
    · exact Or.inl (iq (by omega) (by omega) (m1.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq (by omega) (by omega) (m1.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq (by omega) hE (m1.trans kE.2.symm)))
  have e2 : ei q 8 = A ∨ ei q 8 = C ∨ ei q 8 = E := by
    rcases m2 with m2 | m2 | m2
    · exact Or.inl (iq h8 (by omega) (m2.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h8 (by omega) (m2.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h8 hE (m2.trans kE.2.symm)))
  have e3 : ei q 12 = A ∨ ei q 12 = C ∨ ei q 12 = E := by
    rcases m3 with m3 | m3 | m3
    · exact Or.inl (iq h12 (by omega) (m3.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h12 (by omega) (m3.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h12 hE (m3.trans kE.2.symm)))
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;> omega

theorem close {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {a c e : ℕ} (hae : a + 2 < c ∧ c + 2 < e) (he : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))
    {A C E : ℕ} (hAE : A + 2 < C ∧ C + 2 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (C) = c ∧ κ (C + 1) = c + 1)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e) (kC : κ (C - 1) = c - 1)
    {P Q : ℕ} {T : Tr} (h : ckA Z f A C E P Q T = true) : False := by
  have wnk : ∀ e1 e2, ((wn1 A C e1 && wn1 A C e2) || (wn2 C E e1 && wn2 C E e2)) = true →
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
      ({κ e1, κ e2} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1} := by
    intro e1 e2 hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, wn1, wn2, Nat.beq_eq] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.1, kA.2.2.2]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.1, kA.2.2.2]
    · right
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      have q1 : c - 1 + 1 = c := by omega
      have q3 : e - 1 + 1 = e := by omega
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kC, kA.2.2.1, kE.1, kE.2, q1, q3]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kC, kA.2.2.1, kE.1, kE.2, q1, q3]
  have ex : ∀ r, okc Z A C E r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x, mm_x Y (i := a) (j := c) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)⟩
        | false =>
          exact ⟨y, mm_x Y (i := a) (j := c) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x', mm_x Y (i := c - 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kC)
            (by rw [hr1, show C - 1 + 1 = C by omega, kA.2.2.1]; omega) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).1
              rw [t0, h']; simp) (isl x') (anti x' 0)⟩
        | false =>
          exact ⟨y', mm_x Y (i := c - 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kC)
            (by rw [hr1, show C - 1 + 1 = C by omega, kA.2.2.1]; omega) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).2
              rw [t0, h']; simp) (isl y') (anti y' 0)⟩
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hAE hE kA kE kC h7 h1 h2 h3 h4 h5)
      exact ⟨z, mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z)⟩
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) κ (cd Q u) (b z) m) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => M⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 M using pick
  have Z39 : 3 * Z ≤ 39 := by have := Y.z1; omega
  have top : ps n Z κ 39 = 2 * n - 1 := ps_top Y Z39
  have le : ∀ t, t < 40 → ps n Z κ t ≤ 2 * n - 1 := by
    intro t ht; rw [← top]; exact ps_mono Y (by omega)
  have slot : ∀ e₀ < 2 * n - 1, ∃ e < 39, ps n Z κ e ≤ e₀ ∧ e₀ < ps n Z κ (e + 1) := by
    intro e₀ he
    by_contra g
    have : ∀ e, e ≤ 39 → ps n Z κ e ≤ e₀ := by
      intro e
      induction e with
      | zero => intro _; rw [ps_0]; omega
      | succ e ih =>
        intro h
        have ih' := ih (by omega)
        by_contra hlt
        exact g ⟨e, by omega, ih', by omega⟩
    have := this 39 le_rfl
    omega
  have dm : ∀ u, (8 * u + m u) / 8 = u ∧ (8 * u + m u) % 8 = m u := by
    intro u; have := m8 u; constructor <;> omega
  have main_fl : ∀ u v, u < P → v < P → pt u ≠ pt v → d (pt u) (pt v) < 2 * n - 1 → ∃ e < 39,
      (∀ t, t < 40 → Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t) = decide (e < t)) ∧
      (tab (fun k => us (SL Z f) (wd (cd Q (k / 8)) (k % 8))) (8 * P)).testBit (40 * (8 * u + m u) + e) = true ∧
      (tab (fun k => us (SL Z f) (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)).testBit (40 * (8 * v + m v) + e) = true := by
    intro u v hu hv hne hd
    obtain ⟨e, he, h1, h2⟩ := slot _ hd
    obtain ⟨f1, f2⟩ := fit _ _ hne
    obtain ⟨g1, g2⟩ := fit _ _ hne.symm
    have r := rev _ _ hne
    have e1 : d (pt v) (pt u) = d (pt u) (pt v) + (2 * n - 1) := by omega
    rw [e1, anti] at g1
    rw [e1, show d (pt u) (pt v) + (2 * n - 1) + 1 = d (pt u) (pt v) + 1 + (2 * n - 1) by ring, anti] at g2
    obtain ⟨a1, a2⟩ := (M u hu).sl Y he h1 h2
    obtain ⟨b1', b2'⟩ := (M v hv).sl Y he h1 h2
    have sb : (SL Z f).testBit e = true := by
      by_contra g
      have := ps_zero Y he (by simpa using g)
      omega
    have mu := m8 u
    have mv := m8 v
    refine ⟨e, he, fun t ht => ?_, ?_, ?_⟩
    · rw [Zo, if_pos hd]
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · by_contra g
        have := ps_mono Y (show t ≤ e by omega); omega
      · have := ps_mono Y (show e + 1 ≤ t by omega); omega
    · refine tab_tb ?_ _ (by omega)
      rw [(dm u).1, (dm u).2]
      exact us_tb (by rw [← a1, f1]) (by rw [← a2, f2]) sb
    · refine tab_tb ?_ _ (by omega)
      rw [(dm v).1, (dm v).2]
      refine us_tb ((cm_tb _ _).mpr ⟨by omega, ?_⟩) ((cm_tb _ _).mpr ⟨by omega, ?_⟩) sb
      · rw [← b1']; simpa using g1
      · rw [← b2']; simpa using g2
  refine ck_ok (P := P) (rm₀ := bits (fun k => bad (SL Z f) (cd Q (k / 8)) (k % 8)) (8 * P))
    (Z := fun u v t => Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t)) (m := m) (R := fun u v => pt u ≠ pt v)
    ?_ hP T _ _ ?_ h
  · refine ⟨m8, ?_, fun u v h => h.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv hd he
      rw [df, Bool.not_eq_true'] at hd
      refine Nat.ne_of_beq_eq_false hd (Nat.eq_of_testBit_eq fun t => ?_)
      rw [Nat.zero_testBit, land_tb, land_tb, xor_tb]
      cases h1 : (mk (cd Q u)).testBit t with
      | false => simp
      | true =>
        cases h2 : (mk (cd Q v)).testBit t with
        | false => simp
        | true =>
          obtain ⟨ht, a1⟩ := mk_tb (m8 u) h1
          obtain ⟨_, a2⟩ := mk_tb (m8 v) h2
          rw [← a1, ← a2, ← (M u hu).rd Y ht, ← (M v hv).rd Y ht, he]; simp
    · intro u v h t _
      exact Zo_rev (rev _ _ h) (bd _ _ h) (bd _ _ h.symm)
    · intro u v w h1 h2 h3 t ht z1 z2
      have a := Zo_tr (bd _ _ h1) (bd _ _ h2) (bd _ _ h3.symm) (le t ht) (tri _ _ _ h1 h2 h3) z1 z2
      rw [Zo_rev (rev _ _ h3.symm) (bd _ _ h3.symm) (bd _ _ h3), a]; rfl
    · intro u v hu hv hne
      by_cases hd : d (pt u) (pt v) < 2 * n - 1
      · obtain ⟨e, he, a, b, c⟩ := main_fl u v hu hv hne hd
        exact ⟨e, he, Or.inl ⟨a, b, c⟩⟩
      · have r := rev _ _ hne
        have r1 := bd _ _ hne
        have r2 := bd _ _ hne.symm
        obtain ⟨e, he, a, b, c⟩ := main_fl v u hv hu hne.symm (by omega)
        refine ⟨e, he, Or.inr ⟨fun t ht => ?_, c, b⟩⟩
        rw [Zo_rev (rev _ _ hne.symm) r2 r1, a t ht, ← decide_not]
        exact decide_eq_decide.mpr (by omega)
    · intro u v hu hv hi h4
      simp only [im, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hi
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := hi
      have i3 : b1 (cd Q u) 0 = b1 (cd Q v) 0 := by
        revert i3; cases b1 (cd Q u) 0 <;> cases b1 (cd Q v) 0 <;> decide
      obtain ⟨w1, l1⟩ := (M u hu).im i1
      obtain ⟨w2, l2⟩ := (M v hv).im i2
      rw [l1] at h4
      rw [l2]
      rw [← i4, ← i5, ← i3] at w2
      have m3 : κ (ei (cd Q u) 12) ≤ κ (ei (cd Q v) 12) := by
        rcases Nat.eq_or_lt_of_le i8 with eq | lt
        · rw [eq]
        · exact (Y.inj lt i9).le
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le m3
      rw [hr] at w2 ⊢
      have t1 := Y.top i9
      have t2 := Y.top i7
      have hu_ok := hQ u hu
      unfold okc at hu_ok
      rw [i1, cond_false] at hu_ok
      simp only [Bool.and_eq_true] at hu_ok
      have hwn := wnk _ _ hu_ok.2.2.2.2.2.1
      refine chain bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full _ _ _ k (Y.inj i6 i7) (by omega) h1 h2 h3 hwn ?_)
        (Y.inj i6 i7) (by omega) w1 h4 r _ le_rfl (by omega) ?_ ?_ w2
      · rintro ⟨hs, hset⟩
        have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
          intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
        rcases i12 with i12 | ⟨c12, c14, c24⟩
        · rw [hs] at i12; cases i12
        · have u_mem : κ (ei (cd Q u) 4) ∈ ({a, c, e} : Finset ℕ) := by rw [← hset]; simp
          have v_mem : κ (ei (cd Q u) 8) ∈ ({a, c, e} : Finset ℕ) := by rw [← hset]; simp
          have k_mem : k ∈ ({a, c, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at u_mem v_mem k_mem
          have eu : ei (cd Q u) 4 = A ∨ ei (cd Q u) 4 = C ∨ ei (cd Q u) 4 = E := by
            rcases u_mem with h' | h' | h'
            · exact Or.inl (iq (by omega) (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq (by omega) (by omega) (h'.trans kA.2.2.1.symm)))
            · exact Or.inr (Or.inr (iq (by omega) hE (h'.trans kE.2.symm)))
          have ev : ei (cd Q u) 8 = A ∨ ei (cd Q u) 8 = C ∨ ei (cd Q u) 8 = E := by
            rcases v_mem with h' | h' | h'
            · exact Or.inl (iq i7 (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq i7 (by omega) (h'.trans kA.2.2.1.symm)))
            · exact Or.inr (Or.inr (iq i7 hE (h'.trans kE.2.symm)))
          rcases eu with eu | eu | eu <;> rcases ev with ev | ev | ev
          · omega
          · rcases c12 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < e := by rw [← kE.2]; exact Y.inj hlt hE
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = c := by rw [ev]; exact kA.2.2.1
              omega
            · have : e < κ (ei (cd Q u) 12) := by rw [← kE.2]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = c := by rw [ev]; exact kA.2.2.1
              omega
          · rcases c14 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < c := by rw [← kA.2.2.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : c < κ (ei (cd Q u) 12) := by rw [← kA.2.2.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
          · omega
          · omega
          · rcases c24 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < a := by rw [← kA.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = c := by rw [eu]; exact kA.2.2.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : a < κ (ei (cd Q u) 12) := by rw [← kA.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = c := by rw [eu]; exact kA.2.2.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
          · omega
          · omega
          · omega
      · rw [← hr]
        rcases i10 with i10 | i10
        · exact Or.inl (Y.inj i10 (by omega))
        · exact Or.inr (Y.inj i10 (by omega))
      · rw [← hr]
        rcases i11 with i11 | i11
        · exact Or.inl (Y.inj i11 (by omega))
        · exact Or.inr (Y.inj i11 (by omega))
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hex; cases hex
    · intro u hu
      rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
  · refine ⟨fun p q _ _ _ t ht => ?_, fun u hu => ?_⟩
    · have := ((rd_tb _ _ _ _).mp ht).2
      rw [Nat.zero_testBit] at this; cases this
    · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]

end close

def Gd : List ℕ → ℕ → Prop
  | a :: b :: t, f => (a < b ∧ (f % 2 = 0 → b = a + 1)) ∧ Gd (b :: t) (f / 2)
  | _, _ => True

lemma Gd_ok : ∀ (l : List ℕ) (f : ℕ), Gd l f → ∀ e, e + 1 < l.length →
    l.getD e 0 < l.getD (e + 1) 0 ∧ (f.testBit e = false → l.getD (e + 1) 0 = l.getD e 0 + 1) := by
  intro l
  induction l with
  | nil => intro f _ e h; simp at h
  | cons a t ih =>
    intro f h e he
    cases t with
    | nil => simp at he
    | cons b t =>
      obtain ⟨h1, h2⟩ := h
      cases e with
      | zero =>
        refine ⟨h1.1, fun hf => h1.2 ?_⟩
        rw [Nat.testBit_zero] at hf
        have := of_decide_eq_false hf
        omega
      | succ e =>
        have := ih (f / 2) h2 e (by simpa using he)
        rw [Nat.testBit_succ]
        exact this


lemma lay_of {n Z f : ℕ} {l : List ℕ} (hl : l.length = Z) (h : 0 < Z ∧ Z ≤ 13) (g : Gd l f) (h0 : l.getD 0 0 = 0)
    (h1 : l.getD (Z - 1) 0 + 2 = n) : Lay n Z f (fun e => l.getD e 0) :=
  ⟨h.1, h.2, h0, h1, fun e he => Gd_ok l f g e (hl.symm ▸ he)⟩

def Q_G22_L2_R0 : ℕ := 0xa9618a618961a7619761a9518a5189517a517951a65196514a6149614a514951a73197318731a6319631863176313a515731563147314631a721972187219621862176212a51295157214721a32193218321732163211a6119611731163117210a6109610a510951073106310721a9608a608960a7609760a9508a5089507a507950a6509650865076504a904a6049604a504950a7309730a6309630863076303a5039505730563047304630a72097208720a6209620862076202a5029505720562047204620a3209320832073206320532019601a50195017301630172016200a6009600a50095007300630072006200952095306220623
def T_G22_L2_R0 : Tr := (.M 0 0 0 254 (.LM 21 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a3400283000345400325000386b003667003e70003e6c00427f004484004400 1) (.M 0 0 0 247 (.LM 31 0xf60c00ec0c00f7e800f5e000edd400ebcc00f1c400e7c400e3bc00dfa000d00400d60400be0400d7a800d5a400d19c00cf9800d39400cd9400cb8c00c78400bf7800bd7400bb6800b55c00af5800c34800ad4800a538008f3a008e00 3) (.M 0 0 1 247 (.LM 17 0x5e00004a00005eb8005cb4005ab00058a400529c004a9000488c00467c003e70003868004e54003454002a3c000e3e000e04 0) (.M 0 0 2 254 (.LM 23 0x160c00140c00120c006a2f00682b0066270074d40072d00074cc00ec0c00edd000e9c800e5c000e1b00078e80076e40091b2007cf3007aef007ef8007ef4009008007e08 3) (.M 0 0 3 247 (.LM 11 0x8808007e0800890c008704007ef8007cf00082e80078e80074d40016d600160c 2) (.M 0 0 2 251 (.M 0 0 0 253 (.LM 41 0xa04001a17002a3400d00400dfa000345400386b00e3bc003e7000427f00f1c4005e8400424800144a00f5e0006abc00140c00f7e80074d400f60c00ec0c00edd400ebcc00e7c400e3b400d19c00cf9800cd9400cb8800c58000c14400a3340078e80093b6008d36007cf3007ef8009208007e08008c00005e00 1) (.L 262 0x67b74900cf4800b7485bcf4967cd495bcd4967b94967ad4900cf5800cd4800b94867c75967b95967b5595cdf496fb54967b54966a74900cf8c00df6800cf6800b95800cd4c00df4867af8d67ad8d6faf6967af696fad695cd15967af5966cf4d5cd1495bcf4967af496fad4968ad4900df5c00cf5c00df5800d15800cf4c6fc95d6fb95d67b15d6fd1596fc9596fc75968c75968b55967b15967a94d6fc94968b54964ad4967a94900df8c00d18c00d16800cf6000c95c00b95c00c95800cf5000c9486faf8d68af8d68ad8d6faf6968af6967d1616fd15d64d15d5cd15d64d1595cd15968af5967d15164d1495cd14968af4900d16000d15c00d15053b79968cb8d67cb8d6fc98d6fd17166cf6d6fd16968b96967b7696faf6968b96168b3616fd15d64d15d6fcb5d68cb5d67cb5d5cb55d68b35d64b35d64c75963c3595cb55968b35968b95168b35167b74d66a54d66b5495cb5495bb54968b34900c75800c35800c34800c78700d19c00cf9800d19400cf9400cb8c00d17000cf7000cf6c00d16800cf6800cd6800d16400cf6000cb5c00cf5000d19f00d19b00d19700dfa000dd9c00df9000e3bc00e1b800f1c400efc000f5e000f3dc00f7e800f7e400f60c00ec0c00d00400be0400edd400ebcc00f1c400e7c400e3b400dfb400bf7800bd7400b96c00bb6800b96800b76800c96400cb5c00b55c00c75800b55800af5800c34800b54800ad4800a5300093b6009392009366008b3200f7e800f7e400f5e000f3dc00edd400ebcc00f1c400e7c400efc000e3bc00e1b800e3b400dfb400dfa000dd9c00d19c00cf9800df9400d19400cf9400df9000d19000d18c00cf8c00cb8c00c98c00c78400bf7800bd7400df7000d17000cf7000cf6c00cd6c00b96c00df6800d16800cf6800cd6800bb6800b96800b76800d16400c96400cf6000b96000b36000cb5c00c95c00c75c00b95c00b55c00b35c00b15c00c75800c35800b95800b55800b35800b15800af5800cf5000b95000b35000cd4c00b74c00a94c00c34800b94800b74800b54800b34800af4800ad4800a94800a74800a53000f60c00ec0c00920800d00400be04008a00 82 103)) (.M 0 0 1 251 (.M 0 0 3 254 (.L 99 0x344055006854004054205a553434550068800072d00082e4006868005a544164e53452692d2c550082c80072c80068a4005a58416ac9396ac93438a5345c713454692d5c59006ac80068a8005c70005468005c583554c9162eb9355ea9345ea91a38a92a5e712e3a712e3a5d005ea8005c74005e703974d5346abd2f3aa9345c812e5e752f42752f58712e58712f3a712e40592d3e55005e84005e74006abc0052680074d40058a4005c80005a7c005870005cb7005cb30082e80082d4005eb8005e00004a000087040064a8004a9000488c00428000467c00407c005474003e70003868003454002a34001076000a3600890c0074e4006ad00068b8005cb4005eb0005cb0005a80004274005270003a70003a5c004058002e58003e54002c5400100c008808000a04 21 52) (.L 363 0x2e4055005c54004054205c552e5a55205a552e42552e3455212055155a411542412d2a41005c68005a54004254002a402e52692e42692e3e69216a55353e552e3e552d2c55156a41150041156a01154e01005ca4006a7c005c7c004268005a58006a54004e002e38a52e34a515348515388135387d2e387d35347d205c71215e692e38692d5c592e3855353455355441150041103a01273401153401006aa8006a70005c70006a68005e68005c58004240003a000034001534d51a38b9355ea93556713542712e3a71355e693556693552692f52692f3e692e2e592e2e552144411a52011d4401104401293e01273e011a3e01153e01005ea8006aa4005ea4005e7c005c74004474005670004270005668005c5c005a40004440005200003e001a00ad2f3aa93538a52f38a52f34a51a388515388535387d2f387d2e5e75225e75355e71215e712b00712f38692e5e5d2d5e41225e412f3a412d38411d5e012938012738011f38011a3801153801005e74005e70005a70005e5c0056000038001a38bd1730bd003cad3556a92f58a52e58a53556a5355e852e5e85355e7d29587d27587d2f427d2e407d35387d2e5e752f42752242752f3c75355e712b5e713558712f58712e58712d58712752712d3e71213e71203e712f3c712b3c712b5269294e69213e692f3c612e5e5d2f425d2e40592d2a592d3e55213e55203e55355e412d5e412f42412d3e411f38412222412958012758011c58011f44011e44011d3c011c3c011a3c01153c01006acc006aac005e78005678004444003c000012ce0012ae00127a00124600120c00140c00242b004248004240005e88005e84005e78006abc006aac00529c005268004e68004e54006a0000529f0074d4005cb4005cb0005ab00058a400589c005c80005c7c005a7c005870004444004400005cb7005cb30082e8005eb8005eb0005e84005e7c006a00005e00005800005600005200004e00004a00004400003e00008704004a9000488c00448400428000467c00427c00407c005870003e70005268003e68003868004e54003e54003454002a34000a3600890c0087040082e80074d4006acc006abc005eb8005eb4005cb4006ab0005eb0005cb0005ab0006aac005eac005ea80056a8005ea4005ca40058a40056a400589c00529c004a9000488c005e88006a84005e84005c84004484005c80005a80004280006a7c005e7c005c7c005a7c00587c00527c004e7c00467c00447c00427c00407c005e78005678004478005c74005474004474004274003c74005870005670005270004e70004270004070003e70003c70003a70005268004e68004268003e68003c68003868003c60005c5c00425c00305c005a58004058002e58004e54004254004054003e54003c54003854003454002e54002c54004248004444005a40005440004240003e40003a40003840002a40002240002a3400140c00120c008808000a04006a00005e00005800005600005200004e00004a00004400 21 46)) (.M 0 0 0 253 (.LM 20 0xf60c00ec0c00f7e800f5e000edd400ebcc00f1c400e7c400e3bc00dfa000d19c00cf9800cd9400cb8800c58000c14400a334008d3600d004008c00 3) (.M 0 0 2 253 (.LM 25 0xf60c00ec0c00f7e400f3dc00edd400ebcc00e7c400efc000e3bc00e1b800dfa000d17000b96c00b76800b55c00af5800ad4800b93c00a5300095ba00953e008b3200940800d004008a00 3) (.M 0 0 3 253 (.M 0 0 1 254 (.LM 543 0x7eb83f7ab93f6ab93f5eb93f42b93f5e85007ed4007ad4007ebc007ab83f68d53d68d53d5cd53f5ad53d5ad53d7ed13f68bd3f42bd3f40bd3f00bd3d7cb93f5ab93d5ab93d7eb53f7cb53d7cb53f78b53d76b53f68b53d68b53f40853f68813f6801007ed0007cb8007cb40078b40076b40068b4007e84007e803f6cd13e76b93e5eb93e42b93e76b53c6ab53f60b53e60b53d60b53c60b53b60b53460b53e5eb53b5cb53e40b53f7a853e5e853f7c813f7a813f78813e5e813d42813f0481007cf3007ef80078d4007ed0006cd0007ac00068c0007cbc0076b80076b40060b4007a84007c80007a80007880006880007e08004008007e003f5cd53d5cd53c5cd5365cd13f78c13e78c13d78c13b78c13478c13f42c13d40c13f42bd3e42bd3f78b93e78b93d78b93b78b93b78b53c5cb53040b53f7c853d7c853d40853d86813d7c813f78813e78813d78813478813c5e813f48813e48813c48810248813e42812086092082093f7a092478093f7c013f7a013d4a01007ef4007ec0007cc00078c00078bc0078b8006cb8007a94007e90007c90007890007c84008680008280006080007a08007c00007a003f86f53e76c13f42c13e42c13c42c13f42bd3e42bd3c42bd3f62b93e62b93d62b93c62b93b62b93662b93040b53d48953d86914382913e40913f24913e24913c24913f78853e78853e76854382814376813e76813d7681415e814348814148810248813c42813b42813042813f78493e78493e76493d86092486093d86014376013e76014348013b24010086f40086ec007cec0078d00082bc0062b80086900082900078840076840060840076800078480076480048480078080048080068004376f52176f54382ed3e82ed3c72d10072d13c5cc14142bd3c72b93142b93c72b53c70b54342914142910242914140913c40914382853d82853b82853c72853062853b82813c72813c70814142813b82493c7249244a492182093c7209397801124a010082f40082ec0078e40078e0008284006284008248004a484388fd4186f94172f5027cf13d76f13e7aed4172ed3c82e50042e53c82e14172e13f74d53d74d53d5cd53f74d13d72d10042d13f78c53e78c53d78c53b78c53d60c53d76c1345cc1346abd3442bd3f00bd3e00bd3d72b93b72b9366ab93142b92f42b9395cb5355cb5345cb52f40b53d78953d48954376913d7691414a913c4a91414091438285027c853f78853e78853d78853b78854172853d72853b7285315e85434a85414a853f4a853e4a853c4a85314a85024a854172813d48813b48813048812446813942813442812f42813f78493e78493b78494172493b7249414a493f4a493e4a493c4a492544492542494186093c86092586094382013f78013e78013d78013b78013d7601214a01124401394201344201004448005e88005e84005e00006abc006ab80078d40074d40078d00074d00078c40078bc0078940078000082f00082e80082e40082bc008294008608007e08007c08007208008200007200004400004200008708008704008500007ef4007cf40086ec007aec0080e4007ae40076e40074d00072d00072b8006ab80068b8007284006884005e84005c84004a8400448400488000468000428000407c003e6c00366400325000724800444800424800283000488f0014d200144a00083200890c0087080087040085000088fc0086fc0086f80082f8007ef80086f40082f4007ef4007cf40086f00082f0007ef0007cf0007af00082ec007cec007aec0078ec0082e8007ee8007ae80080e4007ae40078e40076e40078e00072e0007ed8007ed4007ad40078d40074d4006cd4007ad00074d00072d0006cd0006ad0007ec4007cc4007ac40078c40076c4006cc4007ac00078c00076c00068c00062c00082bc007ebc007cbc0078bc006abc0068bc0062bc007ab80076b80072b8006ab80068b80062b80060b8005eb80072b40070b4006ab40068b40060b4005eb4005cb4008694008294007e94007c94007a94007894006294008290007a90007890007690006090004a9000488c005e88004a88007a84007684007284006884006084005e84005c84004a84004884004484007280007080006880005e80005a8000488000468000428000407c003e6c00366400325000764800724800484800444800424800283000140c008808008608007e08000804008600008200007e00007c00007a00007800007600007200006800006200005e00004a00004800004400004200 46) (.L 297 0x3f6ab5007ed4007eb43f68d53f5ad53f7cb53f78b53f68b5007ed0007cb40078b40068b43f6cd13e76b53c6ab53f60b53e60b53c60b53460b53e5eb53b5cb53e40b53e5e81007cf3007ef80078d4007ed0006cd00068c0007cbc0076b80076b40060b4007e083f5cd53c5cd5365cd13f78c13e78c13478c13f42c13e42bd3f78b93b78b93b78b53c5cb53040b53f7c853f7a09007ef4007ec0007cc00078c00078b8006cb8007c84006080007a083f86f53e76c13f42c13e42c13c42c13e42bd3f62b93c62b93b62b93662b93f78853e78853e76853e76813b42813042813d86090086f4007cec0078d00062b80078840076840060840076804376f54382ed3e82ed3c72d13c5cc13c72b93142b93c72b53c70b53b82853c72853062853b82814142810082ec0078e40078e00082840062844388fd4186f93e7aed4172ed3c82e53c82e14172e13f74d53f74d1365cd1355cd13f78c53b78c5345cc13e00bd3b72b9366ab9395cb5355cb5345cb53f78853e78853b78854172853b7285315e85414a853f4a853e4a853c4a85314a854172813b48813048813942812f42813e7801005e84005e00006abc006ab80078d40074d40078d00074d00078c40078940078000082f00082e80082e4008294008608007e08005e00008708008704008500007ef4007cf40086ec007aec0080e40076e40074d00072d00072b8006ab80068b80062b8005eb80060b4005eb4005cb4005ab00058a0005098007284005e84005c84004a8400488000468000428000407c003e6c003664004c5000325000424800283800488f0014d200144a000c3a00890c0087080087040085000088fc0086fc0086f80082f8007ef80086f4007ef4007cf40082f0007ef0007cf00082ec007cec007aec0078ec0082e8007ee80080e40078e40076e40078e00072e0007ed8007ed40078d40074d4006cd40074d00072d0006cd0006ad0007ec40078c40076c4006cc40078c00076c00068c00062c0007cbc006abc0062bc0076b80072b8006ab80068b80062b80060b8005eb80072b40070b4006ab40068b40060b4005eb4005cb4005ab00058a0005098008294007e94007c94007894006294007690006090004a90007684007284006084005e84005c84004a84007280005e80005a8000488000468000428000407c003e6c003664004c5000325000424800283800140c008808008608007e08000c04007c00007800006200005e00004a00 45 63)) (.M 0 0 1 254 (.LM 88 0xcf4867b94967b74900b94800b7485cd1495bcd4900d14800cd4868c34966a74900d18400cd4c68a58566cf4d68ad4900d15800cf4c68c75967a94d67a94900d18c00cf5068ad8d68af5967d15100d15c00d15068b35d68ab5100d16400d15468036568cb5d68035568b95167b74d66b54955b20559a00500a00400c75800c34800b94000c78700cb8c00d17000cf6c00cd6800cb5c00d00400d19f00d19b00d19700dfa000b34000db6700e3bc00e3b400e7c400b96c00b76800b55c00af5800ad4800a53000ebcf009742008b3200edd400d19c00cf9800d19400cf7000cd6c00b35c00b35400b95000ab5000b74c00a94c00b54800a94800a74800ec0c00960800d004008a00 82) (.M 0 0 3 254 (.LM 268 0x6e9c37289d37269d004e50004e4c006e9c00569c004e70006e4c2b289d2b1c9d2728711c565137284d2b2839006e500056503782512b82512b823900825000824c00823841345141344d37284d413439008268006e50416e69373451371c51416e39373439006e68373269008268006e64413269378265373865006e700082643736714156654138650082ac008270006e6c4136ad41367137826d00826c413e6d00827c41467d00828c41408d413e8d41008d41407d41406d0082800082004148812b36652b36512b325141440100829000828800566c0056640056501936ad1436ad41429141409141428d413e8d41428941428141427d2b5e6d41426d27284d273439008284005e6c004e500034384172dd2b529d414a91414a8d416885414a8523488541688124468141687d2b3a71373e6d213e6d2f3a6d2b326d41286d2b3a651d38651d36651c366541286527345127344d41284d1a284d2734391a2a391a283900569c0056640082ac005eac005e88005e74005e6c006abc002a380074d4006e6800386400345400345000344c00386b0082e80082e40082d0008294004074006e70004e70003e7000406c003e6c0082000044000087040072c80068c8005eb8005cb4005ab00056a40058a00052a000509800488c008288004a8400448400488000468000428000467c00427c00407c005674003a7000406c003e6c003a6c00386c003664008250004c50003650003250008238002a3800283800488f0010ca001076000c3a00890c0087040082e80072dc0074d40072c80068c8006abc005eb8005cb4005ab00082ac005eac0056a40058a00052a0006e9c00569c00529c005098008294008290004a9000828c004a8c00488c008288005e88006884004a84004884004684004484006880004880004680004280006e7c00687c00467c00427c00407c005674004074006e70005670004e70003e70003a7000826c00566c00406c003e6c003a6c00386c006e68004e68008264003a64003864003664003464003454008250004c5000365000345000325000824c006e4c00344c00284c008238002a3800283800100c008808000c04008200005e00004a00004600004400 39) (.LM 72 0x826c41746d413e6d00827c00746c41467d3a666d00828c00666c413e8d41407d336a6d008280006a6c41488135566d00829000566c4140914142812b5e6d008284005e6c416a85414a853a3e6d353e6d2f3c6d005e78006abc006aac0074d40074cc0082e80082d4003e6c0087040074cc006acc005eb8005cb4005ab00058a0005098004a8400488000428000467c00407c003e6c003664004c5000325000283800488f0012ce0012ae00127a000c3a00890c005eac008294004a90006a8400747c006a7c003c6c00120c008808000c04005e00004a00 27)))))))))))))
private lemma ok_G22_L2_R0 : ckA 11 1 2 6 10 124 Q_G22_L2_R0 T_G22_L2_R0 = true := by decide +kernel


def Q_G22_L2_R2 : ℕ := 0xc951a9518a517a517951a651965176514a6149614761c631a6319631763157314731a7218721c621b6219621862176215721472173211a61196117310a610731ca60ba60c960a9608a60a760ca50ba50c950a9508a5089507a507950a650965086504a904a6049604a504950c730a73097308730c630a630963076303a50395056304630c720a72097208720c6209620862076202a502950572056204720462073206320196017301630172016200a6009600a50095007300630072006200952095306220623
def T_G22_L2_R2 : Tr := (.M 0 0 0 254 (.LM 20 0xe04000c04000a04000804001e1f001c1b001a1700181300243c002238002434002230002848002644002c53002a4f003258003254003867003800 1) (.M 0 0 2 254 (.LM 20 0x160c00140c00120c00100c00602f005e2b005c27005a230068c00066bc0068b80066b4006cd0006acc0070db006ed70072e00072dc0074e7007408 3) (.M 0 0 3 247 (.LM 17 0x840800800800780800830a007f020076f20082fc007ef8007cf40076e40072e00070d8007ad0006cd00068c00016c200160c 2) (.M 0 0 1 253 (.M 0 0 3 254 (.M 0 0 2 253 (.L 91 0x335a55006654005a54337a552d5e55007a54005e542f46553d3255007a640046543d3a65234c55007a74004c543d32753d3465262e55004c5c005e98005e8c0066bc0066b4007acc007a683d6acd3d3c69007ad4007a783d7cd53e6ed53d34793d3669007cdc007a6c3e7edd3d5e6d3d3e6d3332552f3255263255003254003e6c003c68003a6400407f00407b004077004000008600008b0f009114007abc00a520007cf400500000a74b004aa200a94c007ef8007edc006ed4006acc0066b4005eb4004a88004484003668003464003254002a4c00424400264400223800af530080ff0010b600108e00105e000c3a004c8c007a7c005e6c006664005e64004c64002e5400100c00800800ae04000c04 21 51) (.M 0 0 2 251 (.L 107 0x395c8d0072b800728c3946b9395a8d392e8d394e5d0072b400729c3962b539349d0062b40072683146b539706900628c007068004e68004e5c31568d386a69383c69272e6927465d00568c004e8c007078006a6827608d305a8d2b2e8d383679386c6d356c693636690060b4006c6c00565c3968b53068b5315c8d365e6d363e6d2b485d2b3e5d1f365d003e6c003c6800407f00407b00609c005c8c00485c004000005c930068c00068b80068b4008600008b0f0091140070d4006cd0006cbc0070db00a5200072e000500000a74b004aa200a94c0076e4006acc0066b4005eb4005a8c004a8800448400366800346400465c003254002a4c00424400264400223800af530078ef00105e000c3a0070d8006cd40072d00072c40062b80062ac005690006c7c00567c005e6c003c6c00365c00345c00100c00780800ae04000c04 35 57) (.LM 133 0x7ab83d22b92e4245004244214845004844247a45007a443d2845007a503d645100645032265100644c3d2651327a4d322c4d006458007a4c322a593d2c4d007a90007a580064543d2a913d2a59327a55007a543d3255007a643d3a65007a742e44853d32753d3465005c88005c84004884007a682144b92e60892e26852426853d3c692e484d006088007a7800485400484c132a91112a91302a893d34793d3669304e55244e55007a6c004e543d66c93046893d5e6d3d3e6d323255273255272e55242c4d002c4c002844002c53004e5c00325800325400609c00608c003e6c003c68003a6400407f00407b0040770068c0004000007ad0007acc007abc008600008b0f009114007cf400a520007ef800500000a74b004aa200a94c0082fc0066b4005eb4004a88004484003668003464003254002c54002a4c00424400264400223800af530085070010b600108e00105e000c3a0066c80060b8005c90004e90004688007a7c005e6c006464004e64004858004454002e5400424c00284c002a4400100c00840800ae04000c04 46))) (.M 0 0 2 251 (.L 98 0x3960990072c0007298394cc1395e99393699394e6d0072bc00729c3962bd39349d0062bc007268314cbd397069006298007068315699386a69383c69005698007078006a682b3699383679386c6d356c69363669006c6c00566c3968bd31609936666d2b4e6d363e6d2b3e6d2736690070d4006ccc006acc0068bc0066bc006098004e6c004c6c003e6c003c6800364000407f00407b0014be00144200609c00140c00120c004000005c270068c00068b8008600008b0f009114006cd00070db00a5200072e000500000a74b004aa200a94c0076e4004a88004484003668003464003254002a4c00424400264400223800af530078ef000c3a0070d8006cd40072d00072c40062c00062ac00569c005e98006c7c00567c00666c003c6c00780800ae04000c04 38 57) (.M 0 0 3 253 (.M 0 0 2 253 (.L 17 0x3e7ad53e6ed5007cdc007ad43e7edd3d66d5007acc007cf4007ef8007edc006ed4006acc0066bc0080ff0014be00140c008008 53 62) (.LM 409 0x7298396e99396099394e99393699394e6d0072c000729c006e98395ec1394cc1395e9d39369d39349d377299397099377099395e9939346d395e690072bc00709800726c0072683962bd386a99384e99383699396e6d384e6d398269397069396e69416c69396c69373669412a690072e00072bc0082e40082d80062bc00709c006a98006e6c008268007068006e68006c68005e68008254416ee54166d9394cc1314cbd39369d38369d396c99386c99376c99356c9939706d37706d37346d417c69377c69417a69377069396c69386c69376c692f6c69364e69393c69383c69363c69383669417c553e34550082dc0072dc0082cc006c9c006c98006298007278007078006c7800706c007c68007a68336b05417cf5417cdd397cdd417cd9417cd53e6ed539369d38369d36369d395699385699375699365699355699315699393679383679363679383479363479396c6d386c6d386a6d417c693e7a693e6a69386a69376a693d4e693e3c693d3c693636693536690082f8007cdc007cd40070d4006cbc007a9c005698007c78007a78006c6c006a6c006a683e6add1b6add3e7ad5387ad53666bd3d369d3666992b36993e36793d36793d34793634793e7a6d377a6d357a6d36666d357a693666693664693d3669007adc007ad4006ccc006cc8007a6c00566c3e7ee53d7ce13d66dd3e7ad94170d9376ad9386ed53d66d5367acd367ac93d66c93968c13968bd314cbd304cbd396cad386cad376cad356cad3754ad376aa92f609d39369d38369d2f369d3766993566993160993e6a793d3e79363e793d34793e7a6d396c6d386c6d376c6d356c6d3d666d37666d35666d2b4e6d3e3e6d3d3e6d393e6d383e6d363e6d2b3e6d3d6669373c69353c691e3a693336692f3669273669412255004e6c00345400609c006098003e78003e6c003c68003a6800407f00407b0040770068c0006cbc0068bc006cac006c9c006c7c004000007ad8007ad0007acc007a9c007a7c008600008b0f009114007cf4007cd400400000a520007ef8006098005698004e9800860000500000a74b004aa2004a9e004a9a00a94c0082fc0082f80082e40082e00072dc0070dc006ed4006ecc006acc0068bc0066bc006698006098005e98004a8800448400666c005e6c004e6c004c6c003e6c003c68003668003464008254003454003254002a4c008244004244002a4400264400364000223800af530085070014be001442000c3a00a94c00a5200091140082fc0082f8007ef8007cf4007ee4007ce4007ce0007ae00072e0007cdc007adc0072dc0070dc007cd8007ad80072d80070d8006ed8007ad40070d4006ed4006cd4007ad00072d0006ecc006ccc006acc006cc80066c80072c40072c00068c00062c00068bc0066bc0062bc0060bc0072ac0070ac006eac006cac006aac0062ac006ea8006aa80056a8007a9c00729c00709c006c9c00609c005e9c00569c006e98006a98006698006098005e98005698004e98004a88004484007c7c007a7c00727c00707c006c7c00567c007a78006e78006c78006a78003e78003c74006e6c006a6c00666c005e6c004e6c004c6c003e6c003c6c006668006468005e68004e68003c68003a68003668003464008254007c54003454003254002a4c008244004244002a4400264400364000223800140c00840800ae04000c04008600005000004000 38)) (.M 0 0 2 253 (.LM 82 0x7a543d68553d3255007a640068543d3a65345c55007a74005c543d32753d34652e6055007a680060543d3c69304855007a780048543d34793d3669244e55007a6c004e543d606d3d3e6d343255303255273255273055003254003e6c003c68003a64004e6000407f00407b00407700609c0060900040000068c00068b8008600008b0f009114007ad0007ac000a520007cf400500000a74b004aa200a94c007ef80068b80060b8004a88004484003668003464003254002a4c00424400264400223800af530080ff0012ba001292001262000c3a004e90007a7c00606c006864006064004e6400305400120c00800800ae04000c04 21) (.LM 83 0x7a543d68553d3255007a640068543d3a65345c55007a74005c543d32753d34652e6055007a680060543d3c69304855007a780048543d34793d3669244e55007a6c004e543d606d3d3e6d343255303255273255273055004e6000325400609c006090003e6c003c68003a6400407f00407b0040770068c00068b8004000007ad0007ac0008600008b0f009114007cf400a520007ef800500000a74b004aa200a94c0082fc0068b80060b8004a88004484003668003464003254002a4c00424400264400223800af530085070012ba001292001262000c3a004e90007a7c00606c006864006064004e6400305400120c00840800ae04000c04 21))))) (.M 0 0 0 251 (.M 0 0 3 254 (.M 0 0 2 253 (.L 87 0x335a55006654005a54337a552d5e55007a54005e542f46553d3255007a640046543d3a65234c55007a74004c543d32753d3465262e55004c5c005e98005e8c0066bc0066b4007acc007a683d6acd3d3c69007ad4007a783d7cd53e6ed53d34793d3669007cdc007a6c3e7edd3d5e6d3d3e6d3332552f3255263255003e6c003c68003668003a64003464003254002a4c002644002230000832000804000e04000a04001e1f001a1700243c002434007abc002848002c53007cf4003258007ef8007edc006ed4006acc0066b4005eb4003a640080ff00407f00407b0040770010b600108e00105e004c8c007a7c005e6c006664005e64004c64002e5400100c008008004000 21 51) (.M 0 0 2 251 (.L 105 0x395c8d0072b800728c3946b9395a8d392e8d394e5d0072b400729c3962b539349d0062b40072683146b539706900628c007068004e68004e5c31568d386a69383c69272e6927465d00568c004e8c007078006a6827608d305a8d2b2e8d383679386c6d356c693636690060b4006c6c00565c3968b53068b5315c8d365e6d363e6d2b485d2b3e5d1f365d003e6c003c68003668003464003254002a4c00264400223000083200080400609c005c8c00485c000e04000a04005c93001e1f001a170068c00068b80068b400243c0024340070d4006cd0006cbc0028480070db002c530072e00032580076e4006acc0066b4005eb4005a8c003a6400465c0078ef00407f00407b00407700105e0070d8006cd40072d00072c40062b80062ac005690006c7c00567c005e6c003c6c00365c00345c00100c007808004000 35 57) (.LM 151 0x7ab83d22b92e42452e1c452e4439005c88004484004244004438214845224e39004844004e38247a45277a39007a44007a383d28453d2839007a503d645100645032265100644c3d2651327a4d322c4d006458007a4c322a593d2c4d007a9c007a90007a580064543d2a9d3d2a913d2a59327a55007a543d3255007a643d3a65007a743d32753d3465005c84004884007a682144b92e60892e26852426853d3c692e484d006088004e88007a7800485400484c132a91112a91302a89272a893d34793d3669304e55244e55272439007a6c004e540024383d66c9122c9d3046893d5e6d3d3e6d272e59323255273255272e55242c4d121839003e6c003c68003668003a64003464004e5c003254002c54002c4c002a4c002844002644002838002430002230001c3000083200609c00608c0008040068c0000e04000a04001e1f001a17007ad0007acc007abc00243c002434007cf4002848002c53007ef80032580082fc0066b4005eb4003a6400850700407f00407b0040770010b600108e00105e0066c80060b8005c90004e90004688004484007a7c005e6c006464004e64004858002e58004454002e5400424c00284c002c48002a4400223800100c008408004000 46))) (.M 0 0 2 251 (.L 96 0x3960990072c0007298394cc1395e99393699394e6d0072bc00729c3962bd39349d0062bc007268314cbd397069006298007068315699386a69383c69005698007078006a682b3699383679386c6d356c69363669006c6c00566c3968bd31609936666d2b4e6d363e6d2b3e6d273669003e6c003c68003668003464003254002a4c0026440022300008320070d4006ccc006acc0068bc0066bc006098004e6c004c6c0036400008040014be00144200609c00140c00120c000e04000a04005c27001e1f001a170068c00068b800243c002434006cd00028480070db002c530072e00032580076e4003a640078ef00407f00407b0040770070d8006cd40072d00072c40062c00062ac00569c005e98006c7c00567c00666c003c6c007808004000 38 57) (.M 0 0 3 253 (.M 0 0 2 253 (.L 17 0x3e7ad53e6ed5007cdc007ad43e7edd3d66d5007acc007cf4007ef8007edc006ed4006acc0066bc0080ff0014be00140c008008 53 62) (.LM 403 0x7298396e99396099394e99393699394e6d0072c0006ec000729c006e98395ec1375ec1394cc1374cc13772bd395e9d39369d39349d377299397099377099395e9939346d395e690072bc00709800726c0072683962bd386a99384e99383699396e6d384e6d398269397069396e69416c69396c69373669412a690072e00072bc0082e40082d80062bc00709c006a98006e6c008268007068006e68006c68005e68008254416ee54166d9394cc1374cc1314cbd39369d38369d396c99386c99376c99356c9939706d37706d37346d417c69377c69417a69377069396c69386c69376c692f6c69364e69393c69383c69363c69383669417c553e34550082dc0072dc0082cc006c9c006c98006298007278007078006c7800706c007c68007a68336b05417cf5417cdd397cdd417cd9417cd53e6ed539369d38369d36369d395699385699375699365699355699315699393679383679363679383479363479396c6d386c6d386a6d417c693e7a693e6a69386a69376a693d4e693e3c693d3c693636693536690082f8007cdc007cd40070d4006cbc007a9c005698007c78007a78006c6c006a6c006a683e6add1b6add3e7ad5387ad53666bd3d369d3666992b36993e36793d36793d34793634793e7a6d377a6d357a6d36666d357a693666693664693d3669007adc007ad4006ccc006cc8007a6c00566c3e7ee53d7ce13d66dd3e7ad94170d9376ad9386ed53d66d5367acd367ac93d66c93968c13768c1374cc13968bd3766bd396cad386cad376cad356cad3754ad376aa92f609d39369d38369d2f369d3766993566993160992b36992736993e6a793d3e79363e793d34793e7a6d396c6d386c6d376c6d356c6d3d666d37666d35666d2b4e6d3e3e6d3d3e6d393e6d383e6d363e6d2b3e6d3d6669373c69353c691e3a693336692f3669273669004e6c003e6c003c68003668003464003454003254002a4c00264400223000083200609c0060980008040068c0006cbc0068bc006cac006c9c006c7c000e04000a04001e1f001a17007ad8007ad0007acc007a9c007a7c00243c002434007cf4007cd4002848002c53007ef80032580034540032540082fc0082f80082e40082e00072dc0070dc006ed4006ecc006acc0068bc0066bc006698006098005e98003e7800666c005e6c004e6c004c6c003a68003a6400825400364000850700407f00407b0040770014be0014420082fc0082f8007ef8007cf4007ee4007ce4007ce0007ae00072e0007cdc007adc0072dc0070dc007cd8007ad80072d80070d8006ed8007ad40070d4006ed4006cd4007ad00072d0006ed0006ecc006ccc006acc006cc80066c80072c40072c0006ec00068c00062c0006ebc0068bc0066bc0062bc0060bc0072ac0070ac006eac006cac006aac0062ac006ea8006aa80056a8007a9c00729c00709c006c9c00609c005e9c00569c006e98006a98006698006098005e98005698004e98007c7c007a7c00727c00707c006c7c00567c007a78006e78006c78006a78003e78003c74006e6c006a6c00666c005e6c004e6c004c6c003e6c003c6c006668006468005e68004e68003c68003a68003668003a64003464003258008254007c54003454003254002a4c00284800264400364000243c00243400223000140c008408000e04000a04000804004000 38)) (.M 0 0 2 253 (.LM 78 0x7a543d68553d3255007a640068543d3a65345c55007a74005c543d32753d34652e6055007a680060543d3c69304855007a780048543d34793d3669244e55007a6c004e543d606d3d3e6d343255303255273255273055003e6c003c68003668003a64003464003254002a4c002644002230000832004e6000080400609c006090000e04000a04001e1f001a170068c00068b800243c002434007ad0007ac0002848002c53007cf4003258007ef80068b80060b8003a640080ff00407f00407b0040770012ba001292001262004e90007a7c00606c006864006064004e6400305400120c008008004000 21) (.LM 79 0x7a543d68553d3255007a640068543d3a65345c55007a74005c543d32753d34652e6055007a680060543d3c69304855007a780048543d34793d3669244e55007a6c004e543d606d3d3e6d343255303255273255273055003e6c003c68003668003a64003464004e60003254002a4c00264400223000083200609c0060900008040068c00068b8000e04000a04001e1f001a17007ad0007ac000243c002434007cf4002848002c53007ef80032580082fc0068b80060b8003a6400850700407f00407b0040770012ba001292001262004e90007a7c00606c006864006064004e6400305400120c008408004000 21))))) (.M 0 0 0 253 (.M 0 0 3 254 (.M 0 0 2 251 (.LM 40 0xe04000a04000804001e1f001a1700181300243c002434002230002848002644002c53002a4f003258003254003667004e6c272e6d27465d004e8c27608d305a8d0060b43068b500609c0068c00068b4006cd00070db0072e00076e4005a8c00465c0078ef00509f00105e00365c00100c007808005000 1) (.M 0 0 2 253 (.M 0 0 1 247 (.LM 103 0x7c543e6a553e3a55352c551d2c55006a58003a58357a591d7a59007a583d6659006658335a59007c74007a74005a583e34753d34753e7a692d5e590066b4007a68005e583360b53d54692f4659007ad40060b4007aa8005e8c0046583d7cd53e6ed53046b53d7ca93e6ea9304e8d2f4e8d234e59007cdc004e8c004e583e7edd3368c1376aa92f609d272e8d3e6a753d5e692a4c6927365d334a592f4a59274a59272e59004e6c004e5c00609c0068c0007ad0007acc007abc007cf4007cd4007ef8007edc006ed4006acc0066b4005eb4005a8c004c6800366800346400465c004a58003258002c5000284800243c0080ff00509f00509b00509700105e000e3e0068cc0060bc006aa8005498006694005e94004e94006a74005e68003a6800365c002e58002c5400100c008008000e04005000 21) (.M 0 0 1 254 (.LM 104 0x7c543e6a553e3a55006a54003a54357a551d7a55007a543d6655006654335a55007c74007a74005a543e34753d34753e7a692d26552d604d0066b4007a6800604c3360b53d546930464d30444d007ad40060b4007aa800608800464c3d7cd53e6ed53046b53d7ca93e6ea9304e8d132a8d302a89304e55234e55007cdc004e8c004e543e7edd3368c1376aa9272e8d3e6a753d5e692a4c6927365d334a55274a55272e55004e6c004e5c00609c00608c0068c0007ad0007acc007abc007cf4007cd400444c007ef8007edc006ed4006acc0066b4005eb4005a8c004a88004c6800366800346400465c004a54003254002a4c0026440022300080ff00509f00509b00509700105e0008320068cc006aa8005498006694004e94006a74005e68003a6800365c004454002e5400100c008008000804005000 21) (.LM 103 0x7c543e6a553e3a55352c551d2c55006a58003a58357a591d7a59007a583d6659006658335a59007c74007a74005a583e34753d34753e7a692d5e590066b4007a68005e583360b53d54692f4659007ad40060b4007aa8005e8c0046583d7cd53e6ed53046b53d7ca93e6ea9304e8d2f4e8d234e59007cdc004e8c004e583e7edd3368c1376aa92f609d272e8d3e6a753d5e692a4c6927365d334a592f4a59274a59272e59004e6c004e5c00609c0068c0007ad0007acc007abc007cf4007cd4007ef8007edc006ed4006acc0066b4005eb4005a8c004c6800366800346400465c004a58003258002c500028480024340080ff00509f00509b00509700105e000a360068cc0060bc006aa8005498006694005e94004e94006a74005e68003a6800365c002e58002c5400100c008008000a04005000 21))) (.M 0 0 1 247 (.LM 104 0x7c543e6a553e3a55352c551d2c55006a58003a58357a591d7a59007a583d6659007ad4007c74007a740066583d66d53e34753d34753e7a69335a59007acc007a68005a583d5acd3d2e692d5e59007ab40066b4007a5c005e583d60b53360b53d605d305a5d2f46590060b4005e8c0046583046b5304e8d2f4e8d1a4c5d234e59004e8c004c5c004e583368c12f609d272e8d3e6a753d5e69264e5d27365d334a592f4a59274a59272e59004e6c004e5c00609c0068c0007ad0007ac0007abc007cf4007cd4007ef80082fc006acc0066b4005eb4005a8c004c6800366800346400465c004a58003258002c5000284800243c00850700509f00509b00509700105e000e3e0068cc0060bc004e98006694005e94004e94006a74005e68003a68005a5c00365c002e58002c5400100c008408000e04005000 21) (.M 0 0 1 254 (.LM 105 0x7c543e6a553e3a55006a54003a54357a551d7a55007a543d6655007ad4007c74007a740066543d66d53e34753d34753e7a69335a55007acc007a68005a543d5acd3d2e692d26552d604d007ab40066b4007a5c00604c3d60b53360b53d605d305a5d30464d30444d0060b400608800464c3046b5304e8d132a8d302a891a4c5d304e55234e55004e8c004c5c004e543368c1272e8d3e6a753d5e69264e5d27365d334a55274a55272e55004e6c004e5c00609c00608c0068c0007ad0007ac0007abc007cf4007cd4007ef800444c0082fc006acc0066b4005eb4005a8c004a88004c6800366800346400465c004a54003254002a4c00264400223000850700509f00509b00509700105e0008320068cc004e98006694004e94006a74005e68003a68005a5c00365c004454002e5400100c008408000804005000 21) (.LM 104 0x7c543e6a553e3a55352c551d2c55006a58003a58357a591d7a59007a583d6659007ad4007c74007a740066583d66d53e34753d34753e7a69335a59007acc007a68005a583d5acd3d2e692d5e59007ab40066b4007a5c005e583d60b53360b53d605d305a5d2f46590060b4005e8c0046583046b5304e8d2f4e8d1a4c5d234e59004e8c004c5c004e583368c12f609d272e8d3e6a753d5e69264e5d27365d334a592f4a59274a59272e59004e6c004e5c00609c0068c0007ad0007ac0007abc007cf4007cd4007ef80082fc006acc0066b4005eb4005a8c004c6800366800346400465c004a58003258002c5000284800243400850700509f00509b00509700105e000a360068cc0060bc004e98006694005e94004e94006a74005e68003a68005a5c00365c002e58002c5400100c008408000a04005000 21))))) (.M 0 0 2 251 (.LM 33 0xe04000a04000804001e1f001a1700181300243c002434002230002848002644002c53002a4f003258003254003667004e6c00364000144200609c00140c00120c005c270068c00068b8006cd00070db0072e00076e40078ef00509f007808005000 1) (.M 0 0 3 253 (.M 0 0 2 253 (.LM 29 0xe04000a04000804001e1f001a1700181300243c002434002230002848002644002c53002a4f003258003254003667004e6c00609c0068c0007ad0007cf4007ef80036400080ff00509f00144200140c008008005000 1) (.LM 30 0xe04000a04000804001e1f001a1700181300243c002434002230002848002644002c53002a4f003258003254003667004e6c00609c0068c0007ad0007cf4007ef80082fc00364000850700509f00144200140c008408005000 1)) (.M 0 0 2 253 (.M 0 0 1 247 (.LM 404 0x7a683d7c693d3c693e3a69007c74003c681d7ef91e7c69007e74007c683f3c753e7069384c69007098007e783836993f2a7900706c007e54387e6d3f346d3f7055007e680070541a7cfd267ce1384a55007c98007098007094007c680070543e2a99382a99382899382c953e2a69387c59387c55387c51007094007c58007058007c54007c50007050004c50142cf9382c953e7a59387a593e6c593e56593e3c593d32593e6c553e56553e3c55362c552b2c551e2c553e7a51387a512636513d3251007a64006c58005658003c58006c540036503d2c65367a592b7a591e7a59367a552b7a551b6851343251006864007a58007a54007a50006850142cf53d2c65342c653d68593d6855342c51006c58006858006854142cd1365c59345c59345c55263455263251004c64005c58005c540034543d2c65342c65262c653d60593460592e60593d60553460552e60551a4c55262c51006058004c58006054004c54142c992b4e593048593d36593436593036592e3659273259262e593048553d36553436553036552e3655262e55004e64004c5c0048580036580048540036543f7c793f7a793e7a793e3c75142c6d3d2c65342c65272c65264e5d3d4e59344e59304e592e4e59244e591b4e593d4e55344e55304e552e4e55244e551b4e55007c78007a78004e5c004e58004e54004a543d7ce13e6cad3d609d2e489d3e6c793e36793d36793e6c753e7a6d38686d3e606d3d606d38606d3d4e6d384e6d344e6d304e6d264e6d15326d3e306d3d306d2e306d3d6069304e692736691532693d6065344e65304e652736652634653d2c65342c65302c651b4e61264e5d27365d27305d3d6059344e59304e592e4e592b4e59244e59344a59304a59274a59264a591e32591b32592e3059273059243059344e55304e552e4e55244e55344a55304a55274a55264a552e3055273055243055252c553e22553d22551b32513e7e453d7e45004e6c004e600060ac00609c0060900068c0006cb80068b8006cac00689c007ad8007ad0007ac0007aac007a9c007a64007cf4007cd8003254007ef8007ef4007ee0007cd80070d8007ad00070d0006cd0007cc0007ac00070c0006cb80068b80060b8004e98004e94004c94005c90007e78003c74004e6c004e68004c68003c68003668004e64004c64003c64003a64003664003464005c60004860004a58003258007e54002c50002848007e4400243c0080ff00509f00509b0050970012ba001292001262000e3e007ef8007ef4007cf4007ee0007ce0007ae0007cd8007ad80070d8007ad00070d0006cd0007cc0007ac00070c00068c0006cb80068b80060b8007aac006cac0060ac007a9c00709c00689c00609c005c9c00569c004e98006894006094004e94004c94006090005c90004e90007a78006c78006c74003c7400686c00606c005c6c004e6c004c6c003c6c006068004e68004c68003c68003a68003668006864006064004e64004c64003c64003a64003664003464007c60007a60005c60004e60004860003660004c5c00365c00305c005c58004a58004858003c58003658003258003058002e58007e54007c54007a54005c54004854003654003454003254003054002e54002c54003650003250002c50002848007e44007c44007a44002a4400243c00120c008008000e04005000 26) (.M 0 0 1 254 (.LM 521 0x6e94372a95377e55006e94006e54007edc006ed4006e94006e7c006a6c006e543f3cdd372a95377e7d35346d357c69373c55007e7c006e78007c683f3c7d373c7d377e793e7069384c69007098007e783836993f2a7900706c007e54387e6d3f346d3f7055007e680070541a7cfd267ce1384a55007c98007098007094007c68007054382c993e2299382299382a953e2269387c59387c551e7c55387c45007094007c58007058007c54007c44112af9382c953e7a59387a593e56592b4a593e6c553e56553e3c55263445005694007a58006c54005654003c540034442b2a953d68593d2a59367a552b7a551e7a551a4c45006858007a54004c44345a593d68551a4c452636452626450068b4005a58006854004c4c0036443460b53d60593460592d60592d3459263459345c553d2655342655347a4d26444d26364d1b7a451b60450060b4004c88006058003458005c54007a4c00684c00364c007a440060441126f53046b5262a8926268911266d112a691a4c593046593d36593436593036592e60551a4c553d26553426552e26553d604d34604d2e604d3d4e4d344e4d1b4e4d262a4d262a4530264500608c004c58004658003658006054004c5400604c004e4c1126c1132a99112a99304e8d262a893d4e59344e59304e592d4e59234e591b4e59262e593048553d36553436553036552e3655262e55344e4d304e4d30484d2e484d34444d30444d27444d242a4d005a9c004e8c006888006088004e88004c5c004e5800485400365400484c2d2e9d2b2c95132a91272e8d342a89302a89272a892726893f7c793f7a793e7a79132a6d112a6d264e5d3d4a59344a59304a592d4a59274a59264a59234a593d4e55344e55304e552e4e55244e551b4e55272a4d007edc006088007e78007c78007a78004e5c004a58004e543d7ce13f70dd3e6cd5345cb53e7aad3e6cad162ead3d609d224a9d2e489d132a9d224a993d6095344e95304e952d4695254c8d30488d304889272a893f7c7d3f7a7d3e7a7d3f6c7d3e6c7d376c7d3e6c793f36793e36793d36793f7a6d3e7a6d38686d35686d3f606d3e606d3d606d38606d35606d3d4e6d384e6d344e6d304e6d264e6d3e306d3d306d2e306d354c692d4c691b4e612b4e5d264e5d27365d27305d273059252a59344e55304e552e4e55244e55344a55304a55274a55264a552e30552730552430553e18553d18552e444d24444d22424d1b2a4d3d184d1b2a451a2a453e18453d18453e7e313d7e31152231004e6c004e600060ac00609c0060900068c00068b8006cac00689c006c7c007ad8007ad0007ac0007aac007a9c007a7c002630002230007cf4007cd800444c00424c004244004487007ef8007ef4007ee0007ed8007cd80070d8006ed8007ad00070d0006cd0006ad0007ec0007cc0007ac00070c0006ac00068b80060b8004e98005694004e94004c94005c90004a88007e6c004e6c004c68003668003464005c60004860003658003458003058002e58007e54004a54003654003454003254003054002e54002c5400444c002a4c004244002a44002644007e300026300022300080ff00509f00509b0050970012ba001292001262000832007ef8007ef4007cf4007ee0007ce0007ae00070dc007ed8007cd8007ad80070d8006ed8006ed4006cd4007ad00070d0006cd0006ad0007ec0007cc0007ac00070c0006ac00068c00068b80060b80060b4005cb4007cac007aac006cac0060ac007a9c00709c00689c00609c005c9c005a9c00569c006a98005a98004e98006894006094005a94005694004e94004c94006090005c90004e90005a8c004e8c004c8c004a8c00488c005c88004e88004c88004a88004888004484007e7c007c7c007a7c006e7c006c7c007a78006e78006c78003e78006a6c00686c00606c005c6c004e6c004c6c003c6c005a68004c68003668003464007c60007a60005c60004e60004860003660005a5c004c5c00465c00365c00305c005a58004a58004658003658003458003058002e58007e54007c54007a54005c54004854004454003c54003654003454003254003054002e54002c54007a4c00444c00424c00364c002a4c007c44007a44004244003644003444002a44002644007e30007c30007a3000263000223000120c008008000804005000 37) (.LM 404 0x7a683d7c693d3c693e3a69007c74003c681d7ef91e7c69007e74007c683f3c753e7069384c69007098007e783836993f2a7900706c007e54387e6d3f346d3f7055007e680070541a7cfd267ce1384a55007c98007098007094007c680070543e2a99382a99382899382c953e2a69387c59387c55387c51007094007c58007058007c54007c50007050004c50142cf9382c953e7a59387a593e6c593e56593e3c593d32593e6c553e56553e3c55362c552b2c551e2c553e7a51387a512636513d3251007a64006c58005658003c58006c540036503d2c65367a592b7a591e7a59367a552b7a551b6851343251006864007a58007a54007a50006850142cf53d2c65342c653d68593d6855342c51006c58006858006854142cd1365c59345c59345c55263455263251004c64005c58005c540034543d2c65342c65262c653d60593460592e60593d60553460552e60551a4c55262c51006058004c58006054004c54142c992b4e593048593d36593436593036592e3659273259262e593048553d36553436553036552e3655262e55004e64004c5c0048580036580048540036543f7c793f7a793e7a793e3c75142c6d3d2c65342c65272c65264e5d3d4e59344e59304e592e4e59244e591b4e593d4e55344e55304e552e4e55244e551b4e55007c78007a78004e5c004e58004e54004a543d7ce13e6cad3d609d2e489d3e6c793e36793d36793e6c753e7a6d38686d3e606d3d606d38606d3d4e6d384e6d344e6d304e6d264e6d15326d3e306d3d306d2e306d3d6069304e692736691532693d6065344e65304e652736652634653d2c65342c65302c651b4e61264e5d27365d27305d3d6059344e59304e592e4e592b4e59244e59344a59304a59274a59264a591e32591b32592e3059273059243059344e55304e552e4e55244e55344a55304a55274a55264a552e3055273055243055252c553e22553d22551b32513e7e453d7e45004e6c004e600060ac00609c0060900068c0006cb80068b8006cac00689c007ad8007ad0007ac0007aac007a9c007a64007cf4007cd8003254007ef8007ef4007ee0007cd80070d8007ad00070d0006cd0007cc0007ac00070c0006cb80068b80060b8004e98004e94004c94005c90007e78003c74004e6c004e68004c68003c68003668004e64004c64003c64003a64003664003464005c60004860004a58003258007e54002c50002848007e440024340080ff00509f00509b0050970012ba001292001262000a36007ef8007ef4007cf4007ee0007ce0007ae0007cd8007ad80070d8007ad00070d0006cd0007cc0007ac00070c00068c0006cb80068b80060b8007aac006cac0060ac007a9c00709c00689c00609c005c9c00569c004e98006894006094004e94004c94006090005c90004e90007a78006c78006c74003c7400686c00606c005c6c004e6c004c6c003c6c006068004e68004c68003c68003a68003668006864006064004e64004c64003c64003a64003664003464007c60007a60005c60004e60004860003660004c5c00365c00305c005c58004a58004858003c58003658003258003058002e58007e54007c54007a54005c54004854003654003454003254003054002e54002c54003650003250002c50002848007e44007c44007a44002a4400243400120c008008000a04005000 26))) (.M 0 0 1 247 (.L 91 0x417255008254007254416255394a55314a55007294006294392c95312c95397e59317e59397e55007e58007e543f70593f7055007058007054384a59384a55007094382c95387c59387c55007c58007c543e6c593e6c55362c55006c58367a59007a583d6859006858345c59005c582e6059006058304859004858244e59004e584172c5344a59304a59274a59273059252c55004e6000609c0060900068c00068b8007ad8007ad0007cf4007cd8007ef8007ee00082fc0082e40072e00070d8006cd00068b8004a58002c5000284800243c0085070050970012ba001292001262000e3e007ee4007ce0007ec40072c40060b8006894006094004e94004e90003058002c5400120c008408000e04005000 21 65) (.M 0 0 1 254 (.L 361 0x417255416255008254007254006254317255416255394a55314a55007294006294007254392a95312a95397e55317e55007e543f7055007054384a55007094007054382a95387c55007094007c54382c95387a593e6c553e56553e3c55007a58006c54005654003c543d68593d2a59367a552b7a551e7a55006858007a54345a593d68550068b4005a580068543460b53d60593460592d60592d3459345c553d2655342655347a4d0060b4006058003458005c54007a4c00684c3046b51a4c593046593d36593436593036592e60553d26553426552e26553d604d34604d2e604d3d4e4d344e4d00608c004c5800465800365800605400604c004e4c304e8d3d4e59344e59304e592d4e59234e591b4e59262e593048553d36553436553036552e36553d4e4d344e4d304e4d30484d2e484d34444d30444d27444d242a4d005a9c004e8c006888006088004e88004c5c004e5800485400365400484c2d2e9d132a91272e8d342a89302a89272a892726893e7a79264e5d3d4a59344a59304a592d4a59274a59264a59234a593d4e55344e55304e552e4e55244e551b4e55272a4d006088007c78007a78004e5c004a58004e543d7ce14172c5345cb53e6cad3d609d224a9d2e489d132a9d3d6095344e95304e952d4695254c8d30488d304889272a893e6c793e36793d36793e7a6d3e606d3d606d3d4e6d344e6d304e6d3e306d3d306d2e306d2d4c691b4e61264e5d27365d27305d273059252a593d6055344e55304e552e4e55244e55344a55304a55274a552e30552730552430552e444d24444d22424d004e6c004e600060ac00609c0060900068c00068b8006cac00689c007ad8007ad0007ac0007aac007a9c007cf4007cd8007ef8007ee000444c00424c0044870082fc0082e4007ee00072e0007cd80070d8007ad0006cd0007cc0007ac00068b80060b8004e98004e94004c94005c90004a88004e6c004c68003668003464005c60004860003658003458003058002e58008254004a54003654003254003054002c5400444c002a4c00264400223000850700509f00509b0050970012ba0012920012620008320082fc007ef8007cf4007ee4007ee0007ce0007ae00072e0007cd8007ad80070d8007ad0006cd0007ec40072c4007cc0007ac00068c00068b80060b80060b4005cb4007aac006cac0060ac007a9c00689c00609c005c9c005a9c005a98004e98006894006094005a94004e94004c94006090005c90004e90005a8c004e8c004c8c004a8c00488c005c88004e88004a88004888004484007a78006c7800686c00606c005c6c004e6c003c6c005a68004c68003668003464007c60007a60005c60004e60004860003660005a5c004c5c00465c00365c00305c005a58004a58004658003658003458003058002e58008254007e54007c54007a54005c54004854004454003c54003654003254003054002c54007a4c00444c00424c002a4c00264400223000120c008408000804005000 21 65) (.L 91 0x417255008254007254416255394a55314a55007294006294392c95312c95397e59317e59397e55007e58007e543f70593f7055007058007054384a59384a55007094382c95387c59387c55007c58007c543e6c593e6c55362c55006c58367a59007a583d6859006858345c59005c582e6059006058304859004858244e59004e584172c5344a59304a59274a59273059252c55004e6000609c0060900068c00068b8007ad8007ad0007cf4007cd8007ef8007ee00082fc0082e40072e00070d8006cd00068b8004a58002c500028480024340085070050970012ba001292001262000a36007ee4007ce0007ec40072c40060b8006894006094004e94004e90003058002c5400120c008408000a04005000 21 65))))))) (.M 0 0 3 254 (.M 0 0 2 253 (.M 0 0 1 247 (.LM 74 0x5a582d66592d5e59006658005e58337a592f4659007a58004658234c593d3259007a64004c583d7c65262e59004c5c005e98005e8c0066bc0066b4007acc007c643d6acd3e3465007ad4007c683d7cd53e6ed53e6e693e5269007cdc0052683e7edd3e6aa5375469293269334a592f4a59264a59007cf4007cd4004a58007ef8007edc006ed4006acc0066b4005294005468005264003464003258002c5000284800243c0080ff0058ab0058a70010b600108e00105e000e3e005eb4006ea8006aa4006694005e94004c94004c8c002e5800100c008008000e04005800 22) (.M 0 0 1 254 (.LM 84 0x7c543e6a553e3a55006a54003a54357a551d7a55007a543d6655006654335a55005a542d5e55005e542f4655004654234c55007c74007a74004c543e34753d34753e7a69262e55004c5c005e98005e8c0066bc0066b4007acc007a683d6acd3d5469007ad4007aa83d7cd53e6ed53d7ca93e6ea9007cdc3e7edd376aa93e6a753d5e69334a552f4a55264a55007abc007cf4007cd4004a54007ef8007edc006ed4006acc0066b4005eb4005294005468003464003254002a4c0026440022300080ff0058ab0058a70010b600108e00105e000832006aa8006694005e94004c94004c8c006a74005e68003a68002e5400100c008008000804005800 21) (.LM 74 0x5a582d66592d5e59006658005e58337a592f4659007a58004658234c593d3259007a64004c583d7c65262e59004c5c005e98005e8c0066bc0066b4007acc007c643d6acd3e3465007ad4007c683d7cd53e6ed53e6e693e5269007cdc0052683e7edd3e6aa5375469293269334a592f4a59264a59007cf4007cd4004a58007ef8007edc006ed4006acc0066b4005294005468005264003464003258002c500028480024340080ff0058ab0058a70010b600108e00105e000a36005eb4006ea8006aa4006694005e94004c94004c8c002e5800100c008008000a04005800 22))) (.M 0 0 2 251 (.M 0 0 1 247 (.LM 45 0x4e6c27546d272e6d27465d004e8c00546c27608d305a8d2a346d2a52690060b40052683068b52a569d29326900609c0068c00068b4006cd00070db0072e00076e40056a80054a4005a8c00366800526400346400465c003258002c5000284800243c0078ef0058af0058ab0058a700105e000e3e00569c00365c00100c007808000e04005800 27) (.M 0 0 1 254 (.LM 91 0x728c395c8d392e8d394e5d0072b800729c3946b939369d395a8d0072b400726c3962b5396e6d0062b4006e6c3146b537706d00628c00706c004e6c004e5c31568d386a6d272e6d27465d00568c004e8c006a6c27608d305a8d2b2e8d356c6d0060b4006c6c00565c3968b53068b5315c8d365e6d39566d38566d36566d2b485d2b365d00609c005c8c00485c005c930068c00068b80068b40070d4006cd0006cbc0070db0072e00072dc0076e4006ed4006acc0066b4005eb4005a8c00566c00366800346400465c003254002a4c0026440022300078ef0058af00105e0008320070dc006cd40072d00072c40062b80072ac0070ac006cac0062ac005690005e6c00365c00100c007808000804005800 35) (.LM 45 0x4e6c27546d272e6d27465d004e8c00546c27608d305a8d2a346d2a52690060b40052683068b52a569d29326900609c0068c00068b4006cd00070db0072e00076e40056a80054a4005a8c00366800526400346400465c003258002c500028480024340078ef0058af0058ab0058a700105e000a3600569c00365c00100c007808000a04005800 27))) (.M 0 0 1 247 (.L 119 0x3e6a55352c55006a58007c54355a593e3455007c68005a583e2e692d5e59006ab4007c5c005e580034543560b53e605d305a5d2f46591a4c550060b4005e8c004658004c543046b5304e8d2f4e8d234e59353659262e55004e8c004c5c003658272e8d264e5d27365d1b4e59004e6c00345c27546d1a545d006a6c00546c004c6800545c35346d2a346d3e52693552692a52692652692a565d00526800565c004e583e7ac13568c1174ead3e6aa53554a52f609d2a569d2954992932692b365d2f4a59274a59272e59264a55252c55004e5c00609c0068c0007ad0007ac0007cf4007cd4007ef8004a580082fc006acc0066b40056a80054a4005294005a8c00566c00366800526400346400465c003258002c5000284800243c0085070058af0058ab0058a700105e000e3e006ad00060bc005eb4006aa800569c005498004e98005e94004e94004c94005a5c00365c002e58002e54002c5400100c008408000e04005800 21 62) (.M 0 0 1 254 (.L 88 0x61b15500b15400b76000b96f00c37000c36061b37161b36100c36461ab6561b55500c36861ab6900c354619b5561ad3500c35861995900c33061c13100c13060bd3160a33100bd3000a3305ebf315f9b31518d3100bf3400a3185fa335519b1900a33461bb655fb935518f35569b31519d1d519d194e8f1900c17800bf7000bd7000bb6400b96400b55400b35400ad3400ab34009b1c009918008f18009d1c00ad3800b55800bb6800bf7400a33800c17f00a95a00a95600a14600c38000a94c00a748009b3000a12c00992c00972800952400a52000932000911400c587009f3b00891e00871600bf7800c37400b36000c14400bf4400b934009b1800c40c008808009e04008600 85 97) (.L 119 0x3e6a55352c55006a58007c54355a593e3455007c68005a583e2e692d5e59006ab4007c5c005e580034543560b53e605d305a5d2f46591a4c550060b4005e8c004658004c543046b5304e8d2f4e8d234e59353659262e55004e8c004c5c003658272e8d264e5d27365d1b4e59004e6c00345c27546d1a545d006a6c00546c004c6800545c35346d2a346d3e52693552692a52692652692a565d00526800565c004e583e7ac13568c1174ead3e6aa53554a52f609d2a569d2954992932692b365d2f4a59274a59272e59264a55252c55004e5c00609c0068c0007ad0007ac0007cf4007cd4007ef8004a580082fc006acc0066b40056a80054a4005294005a8c00566c00366800526400346400465c003258002c500028480024340085070058af0058ab0058a700105e000a36006ad00060bc005eb4006aa800569c005498004e98005e94004e94004c94005a5c00365c002e58002e54002c5400100c008408000a04005800 21 62))))) (.M 0 0 2 251 (.M 0 0 1 247 (.L 38 0x2a52692a366900546c0052682a566d2b4e6d293269004e6c00364000144200609c00140c00120c005c270068c00068b8006cd00070db0072e00076e40056a80054a4003668005264003464003258002c5000284800243c0078ef0058af0058ab0058a7000e3e00569c007808000e04005800 26 42) (.M 0 0 1 254 (.LM 84 0x7298396099393699394e6d0072c000729c394cc139349d395e990072bc0072683962bd3970690062bc007068314cbd386a693854690070a8006298006a683836a9315699386c6d356c69363669005698006c6c00546c3968bd3160992b369936666d36566d2a566d2b4e6d2736690070d4006ccc006acc0068bc0066bc006098004e6c004c6c0036400014be00144200609c00140c00120c005c270068c00068b8006cd00070db0072e00076e40056a800566c005468003668003464003254002a4c0026440022300078ef0058af0058ab0008320070d8006cd40072d00072c40062c0006cac0062ac00569c005e9800666c007808000804005800 38) (.L 38 0x2a52692a366900546c0052682a566d2b4e6d293269004e6c00364000144200609c00140c00120c005c270068c00068b8006cd00070db0072e00076e40056a80054a4003668005264003464003258002c500028480024340078ef0058af0058ab0058a7000a3600569c007808000a04005800 26 42))) (.M 0 0 3 253 (.M 0 0 2 253 (.L 17 0x3e7ad53e6ed5007cdc007ad43e7edd3d66d5007acc007cf4007ef8007edc006ed4006acc0066bc0080ff0014be00140c008008 53 62) (.M 0 0 1 247 (.L 35 0x2a52692a366900546c0052682a566d2b4e6d293269004e6c00609c0068c0007ad0007cf4007ef80082fc0056a80054a4003668005264003464003258002c5000284800364000243c0085070058af0058ab0058a7001442000e3e00569c00140c008408000e04005800 26 42) (.M 0 0 1 254 (.LM 84 0x7298396e993960990072c0006e98394cc1377099395e990072bc0070983962bd386a990072dc0062bc006a98397cdd314cbd356c99007cdc0070d4006c980062983e6add3e7ad5387ad5366699385699365699315699007ad4006ccc0056983e7ee53d7ce13d66d5367acd3968bd3160992b36992b4e6d004e6c00609c0060980068c00068bc007ad0007acc007cf4007ef80082fc006ed4006acc0066bc004c6c003668003464003254002a4c0026440036400022300085070058af0014be001442000832007ee4007ce00070dc007ad8006cd40072d00072c40062c00070ac006cac0062ac00569c006698005e9800140c008408000804005800 38) (.L 35 0x2a52692a366900546c0052682a566d2b4e6d293269004e6c00609c0068c0007ad0007cf4007ef80082fc0056a80054a4003668005264003464003258002c500028480036400024340085070058af0058ab0058a7001442000a3600569c00140c008408000a04005800 26 42)))) (.M 0 0 2 253 (.M 0 0 1 247 (.LM 111 0x706c384c6d38346d387e69007098007e683834993f7c69387c69007c683e2a69007c540034543e6c551a5455362c552a2c55006c58005458365c593636592a3659005c580036582e60591b4e59004e6c00605836546d27546d3048592a2e5900546c004c6800545c0048582a346d3e52692a52692652692a565d244e5900526800565c004e581730ad3e6ca52a569d29549938566d2932692b4e612b365d304a59274a59273059004e6000609c0060900068c0006cb8007ad8007ad0007cf4007cd8004a58007ef8007ee00070d8006cd00068b80056a80054a400529400566c005468003668005264003464003258002c5000284800243c0080ff0058af0058ab0058a70012ba001292001262000e3e007ce00060b80070ac006ca8006ca400569c005498006094004e94004e90004c6c00365c00305c003058002e58002c5400120c008008000e04005800 27) (.M 0 0 1 254 (.LM 108 0x6e94377c95372a95377e55007edc007cdc3f3cdd3e3cdd006e78377e79007e783f2a79007e543f7055007054384a55007094387c95007c943e56953e2a95387c55005694007c542b7a953e6c55007a94006c54003c543d2a95367a551e7a55007a543d6855006854345c55005c542e60550060543f7c79304855007c78007a780048543e36793d36793e7a6d244e55007a6c004e543f70dd3e6cad3d60953e6c793d606d3d566d344a55304a55274a55273055004e6000609c0060900068c00068b8007ad8007ad0007ac0007cf4007cd8004a54007ef8007ee00070d8006cd00068b80060b800529400566c003668003464003254002a4c0026440022300080ff0058af0058a70012ba001292001262000832007ce00070dc007aac006cac006894006094004e94004e90006c7800606c003c6c00305400120c008008000804005800 37) (.LM 111 0x706c384c6d38346d387e69007098007e683834993f7c69387c69007c683e2a69007c540034543e6c551a5455362c552a2c55006c58005458365c593636592a3659005c580036582e60591b4e59004e6c00605836546d27546d3048592a2e5900546c004c6800545c0048582a346d3e52692a52692652692a565d244e5900526800565c004e581730ad3e6ca52a569d29549938566d2932692b4e612b365d304a59274a59273059004e6000609c0060900068c0006cb8007ad8007ad0007cf4007cd8004a58007ef8007ee00070d8006cd00068b80056a80054a400529400566c005468003668005264003464003258002c500028480024340080ff0058af0058ab0058a70012ba001292001262000a36007ce00060b80070ac006ca8006ca400569c005498006094004e94004e90004c6c00365c00305c003058002e58002c5400120c008008000a04005800 27))) (.M 0 0 1 247 (.LM 112 0x706c384c6d38346d387e69007098007e683834993f7c69387c69007c683e2a69007c540034543e6c551a5455362c552a2c55006c58005458365c593636592a3659005c580036582e60591b4e59004e6c00605836546d27546d3048592a2e5900546c004c6800545c0048582a346d3e52692a52692652692a565d244e5900526800565c004e581730ad3e6ca52a569d29549938566d2932692b4e612b365d304a59274a59273059004e6000609c0060900068c0006cb8007ad8007ad0007cf4007cd8007ef8007ee0004a580082fc0070d8006cd00068b80056a80054a400529400566c005468003668005264003464003258002c5000284800243c0085070058af0058ab0058a70012ba001292001262000e3e007ce00060b80070ac006ca8006ca400569c005498006094004e94004e90004c6c00365c00305c003058002e58002c5400120c008408000e04005800 27) (.M 0 0 1 254 (.L 95 0x417255008254007254416255394a55314a55007294006294397e95317e95007e943f2a95397e55007e543f70550070543f7095384a55007094387c95007c943e56953e2a95387c55005694007c542b7a953e6c55007a94006c543d2a95367a55007a543d6855006854345c55005c542e6055006054304855004854244e55004e544172c53e6cad3d6095344a55304a55274a55273055004e6000609c0060900068c00068b8007ad8007ad0007ac0007cf4007cd8007ef8007ee0004a540082fc0082e40072e00070d8006cd00068b80060b8005294002a4c0026440022300085070058a70012ba001292001262000832007ee4007ce0007ec40072c4007aac006cac006894006094004e94004e9000305400120c008408000804005800 21 65) (.LM 112 0x706c384c6d38346d387e69007098007e683834993f7c69387c69007c683e2a69007c540034543e6c551a5455362c552a2c55006c58005458365c593636592a3659005c580036582e60591b4e59004e6c00605836546d27546d3048592a2e5900546c004c6800545c0048582a346d3e52692a52692652692a565d244e5900526800565c004e581730ad3e6ca52a569d29549938566d2932692b4e612b365d304a59274a59273059004e6000609c0060900068c0006cb8007ad8007ad0007cf4007cd8007ef8007ee0004a580082fc0070d8006cd00068b80056a80054a400529400566c005468003668005264003464003258002c500028480024340085070058af0058ab0058a70012ba001292001262000a36007ce00060b80070ac006ca8006ca400569c005498006094004e94004e90004c6c00365c00305c003058002e58002c5400120c008408000a04005800 27)))))))))))))
private lemma ok_G22_L2_R2 : ckA 13 2049 2 6 10 99 Q_G22_L2_R2 T_G22_L2_R2 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e ha hq hc he4 hen hem full x y x' y' hxy hxy'
  subst hc; subst he4
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 4, a + 4 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 4 - 1, a + 4 - 1 + 1, a + 4 + 4 - 1, a + 4 + 4 - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 4, a + 4 + 4}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  rcases (show a + 4 + 4 = n - 2 ∨ a + 4 + 4 ≤ n - 4 by omega) with hr | hr
  · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, a + 8])
      rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
    exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 6) (E := 10) (by omega) (by omega)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G22_L2_R0
  · have Y := lay_of (n := n) (Z := 13) (f := 2049) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, a + 8, a + 9, n - 2])
      rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
    exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 6) (E := 10) (by omega) (by omega)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G22_L2_R2
