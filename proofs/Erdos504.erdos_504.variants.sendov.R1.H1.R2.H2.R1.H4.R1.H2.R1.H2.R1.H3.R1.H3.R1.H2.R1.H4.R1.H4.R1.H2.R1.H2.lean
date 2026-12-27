import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
The opposite pairs (a, a + 4) and (a + 3, a + 7) cannot coexist when e = a + 8,
e < n - 1 and only the class (true, a, a + 4, e) is empty, for the end positions of this leaf. Contracted
layouts, each refuted by a kernel-checked propagation certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2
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

def Q_G22_L0_R0 : ℕ := 0x874168416741854175418731683167315831573184317431284127412831273185117511651184117411641154111831173135113411251124118501750165017401640154010831073135013401250124015101410187406840854087306830673058305730843074302840274028308410741064105410183035102510850075006500840074006400540008303500340025002400510041000732073304020403
def T_G22_L0_R0 : Tr := (.M 0 0 0 254 (.LM 11 0xa04000804000e14000c1000121f00101b001624001620001a2f001c34001c00 1) (.M 0 0 0 247 (.LM 29 0xa00c00960c00a13c009f34009728009520009b18009118008d100088f4007a040080040066040080fc007ef8007af00078ec007ce80076e80074dc006ed40066c80064c40062b8005cac0056a4006a9c00529c004e00 3) (.M 0 0 1 247 (.LM 15 0x300000220000305c002e58002c54002a4c00264800224000203c001e2c00162400121c002414000e14000a04 0) (.M 0 0 2 254 (.LM 26 0x1c0c001a0c003038002e3400366000345c00140c00322b003a6c003868003a64003e74003c7000960c00427f00407b00972400931c008f14008b040082e00070b0004484004480005808004408 3) (.M 0 0 3 254 (.LM 23 0x4e00004c0000529c0050980056a70054a3005cac005ca80060bb0078c00086f0006008005a080084b7008b0c008d08009118008f1400952300931f00972800972400960c 0) (.M 0 0 3 247 (.LM 12 0x4a08004408004a9000488c00448400427c004674003e74003a6c003660003038001c0c 2) (.M 0 0 0 253 (.M 0 0 2 251 (.LM 36 0xa04000e14007a0400121f0088f4001624001a2f008d10003034009b18003660009f34003a6c001a0c00a13c003e7400a00c00960c00427f009728009520009118008d08007af00078ec0076e80084e40074d8006cd00072b4006898004484005a08004408004c00003000 1) (.L 67 0x2e5265005c640052642e3a65290065005c740052001d54b92e4675001465294e01294c010a1c01004e0000529c0052980056a7005cac005ca8005ca40062b8001c000064c70066c8001c34001a3000182c00162400121c000e14006604000a04007a040088f4008d10009118003a64009523009728004674003a6400325000322800282800960c00140c00488c00a00c00a138009d30009914008b0c0086f0007ac00078c00060bc005eb8005ca80054a0005098004a90005c8c005474001c28006008004a08004c00 25 46)) (.M 0 0 2 251 (.L 56 0x46943d00943c008c3c46163d4a063d008c2c00940c0b9b1946102d4aa00d4a960d0f220d111c0d001c0c003038009b18003660009f34003a6c001e2c001620001018000c1000080400a13c00a128003e74001e2c00a00c00960c00660400427f00203f009728009520009518009118008d080084e40066c80064c40062b80072b4005cac0056a400529c00448400224000223c002238009a2c008c20005a08004408004e00002200 15 70) (.LM 26 0x960c009728009520009118008d100088f400a00c007a0400660400a138009d30009914008b0c0086f00066c80064c4007ac00078c00060bc0062b8005eb8005cac0056a400529c006008004e00 3)))))))))
private lemma ok_G22_L0_R0 : ckA 9 0 0 4 8 81 Q_G22_L0_R0 T_G22_L0_R0 = true := by decide +kernel


def Q_G22_L0_R1 : ℕ := 0x9741874167417541983197318731683167315831573184317431287128412741283127318511751165119411841174116411541118311731351134112511241195018501750165019401740164015401083107313501340125012401510141019840974087406840674085407540983097308730683067305830573084307430284027402830951085107510651094108410741064105410183035102510950085007500650094008400740064005400083007303500340025002400510041000732073304020403
def T_G22_L0_R1 : Tr := (.M 0 0 0 254 (.LM 11 0xa04000804000e14000c1000121f00101b001824001820001e3300203c002000 1) (.M 0 0 1 247 (.LM 22 0x400000380000280000407c003e78003c7400386c003668003464003a60003260003058002c5400284c00264800244400223000182400121c002a14000e14000a04 0) (.M 0 0 2 254 (.LM 28 0x1e0c001c0c00363c00343800466c00446800160c00422f004a8c004888004a84004e94004c9000529f00509b0054a40054a000bc0c00bd7400bb6c00b76400b35c00af4800a5200090e80056a8007408005608 3) (.M 0 0 3 254 (.LM 24 0x6a00006800006ed4006cd00072df0070db0078e40078e0007cf30098f800a930007c0800760800a6ef00af5000b14c00b56000b35c00b96b00b76700bb7000bb6c00bd7400bc0c 0) (.M 0 0 3 247 (.LM 16 0x66080064080058080066c40064c40062c00060b80058a80054a400529c005c94004e94004a8c00466c00363c001e0c 2) (.M 0 0 1 251 (.M 0 0 2 251 (.LM 34 0x380000367200466c006a00006ed4004a8c0072df0078e4004e94003638001c0c00529f0080f00054a400be0c00850300bf7400bb7000b96800b56000b14c00a7240087080092ec0058a8001c34001a3000182400121c000e14007608005808008604000a04 0) (.L 357 0x5dab2d5d992d00bb5400bb3000bb2c5da9555d97555d9b315d97315d7d315db92d5db52d5da92d5d9b2d5d7b2d5d9af95d9af500bb5000bb3400b92c00b52c00a92c5dad515d7b355db1315cb32d5aab2d5da12d5ca12d5aa12d54a12d5c9b2d59992d5c7b2d5db6f95db6f55db0f55c9af55b7cf500b55400ad5000a94000b93400b33000b13000b32c00a12c00b6f800baf400b6f400b0f45d99555a995556995154b5415d7b415c7d355d7b355c7b355db53159b53158b53159b52d5a992d507b2d5bb8f95b7af95db8f55bb8f55db4f558b4f500bb4000b94000b54000b53000ad3000b8f800b8f400b4f400a0f45d7d415c7d415a7d415da3315aa33156a3315cb2f95db0f95cb0f95bb0f95ab0f959b0f95cb2f55bb2f55a9af55d82f55c82f55a82f5597cf5507cf500b53400a33000bb0400b90400b50400b2f800b0f800a0f800b2f45d7d355c7d355a7d35517d315d7d055c7d055a7d055a7b055db4f95cb4f95bb4f959b4f958b4f950a2f959b4f558b4f55a7cf500b55000b4f800a2f85bb3695cb7655ba96159a9615db1555ab15556bb515db1515ab1515baf515aaf5159af515699515599515cb3415a99415499415db1355cb1355ab1355aaf3159af3158ab3156ab315aaf2d57992d55992d54992d5cb3055a85055a7b055baef95aaef959aef9589af9519af95d84f95c84f95a84f95184f95aaef5589af55b82f55982f55082f54180f5587cf5577cf54d7cf5009af800ab3400ab3000b15400b15000b13400b96400b56000b55c00b96b00bb7000bb6c00bb6000bf7400be0c00c60c00c78800c58400c38000bf7400bb6c00b96c00b76400c15c00b75c00b35c00b15000af5000b13000af3000ab3000a93000a330009b3000a12c009b2c00992c009728009518008d1000b0f800aef8009af80098f80084f80082f4007cf4007af00078e00070d80088d0006cd0006800006a00006ed40072df0078e40078e00085040080f40080f0006a0000680000280000850700850300c78800c58400c38000bf7400bb7000bb6c00b96c00bb6800b96800b76800b96400b76400b56400bb6000b96000b76000b56000b36000c15c00b75c00b55c00b35c00bb5800bb5400b55400b15400ad5400b75000b35000b15000af5000ad5000ab5000bb4400b54400ad4400b54000b34000a94000a34000bb3400b93400b53400b13400ab3400a33400b33000b13000af3000ab3000a93000a33000a130009b3000af2c00ab2c00a92c00a12c009b2c00992c009728009518008d1000bb0800b90800b50800a30800870800b70400b50400b30400a10400850400830000b6f800b2f800b0f800aef800a0f8009af80098f80084f80082f800b0f400aef4009af40096f40082f40080f4007cf40080f0007af00078e40078e00070d8006ed40088d0006cd000284c00264800244400223000182400121c000e1400c60c00be0c007c08008604000a04006a00006800002800 75 93)) (.M 0 0 2 253 (.L 55 0x58182100b03000182058b83108b83100b8305cba315d1a3100ba345dbe355f1c3500be385fbc3900bc3808b5715e0639001c0c00343800446800b56000488800b42000b96b00bb70005a9000bf74005eb400be0c0062bc00c60c00bc0c00c78800c58400c38000bf7800bd7400bb6c00b96800b76400b96000c15c00b35c00af5000a9300098f80064c4001c34001a3000b020001820001018000c10007c08006408000804 8 88) (.M 0 0 2 251 (.LM 102 0x3e381f34391f263900263800284c00280000400000407c003e681f4e69004e68274a69004a681a72950072943978950078943c52950078a41a6ee53c7aa53d54a5007aa8006e683d7ca93e58a9374469007cb0006e883e54b13e56a9374e89007cac004e883e04ad274a892748892748693746691f1c691f3639007c080098f800a93000af50007cf4007af00078e40072dc006ed4003638006a0000380000367200c15c00466c00466800c380004a8c004a8800560800c5840058a80056a80054a0005098004e94004e90004c90004888004468003638003438001c0c00529f00c7880054a400c60c00be0c00bf7400bb7000b96800b56000b14c00a7240092ec0058a8006e9c005294006e8c004e7c003e6c004868003e4c001c34001a30001820001018000c10007608005808000804 14) (.M 0 0 0 253 (.LM 75 0x1a240dba250d342500ba340034245dbe355f1c351a142500be380034285fbc391a36291a302500bc3800362800302409b9755e06391b1c291b1629181025001c0c00363800362c00466c004a8c00b82400bb70005c9400bf740060b800be0c00160c0062c000343400302000c60c00bc0c00366b00366300c78800c58400c38000bf7800bd7400bb6c00b76400c15c00b35c00af5000a9300098f8007cf4007af00078e00070d8006cd00066c400386c003668003460001c34001a30001c28001628001424001820001220001018000c10007c08006608000804006800003800 9) (.L 547 0x541c090e0e090e0a095402090e0209541c050e100500a838001c1c001c14001c08000e08000a08001c04001004077c39057c39541a393e1a395410390704390504390104393eb03554ac35549c3501b6215b1c21540c210e1a1d540e190e1a150eb60907a20905a209517e09077c09057c090e1a095b040500a81c00a21c007c1c002a1c00a214007c14002a14002c5700305800a2fc003a6000a21c00a214003e7700a34000a13c009f2800951c008f14008ad400407c006a0000400000200000ad5000b034009c34007c34001c20007c1c001a1c007c14001a1400200c00b608001a0801056d569951077d510d7d390db8f907a2f907a0f90598f95bba393eb8393eb03908b0390104395cba3558ba3556ba354eba353eba3507ba3505ba3502ba3510be0d5db8095bb8090eb8090db8095c7e090e040500ad3000b8fc00b8f800be4000ba3800b03800ba3400ac3400a21c00a01c00981400b808001c0807994507994156a3315c04fd5cb2f90db2f95db0f95cb0f959b0f95f1e415dbe395cbe3958be393ebe3908be3907be3905be3902be3901be395dbe3556be355f1c354c0e155cb209597c0900a33000b2f800b0f800a0f800be4000be3c00be3800981c0799415d7d3907a931517d31057d31517cfd5104fd5fb4f95db4f95cb4f959b4f958b4f907a8f950a2f905a2f95f1c415f1c3d5fbc395dbc395bbc395fbc355dbc3556bc354ebc35517c0900b4f800a2f800bc3800bc3400a81c5c04fd5f84f95d84f95c84f95a84f95184f95e06390106395e063554121d0d1c0d5fb4095db4095cb4095bb40959b4090084f800a824001c0c001a0c00b40807b97d05b97d08b57d01b57d02b17d01b17d07b97505b97501b36d01056d5fb9695bb3690105690db9655cb76501b5650105655fb96159a9615fbb5956bb5109b55107b5515db1515ab15109b15108b1515aaf5159af5154ab395d9b39559b39549b39547d395db13554ab35547d3556ab3107ab31517d31057d315c04fd5104fd5aaef959aef9589af9519af94e9af9059af94204f93f04f95f063d5b14395f06395f06355bbc295f121d5d121d5c121d0e121d0d121d5f12155d12155c12150e12150d1215101e0d0e1e0d0d1e0d5db0095cb0095bb0095ab00959b0095bae095aae0959ae0954aa09519a095f8409427e09577c09547c09589a054d7e05027e05009afc0084fc007ef8007e08007e0400ab38009d34009afc009af8009a14001e0c009a08009c04009a04009b3a00ab3800ab3400ab3000be3c00363c00aa0800b15400b15000b13400467c00466c00b00800b00400b96800b96400b96000b56000b55c004a8c00b82400b42000b40400b96b00bb7000bb6c00bb60005c9400bf7800bf7400bf7000bd6c00bf080060b8005c94004a8400468400425c002e2c00be0c00bc0c001e0c00160c0006040062c000bc2800b62800a82000c60c00bc0c007c0800200000c78800c58400c38000bf7800bf7400bd7400bf7000bb7000bd6c00bb6c00b96c00bb6800b96800b76800b96400b76400b56400bb6000b96000b76000b56000b36000c15c00b75c00b55c00b35c00bd5800bb5800b15400ad5400b35000b15000af5000ad5000ab5000ad4400a34000a13c00bd3800bb3800ab3800a93800bb3400b13400ab3400a93400a334009d3400ab3000a93000a33000a130009f2800951c008f1400bb0800b90800b50800a30800850400830000b8fc00a2fc009afc0084fc00b2f800b0f800aef800a8f800a0f8009cf8009af80098f80084f8007ef8007cf40080f0007af00078e40072dc008ad4006ed40066c40062c00060b8005c94004a8c004a8400468400467c00407c00466c003a6000425c00305800be3c00363c00203c00be3800bc3800ba38002038001e3800bc3400ba3400b83400ac34001e34001c34001a30002e2c00bc2800b628001c2800be2400ba2400b82400b42400b024001c24001a2400be2000b42000b02000a820001c2000182000122000be1c00ba1c00b81c00b41c00aa1c00a81c00a21c00a01c002a1c001c1c001a1c00121c00a818001018000e1800be1400ba1400b81400a214009a14009814002a14001c14001a14001214000e14000c1000c60c00be0c00bc0c001e0c001c0c001a0c00160c00140c00ba0800b80800b60800b40800b20800b00800ae0800aa0800a80800a208009a08008408007e08007c0800660800be0400b60400b40400b20400b004009c04009a04007e04001004000a04000804000604000404006a00004000002000 2 84))))))))))
private lemma ok_G22_L0_R1 : ckA 10 0 0 4 8 100 Q_G22_L0_R1 T_G22_L0_R1 = true := by decide +kernel


def Q_G22_L0_R2 : ℕ := 0xa741874167417541a8319831a73187316831673158315731843174312871284127412831273185117511a41184117411641154111831173134112411a501850175016501a401940174016401540108310731350134012501240151014101a8409840a74087406840674085407540a8309830a73087306830673058305730843074302870284027402830a510851075106510a4108410741064105410183017303510341025102410a500850075006500a4008400740064005400083007303500340025002400810071006100510041000732073304020403
def T_G22_L0_R2 : Tr := (.M 0 0 0 254 (.LM 10 0xa0400080400141400121000182b001627001e30001e2c00263f002600 1) (.M 0 0 1 247 (.LM 15 0x4c00004400002e0000469a003c8a00285e004678003c6c00366400283c001e30001828003214001414000a04 0) (.M 0 0 2 254 (.LM 28 0x240c00220c004248004044005284005080001c0c004e3b0058a40056a000589c005cb0005aac0060bb005eb70062c00062bc00ca0c00c9960064c700c98800c58000c17800bd6400b34000a10c008608006408 3) (.M 0 0 3 254 (.LM 24 0x7c00007a000080f8007ef40085030082ff008b08008b04008f1700a91c00b750008e0800880800b51300bd6c00bf6800c37c00c17800c78700c58300c98c00c98800cb9300ca0c 0) (.M 0 0 3 247 (.LM 18 0x78080074080068080076f20072ea0066d20076e40072e00070d80066c40062c00060b8006cb0005cb00058a400528400424800240c 2) (.M 0 0 1 251 (.M 0 0 2 251 (.LM 35 0x428a0052840044000058a4007c000080f8005cb00085030060bb008b080062c000424400220c0095140066c400ce0c00cd9e009b2b0068cf00cd9000c98c00c78400c37c00bf6800b54400a31000224000203c001e30001828001414008808006808009a04000a04 34) (.L 355 0x64b94d64a94d00c97000c95000c94c64b77164a77164ab5164a751648f5164c74d64c34d64b74d64ab4d648d4d64ab1d64ab1900c96c00c95400c74c00c34c00b74c64bb6d648d5564bf5163c14d61b94d64af4d63af4d61af4d5baf4d63ab4d60a94d638d4d64c51d64c51964bf1963ab19628f1900c37000bb6c00b75c00c75400c15000bf5000c14c00af4c00c51c00c91800c51800bf1864a97161a9715da96d5bc35d648d5d638f55648d55638d5564c35160c3515fc35160c34d61a94d578d4d62c71d628d1d64c71962c71964c3195fc31900c95c00c75c00c35c00c35000bb5000c71c00c71800c31800af18648f5d638f5d618f5d64b15161b1515db15163c11d64bf1d63bf1d62bf1d61bf1d60bf1d63c11962c11961ab19649719639719619719608f19578f1900c35400b15000c92c00c72c00c32c00c11c00bf1c00af1c00c118648f55638f55618f55588f51648f2d638f2d618f2d618d2d64c31d63c31d62c31d60c31d5fc31d57b11d60c3195fc319618f1900c36c00c31c00b11c62c18563c58162b77d60b77d64bf7161bf715dc96d64bf6d61bf6d62bd6d61bd6d60bd6d5da96d5ca96d63c15d61a95d5ba95d64bf5563bf5561bf5561bd5160bd515fb9515db95161bd4d5ea94d5ca94d5ba94d63c12d61992d618d2d62bd1d61bd1d60bd1d5fab1d58ab1d64991d63991d61991d58991d61bd195fab196297196097195797194b95195f8f195e8f19558f1900ab1c00b95400b95000bf7000bf6c00bf5400c78000c37c00c37800c78700c98c00c98800c97c00cd9000cf9b00ce0c00d60c00d5ae00d5a400d3a000cd9000c98800c78800c58000d17800c57800c17800bf6c00bd6c00bf5000bd5000b95000b75000b15000ab5000af4c00ab4c00a94c00a74800a53c009f3800bf1c00bd1c00ab1c00a91c00991c009718008f18008d14008b040082fc009cf4007ef4007a00007c000080f8008503008b08008b0400992c009518009514007c00007a00002e00009b33009b2f009b2b00285e00d5a400d3a000cd9000c98c00c98800c78800c98400c78400c58400c78000c58000c38000c97c00c77c00c57c00c37c00c17c00d17800c57800c37800c17800c97400c97000c37000bf7000bb7000c56c00c16c00bf6c00bd6c00bb6c00b96c00c96000c36000bb6000c35c00c15c00b75c00b15c00c95400c75400c35400bf5400b95400b15400c15000bf5000bd5000b95000b75000b15000af5000ab5000bd4c00b94c00b74c00af4c00ab4c00a94c00a74800a53c009f3800c93000c73000c33000b13000c52c00c32c00c12c00af2c00992c00972800c51c00c11c00bf1c00bd1c00af1c00ab1c00a91c00991c00971c00bf1800bd1800ab1800a718009718009518008f18009514008d14008b08008b040082fc0080f8009cf4007ef400283c001e3000182800141400d60c00ce0c008e08009a04000a04007c00007a00002e00 83 100)) (.M 0 0 2 251 (.M 0 0 0 251 (.L 365 0x3152810062a4005ea40062803150a52f50a52f40a5313ea52f3ea52f62a12f6081314281313e812f3e813122812f627d31607d2f607d315c7d2f5a7d31507d2f507d31427d3142450062a000628400608000607c005c7c005a7c00507c3154a1312085305a813158813058812f5881304281302281305a7d2e527d31487d30487d2f487d2e487d2d487d28487d30427d2d407d30207d315e45304245315841304241005ca40054a0005e90005090006084005a80005880005a7c00487c005e440062400058403140a52f40a52e40a52a40a1285c913120912f2091302285312085302085315c81305c812f5c812d5c812c5c812d5c7d2e407d24207d2f60452f20453160412f6041315c412c5c41006290006090005c90005c80005480006044006040005c400048403122913022912e2291314a81304a812e4a812a4a8124207d305a453158453058452f58452e58452d5845305a412f5a412e4241312a41302a412e2a412d2241242241005c84004a80006254006054005c54005a44005844004844005a403122853022852e22852522813106553006552e0655315c45305c452f5c452d5c452c5c45244a452d5c412c5c412e2241315c0d305c0d005ca0005c44004a44005c0c002a0c2f5ab9305eb52f50b12d50b12862a93158a52f58a52e58a52f40a53158a12e58a12f56a12e56a12d56a1305a912f5a912e40912840913158853058852e58852f56812e56812d56812c52812a52812522812122812e567d2b407d29407d28407d21207d305a552e2c552e20552f56452e56452d56452c4245254245312c45302c452e2c45252c452e56412c42412f2a412d2a41242a412c22412b22412122412e560d312c0d302c0d2e2c0d152c0d16240d00240c0042480042440052840052800058a40058a00058840060b4005cb0005cac0060bb0062c00062bc0060bc005eb40062b0005eac005aac0058a00056a000588000568000528000508000584400564400424400404400560c002c0c002a0c00240c00220c0066c4002c54002c44002a4000284000ce0c002c0c00cd9e0068cf002e5b002e57002e5300cd9000c98c00c78400c37c00bf6800b54400a3100066c40062c00062bc0060bc0062b80060b8005eb80060b4005eb4005cb40062b00060b0005eb0005cb0005ab0005eac005cac005aac0062a80062a4005ea4005ca40058a40054a4005ea0005aa00058a00056a00054a00052a0006294006094005c94005494005e90005c90005a90005090004a90006284006084005c84005884005284004a84005e80005a80005880005680005280005080004a8000488000428000567c00527c00507c00487c00427c00407c006258006058005c58004a58005e54005c54005a54004854002c54004248002c48005e44005a44005844005644004844004244004044002c44002444005840005640004240003e40002a4000284000224000203c001e2c00162400121000ce0c00560c002a0c00240c00220c008808006808000804002e00 32 49) (.L 114 0x31527d0062a400627c313ea531607d31507d0062a000607c00527c003e78003c2c3154a1305a7d0b46790054a0005a7c00507c00467800462c2a40a12d5c7d285c7d30487d2e487d2e407d231e7923203d23202d006090005c90005c8000548000487c0046403022912e22912e4a812a4a8124207d305c45234841242241005ca0004a80005c440048443158a12e58a12e56a12e56812a528125228129407d2e56452e4a45244a45254245004a9000488c004a44004c97004c93004244004c0000440000428a0052840052800058a40058a00060b4005cb0005cac0060bb0062c0005aac0056a000508000424400404400220c0066c400ce0c00cd9e0068cf00cd9000c98c00c78400c37c00bf6800b54400a3100060b8005cb40062b00062a80054a4005c94005494004a8400568000407c005644003e40002240003c3c00203c00202c001e2c001624001210008808006808000804 31 49)) (.M 0 0 3 253 (.LM 40 0x80f8007c0000440000850300428a008b08005284008f1700a91c0058a400b750006cb000bd6c0070d800d1780072e000d3a00076e40078ef00d5a400780800740800d7ab0072ea0072dc006ed4006aac0056a000508000424400404400224000203c001e2c00162400121000d60c00220c008e08000804 62) (.M 0 0 1 254 (.M 0 0 0 253 (.M 0 0 2 253 (.L 331 0x282015005014002014051441104029283e15103e1528141500507c005028004028003e1428387d28187d2838312840292838292036292822292022292838151f0c151c02151c5205005070003e7000406c002228003e18003e14001414005204000a040118a52852711f187120166d20126d0a18410518412840311040312938311142292018291c18292016251f40191c18151c14150532051c18052912051c120500527000403000383000402c0042280038280052240038240040180038140032140038040032040112a50a188109168129427105147101127120186d2942311c4231201a31201a2d1c42291142292136291c36292118292942251c4225293a252934252134251b32251d1625200e1919081519121119120500427000426c005268004268004034004230003e30003a2c003628003a2400362400322400401c001804091675211a7121166d291669211669211269204235293c31283c31213c31203c311f3c311c3c3129422d1d422d1b12291936252116251b162520421d0c3c05005268004234003c3000422c00362c00421c1a36850a188509168507108528407d2942792840791f40711e4071293a71213c6d203c6d21186d293a692116692840411f4041212235211c35211c311e16311d422d293c2d213c2d203c2d1b3c2d211c2d1d1c2d1b32291118291018291d34251c34251a3025211c2121221d1f40192020191f18151018150c16050c08050b080500424400404400404000423800403400401c0052840050800052740050700050440058a40056a0006cb0006aac001204000a040008040070d8006ed40036640032280036240034240030240032140032100030100036670034630072e00072dc00428000407c004278004078003e78003c6c003c68004244004040003e30003c2c003c040074e700448700448300447f00447b0072e00072dc0070d8006ed4006cb0006aac0058a40056a00052a000589c00529c00528400508000428000507c00407c005278005078004278004078003e78005274004e74004274005070004270004070003e70003c70003a7000426c00406c003c6c00386c004268003c68003a68003868003668003664003460005044004244004044005040004040003e4000224000203c004238003a38004034003834002234001c34003c30003830003630002230002030001c30001a30003a2c00362c00342c001e2c001c2c001a2c00182c003628003228002228002028001828003424003224003024001624001424001c2000401c00221c00101c003e18002018000e18003214002014001814001414000c14003010001810001610001210000a1000220c001c0c001a0c007408001204000a04000804004400 5 40) (.LM 402 0x4014203215202215202015004064002214002014201265200a65200865051441104029114215213e15203e15113e15103e15201415110615202211201211053e0d1f0a0d004028004024004214003e140022102036292022292034252022252132151f0c15116c1111521100406c004068004264002228002224003e18003e14001414006c10005210000a0c000a040412d920166d20126d2016692012692016652112652108652008650514450412450a18410518411040311142292018293652253642251142252016251f401920181521141520161129121121121105320d191c0d05140d05320500323800403000402c00422800522400422400401800321400321000320c00140c0032040412a50a188105188109168104168120186d201669201865031265051445191239201a31201a2d1142292136290336292118292942250e4225293a250e3a252934252134250334251b32251d1625200e19211815200e15190815191211200e111b420d1a420d093a0d19120500426c005268004268004034004230003a2c003628003a2400362400322400401c003e0c09167521166d291669211669211269211665091645041645204235213c31203c3129422d1d422d11422d19362d1b12291936252116251b162520421d2116111f3c0d1e180d005268004234003c3000422c00362c00322c00421c3652851a36850a18850518850916850416850710850510850410851a3681213c6d203c6d21186d293a69211669213c65203c652118653652453642452942452042451f42451f2045360645191839191439204235212235211c35193631211c311e16311d422d293c2d213c2d203c2d1b3c2d193c2d211c2d1d1c2d1b32291118291018290e18291d34251a30250e1625211c2120421d21221d2020191f18151118151018151f420d1e420d19360d211c0d1b180d19180d0a180d05180d1a160d09160d00222400221000220c006c4400424400423800420c0052840052740058a4006cb0006ca4006c840070d8001204000a040072e00036640032280036240034240030240032140032100030100036670034630076e400428000407c004278004078003e78003c6c003c68003c64004244004040003e30003c2c003c0c00180c00160c0078ef00448700448300447f00447b0076e40072e00070d8006cb0006ca40058a400589c00529c006c8400528400428000427c00407c005278004278004078003e78005274004e7400427400426c00406c003c6c004268004068003c68003a68003668004264004064003c64003664003460005244004244004044003e44004040003e4000224000203c004238003a38003238004034002234001c34003c30003630003230002230002030001c30001a30003a2c00362c00342c00322c00222c001e2c001c2c001a2c00182c003628003228002228002028001c28001828006c24003424003224003024002224001c24001624001424001c2000401c00221c00101c003e18002018000e18003214002214002014001814001414001014000e14000c14006c10003010002210001610001210001010000e10000a10006c0c00420c003e0c003c0c003a0c00360c00340c00320c00220c001c0c001a0c00180c00160c00140c00120c000a0c007808001204000a04000804004400 5)) (.M 0 0 2 253 (.M 0 0 0 251 (.LM 68 0x6c2c36582d361e2d006c3c00582c36283d2c4e2d006c50004e2c361e5136203d27522d006c4000522c362a41293a2d006c54003a2c3620553622411d422d006c4400422c3606452c1e2d291e2d211e2d211c2d00220c0040440042380052840050800052740058a40056a000589c006cb0006aac0070d8006ed4001e2c0072e00072dc002a4000283c0074e7002e57002e5300589c00529c004e7400427400224000583c00523c00423c00203c003a38001e2c001c2c001624001210006c0c001c0c007408000804002e00 11) (.LM 412 0x282c0b6e510b6a5137722d35722d37602d35602d37122d35122d37082d35082d3772253572253760253560253708253508253772113572113760113560113548110072dc0072d4006ec0006ac00060bc005e54004810392add3922d5372ac13522c1042a913072552f725515721100725400605400724400604439165530165539124530124530722d30722530721100722c0072240060240072100060100916e50416e539602d30162530161100602c303c2d00607830707900707800607800602c006024002224006010385c79384a793816793016792e167925167930702d2e702d25702d307025115c25307011157011005c78004a7800702c007024005c240070100916e10416e12e6c79256c79251679385c2d255c2d384a2d382a2d2e1625111625151611006c78005c78005c2c004a2c002a2c00222c005c243616792e16792e6c2d256c2d156c2d116c2d2e6c25116c25156c11006c2c006c24006c100412d936582d3658252c30252c162500586000582c2c34612c4e2d2c4e25271625005868005860004e2c004e2409169d2c4e692c4e6136522d2c522d27522d27062d004e68004e6000522c00160c18349d2c5269275269271261397055396c55386c55376a51293a2d273a251d16250b240d005868005268007254007054006c54006e50006a50003a2c00242c003a240916752c1669291669392255382255362255372051352051396c45386c45376a4136422d2c422d29422d27422d1d422d12422d0072bc005268006c44006a4000422c355ec1356ebd3960bd386cb9386c95385c951e3e95365285273a8525467d365279293a69273a69376a55385c552f5a55364a552e4a55354851372a51396c45386c45305c45384a45364a45304a452e4a45380645360645376a413748413548413522412c3c2d293c2d213c2d271c2d211c2d1d1c2d38082d36082d2736251d3625380825360825387211367211002a2c002a10007054006e54005e54002a4400222400240c00220c004248007244006c44006a44004a440040440042380052940052840050800052740058a40056a000589c005c94005a54006cb8006ab4006cb0006aac006ca4006c94006a90006a54006a440036240070d8006ed40070b8003c6c003c2c0072e00072dc0072d80072d40072c000467c004678004a54004850007244004a4400484000722c00722400721000160c0074e7004c97004c93004c8f0072e00072dc0072d80070d80072d4006ed40072c00070c0006ec0006ac0006ebc006abc0060bc0070b8006cb80060b8006ab4005eb4006cb0005cb0006aac006ca40058a40056a000589c00529c007094006c94006094005c94005294006e90006a90004a8c005884005284004e84005080004a7c00467c005878005278004a78004678004278003e78005274004e74004274004e6c003c6c003a6c004e68003a68003460006e54006c54006a54005e54005c54005a54004a54004854006a50004850002a50004248006a44004044002a4400244400284000224000203c004e38004238003a3800722c00702c006e2c006c2c006a2c004e2c003a2c00342c002a2c00282c00242c00222c001e2c001c2c007224007024006e24006c24006a24003024002224001624007210007010006e10006c10006a10002a1000161000121000700c006c0c004e0c00240c00220c001c0c00160c007408000804004c00 11)) (.LM 295 0xc95064c55164b95164ab51648f5164ab1d00c97000c57000c95400c55055b79154af8964b77162b77162af7164a97162a97162c96d62c95d64b75d648f55648d5564c75162c75164b75164b71d00c96c00c95c00c75000c91c00c91864bb6d64c55d648f5d63c15164bf5163bf5162bf5163ab51638f5164c51d63ab1d64c519649519628f1900bb6c00c55c00b75c00c75400c15000bf5000c92800c51c00c51864a97162a9715da96d5bc35d648f5d628f5d648f55638f5564c35163c35162c35160c3515fc35164972964c71d62c71d62c719638f1900c95c00c35c00c35000bb5000c92c00c71c648f5d618f5d64b15163b15161b1515db15164c52d64c52963c11d64bf1d63bf1d62bf1d61bf1d60bf1d63c119608f1900b15000c52c00c52800c11c00bf1c00af1c00c118648f55638f55588f5164c72d62c72d62c72963972964c31d63c31d62c31d60c31d5fc31d57b11d60c319618f1900c92c00c72c00c31c00b11c64052d63052d64991d63991d61991d58991d64c20963c20900c36c00991c00c20800960862c18563c58162b77d60b77d64bf7162bf7162a9715dc96d64bf6d61bf6d62bd6d61bd6d60bd6d62c15d61a95d5ca95d5ba95d64bf5563bf555bb9555b8f5562bd5161bd5160bd515fb9515db951588f51558f5163c12d62c12d63c12962bd1d61bd1d60bd1d5fab1d58ab1d4c051d61bd195e8f19558f1964be0963be0961be0961bc094b98094c90095e8e0900900800ab2000ab1c00b95400b95000bf7000bf6c00bf5400be0800c78000c37c00c37800c78700c98c00c98800c97c00cd90009920009008008e0800cf9b00932300cd9000c98c00c98800c78800c98400c78400c58400c78000c58000c38000c97c00c77c00c57c00c37c00c17c00c57800c37800c17800c97400c97000c57000bf7000bb7000c56c00c16c00bf6c00bd6c00bb6c00b96c00c96000c76000c36000bb6000c55c00c35c00c15c00b95c00b75c00b15c00c95400c75400bf5400b95400b75400b15400c55000c15000bf5000bd5000b95000b75000b15000af5000ab5000c93000c73000c33000b13000c52c00c12c00992c00c12800972800ab2000992000c51c00c11c00bf1c00bd1c00b71c00af1c00ab1c00a91c00991c00bd1800ab18009518008f18009514008d14008b080085000080f800ce0c00c80800c60800c20800be0800bc08009608009008008e08009204007c00 84))) (.LM 24 0xcd9000c98c00c78400c37c00bf7000b95400ab1c008f18008d14008b080085000080f8007c0000440000cf9b00ad57003c8a003c6800346000301000ce0c008e0800ac04000804 100))))))))))
private lemma ok_G22_L0_R2 : ckA 11 512 0 4 8 108 Q_G22_L0_R2 T_G22_L0_R2 = true := by decide +kernel


def Q_G22_L1_R0 : ℕ := 0x985179519651984179417841694168419541854139513941384196218621762195218521752165212941284146214521362135219611861176118511751165111941184146114511361135119211821172116211521109510851065109410841062105210611985079509650984079407840694068409540854039503850394038409620952085207520652028404620452036203520961086107610951085107510651019401840461045103610351062105210095008500940084006200520061005100842084305120513
def T_G22_L1_R0 : Tr := (.M 0 0 0 254 (.LM 17 0xe04000c04000a04000804001a1c001818001a14001810001e34001c3000223f00203b002844002840002c53002e58002e00 1) (.M 0 0 0 247 (.LM 30 0xca0c00c40c00cb9000c98c00c58400c37c00c77400bf7400bb6c00b75400aa0400b00400960400b15c00af5800ab5000a94c00ad4800a74800a53c009f34009728009524009318008d0c008704009af00082f00078d4006a00 3) (.M 0 0 1 247 (.LM 16 0x4600003400004688004484004280004078003c7000346400326000305000284400223c003834001e34001a1c000e04 0) (.M 0 0 2 254 (.LM 25 0x160c00140c00120c00502f004e2b004c270054a000529c0054980058a80056a400c40c005cb3005aaf00c58000c17800bd7000b96400b34000a1100088d8005eb8005eb4006c08005e08 3) (.M 0 0 3 247 (.LM 13 0x6408005e080064c40062c0005eb8005cb00060a80058a80054a000508c00465c002e2c00160c 2) (.M 0 0 2 251 (.M 0 0 0 253 (.LM 40 0x1a14000a04001e3400aa0400223f00b754002844002c5300bb6c00465800c77400508c00c98c0054a0002c2800140c00cb900058a800ca0c00c40c005cb300c58400c37c00bf7400bb6800ab5000a94c00a74800b54400a538009d3000a3140098ec008adc0076d0005eb8006e08005e08006800004600 5) (.L 89 0x548ef100a8f0008ef047a6f15490f100a6f00090f048b6f1537af100a6f400b6f053a8f55b82f100b70400a8f45ba3055b9f05547cf5547cf100b73c00a30400a8f85b873d5bab0d51ab0555870554aaf900ab0c00aaf85bab2155a50d558b0d5590f9558af9548ef5538cf1009f0400a53c00ab2000a91c00a71800ab1400a50c00ab5300ab4f00ab4b00b75400b74400bb6c00c77400c98c00cb9000ca0c00c40c00aa0400960400c58400c37c00bf7400bb6800ab5000a94c00ab4800b54400ab4400972800952400a92000a71c00911c009318008f1800a314009f0c008d0c008b0c0087040090f8008af8008ef4007cf4008cf00082f0007cf0007af0008adc0078cc006e08006600 60 84)) (.M 0 0 1 253 (.L 56 0x4360a10086a00060a0308ca14358a1008ca00058a04678a14378a12c78a10078a03c46a13c668d00668c336a8d006a8c2c82f135008d00460000508c006a000078d40078cc0054a0009af00086c00082b00060b00060a8009f3700a53c008d0c0087040082f00078cc0062c000660000460000a94b00ab50008cf00086f0006acc0064c4008cc00086b0004688004484004280004074003a6c00363000181800640800aa04000c04 40 67) (.M 0 0 1 254 (.M 0 0 3 253 (.LM 88 0x825c41585d41145d41482900829000585c00482841449141665d2c145d242e2900828800488800665c00485c0058284158892c5289242c89336a5d35465d24145d2c5229242c290058a4006a8c0048582c60a535008d4150892446592434592c34291a2c29006a000078d40082cc009b04009af00082b0003458002e28003400009f3700a53c0082f00078cc006acc00465c00465800660000460000ab4b00b75400508c00508800bb6c0054a000c7740060b00060a80060a400c98c0062c000cb900064c40082a000529c00488c005288004e88005868004868004658004458002c54002a50002840002038001c30005228002c2800181000ca0c00140c00640800aa04000804 23) (.L 559 0x23a605238605236005235c0523040500a68c00868c005c8c004608006004005c040046040146c12388b944aa8d2ea88d559a8d548c8d537a8d53608d43608d55508d44028d2e028d2302092ea605239a052e88054474052350050088e80088b800b31300b96400bd7000a8b800a6b80088b8005cb4005aac0056a4005294004a7c003e4800242000100c00c17b00c58000ab3400a91800a6f400aaa000608c00c40c00160c009a040050040016002e89512e894d55833555793554871953a8f55582f15582a15578a14178a10178a1558c8d308c8d54868d55828d44828d4d788d2302094d82053c82052382052880054074050b660100a90c00ab0400890400a8f40080e80088b80078a000a88c008c8c007a8c00788c00662c0082040046042881555579352ea91154890d44ab05559f05019f05558d05559f013a9f01019f01547cf5558cf14f02e93c46a1547c8d55668d46668d44668d43668d41668d3e668d3d668d3c668d30668d2e668d02668d01668d332e2d4faa0500ab3c00ab1800a91000a8f800a8b800668c00665c00662c2ea75155873d55833d55873555793555871954ab1153ab1155870554aaf95586f144aae94402e95586cd3c46a14d6a8d3e6a8d3d6a8d3c6a8d336a8d336a5d35465d336a2d35462d44aa0500ab1000a71000ab0c00aaf800a6b8006a8c558b11538711558b0d558b05557ef9557ef14f02e94002e9557ecd5358b935008d02008d4f86054d86054186053c860533860540840530040500ab1400a70c00aafc00a6b00086040084040046004491513e91512e8f5144914d2e874d2c874d30714d2c714d55a53d018d3d55a535018d3523693554ab2153ab21538f214fa5194da519559119548f1955031555911153871155a50d54a50d53a50d01a50d4d9f0d538d0d2e830d2c830d01a5095287094f9b054f83015502fd5590f9548ef55378f5538cf14f70e95502e94f02e94402e94002e94fa4e1538ce14d6ad13086cd0286cd2e82cd4678cd4478cd4378cd3f78cd3e78cd3d78cd0278cd0178cd4158b93358b92e548d33008d35005d33005d35002d4302093c020953aa0552aa05449005538e05528c054f8c054d8c05438c05418c053c8c053f8a05338a05457405027405232e010b2e0100aae8008ae8002a480074080072080074040090e80090e40086c00082b0003054008608009004008e04008c0400326300ab2000a91c00911c00a718008f1800a50c008d0c009f04008704009af0008cf00086f00082f0008acc0082cc0078cc006acc003464006600003400002e00000400009ad400688c006a000068000078d40076d00082cc0078cc0080a0002e2c009f34009b04009900009af00098ec009ad400465c00462c009f37009d3300ab5000ab4c00a94c00ab4800a94800a74800a53c00a53800a53400ab2000a91c00ab1800a91800a71800ab1400aafc00aae800a6e000a6c000508c00160c00aa0400ab5300ab4f00ab4b00502f00b7540054a000548c00b51700bb6c00bb680082b00066b00060b00060a800608c00bf740086c00066c00062c0002e0000c37f00c58400c58000bf7400bd7000bb6c00bb6800b96400b75400ab5000ab4c00a94c00ab4800a94800a74800ab3c00a53c00a53800ab3400a534009f3400ab2000a92000a72000a91c00a71c00911c00ab1800a91800a71800a518009f18009b18009118008f1800ab1400a91000a710009110008b1000a50c009f0c009b0c008d0c008b0c00890c008708009f04009b04008d04008b0400890400870400990000850000830000aafc008afc00a8f80090f8007ef800a6f4008ef4007cf4009af0008cf00088f00086f00082f0007ef0007cf0007af00098ec00aae8009ee80090e8008ae80088e80080e80090e400a6e000a4e0009ee0008ce00074e0009ad4007cd4007ad40078d40076d0006ad00082cc0078cc006acc0064c400a6c0008cc00086c00070c00066c00062c000a6b8008eb80088b80086b80082b80066b8005cb40086b00082b00070b00066b00060b0005cb0005aac0060a8005ca80056a40080a00078a00054a0005294007a8c00788c006a8c00688c00668c00608c005c8c00548c00508c004a7c00346400665c00465c002e58003054002c54002a50003e48002a48002840002038001c3000462c002e2c00242000181000c40c00160c00100c00860800780800740800720800660800640800600800aa0400a60400a404009e04009a04009004008e04008c04008a04008804008604008404008204008004007804007404006004000804000404006a00006800006600004600003400002e00000400 1 35)) (.LM 99 0x464823444923264900464c00262400120c00100c00242300444822224900444422284500445022be5100be505fba5100ba505d1e5100ba3c22c37d5d1a3d5db63500c28800b6346142895b0a355baa1500c28400aa14612285550e1500424400aa1c612a89224649232c4922404521404521284555021d00aa0400b75400bb6c00c37c00bf7400c37f00c58400c40c00140c002c28004658000e0400508c001a1c001a140054a0003834003c730060a800407800445400425000404400448700448300ab5000a94c00a74800a538009d300098ec0076d00062c00046880068000046000034000064c400448400448000428000346400326000c254002c54003050002a50002c4800264800c24400284400244400283c00223c001e34001a14000e14006408000a04 18)))))))))
private lemma ok_G22_L1_R0 : ckA 10 0 1 5 9 102 Q_G22_L1_R0 T_G22_L1_R0 = true := by decide +kernel


def Q_G22_L1_R2 : ℕ := 0xb841984179417841694168419541854139513851b52195218521652146213621b511a51185116511461136116211095106216980b950a950b85098507950785096508650b940a940b840984079407840694068409540854075406540398039503850394038403540b620962086207620b520952065202940284045203620b610961086107610b51085107510651019401840461045103610351062105210095008500940084006200520061005100842084305120513
def T_G22_L1_R2 : Tr := (.M 0 0 0 254 (.LM 16 0xe04000c04000a04000804001a1c001818001a14001810001e34001c3000223f00203b002844002840002e53002e00 1) (.M 0 0 2 254 (.LM 20 0x160c00140c00120c00100c00562f00542b0052270050230060ac005ea80060a4005ea00064c00062bc0068cb0066c7006ad0006acc006cd7006c08 3) (.M 0 0 3 247 (.LM 17 0x8008007c08007008007f02007afa006ee2007ef4007af00078e8006ed4006ad00068c80074c00064c00060ac0016ae00160c 2) (.M 0 0 3 254 (.M 0 0 2 253 (.M 0 0 0 251 (.M 0 0 1 254 (.LM 84 0x54402a50412a3c41005040003c40285e411e5641005678005e402b60793050792f72410060a00072403074a13928410074c00074a00072503a5ec13a62bd3a62a13930510074c40072603a78c53c66c5392861392a512b42410078cc0072540042403c7acd3954553932552f28412a28412128412124410042480056840054780060ac005ea8005ea00074c00072bc0072a80078e80076e4002840007af0007aec007acc003254003050007cf70036670036630066c40062bc0060bc0062a0005ea00054a0005078007264005454005e50005450004250002a50003c48002840002440002038001c3000242000181000100c007c08000804003600 16) (.LM 91 0x54402a50412a3c41005040003c40285e411e5641005678005e402b60793050792f72410060a00072403074a13928410074c00074a00072503a5ec13a62bd3a62a13930510074c40072603a78c53c66c5392861392a512b42410078cc0072540042403c7acd3954553932552f28412a2841212841212441003254003050002a50004248002840002038001c30001818000c04005684005478000e04000a040060ac005ea8005ea0001a1c001a140074c00072bc0072a8001e3400223f0078e80076e4002844007af0007aec007acc003050007cf70036670036630066c40062bc0060bc0062a0005ea00054a0005078007264005454005e50005450004250003c4800244000242000100c007c08003600 16)) (.M 0 0 1 253 (.L 88 0x3d6641007a400066403d66413340410066803320813376410076403b6241006240317241007240395e41005e402f5041005040281c412856390056382b3c392b3a390056a0005674003c382b3ca12b42790e20792b20752b42411e4241004278004240212479212c492f4041214041212441003a380040740042580042480040400044870044830056840056780044000060ac005ea00084000089080072c40074c00072bc0097100078e80076e40076c400992f009b30007af0007aec007acc00a137007cf70076cc0066c40062bc005ea0005e80004280005078002c54002a50003c48002c48003a40002840002440002038001c3000242000181800100c007c0800a004000c04 16 61) (.M 0 0 0 253 (.M 0 0 1 247 (.L 79 0x3d6641007a400066403d66413340410066803322813376453376410076440076403b62453b6241312241006244317245007244395e45005e442f50450050442854450054442a3c45003c441e4245004278004244212479212c492f40452a40452140452124452022410042580042480056840054780060ac005ea8005ea00072c40074c00072bc0078e80076e40076c4007af0007aec007acc004044007cf70044870044830076cc0066c40062bc005ea00054a0005e80005480004280005078002c54002a50003c48002c4800284400244400224000223c001e34002420001a1c00100c007c08000e04004400 16 61) (.M 0 0 1 254 (.L 81 0x3d6641007a400066403d66413340410066803320813376410076403b6241006240317241007240395e41005e402f5041005040281c412856390056382b3c392b3a390056a0005674003c382b3ca12b42790e20792b20752b42411e4241004278004240212479212c492f40412140412124410042580042480056840056780060ac005ea00072c40074c00072bc0078e80076e40076c4003a38007af0007aec007acc004074004040007cf70044870044830076cc0066c40062bc005ea0005e80004280005078002c54002a50003c48002c48003a40002840002440002038001c3000242000181000100c007c08000804004400 16 61) (.L 79 0x3d6641007a400066403d66413340410066803322813376453376410076440076403b62453b6241312241006244317245007244395e45005e442f50450050442854450054442a3c45003c441e4245004278004244212479212c492f40452a40452140452124452022410042580042480056840054780060ac005ea8005ea00072c40074c00072bc0078e80076e40076c4007af0007aec007acc004044007cf70044870044830076cc0066c40062bc005ea00054a0005e80005480004280005078002c54002a50003c48002c4800284400244400224000223c001e34002420001a1400100c007c08000a04004400 16 61))) (.M 0 0 1 247 (.LM 82 0x5044285e45285445005e440054442f72452a3c45007244003c441e4245392845004278007250212479397651212c490042580076502148593b2a51004858007654242a593b46552446550046540042443b628d244a853b48552328552f40452a40452140452124450042480056840054780060ac005ea8005ea00074c00072bc0078e80076e40076c4004044007af0007aec004a9000488c004680004854004650007cf7004c97004c93004c8f0062bc005ea00054a000769000628c004a84005e80005480004280005078002c54002a50003c48002c4800284400244400223c001e34002420001a1c00100c007c08000e04004c00 17) (.M 0 0 1 254 (.LM 95 0x76403b62413b3041006240003040317241187241007240395e41005e402f50410050402854410054402a3c41003c401e56410056782b60793050790060a03074a10074c00074a03a5ec13a62bd3a62a10074c40076600072603a78c53c66c53b2a61392a613b72552b42410078cc0072540042403c7acd3b62613954553948552f40412a40412140412124410042480056840054780060ac005ea8005ea00072c40074c00072bc0072a80078e80076e40076c4004040007af0007aec007acc004680004854007cf7004c93004c8f0066c40062bc0060bc0062a0005ea00054a0007290005e80005480004280005078006260005454003054002a50003c48002840002440002038001c3000242000181000100c007c08000804004c00 16) (.LM 82 0x5044285e45285445005e440054442f72452a3c45007244003c441e4245392845004278007250212479397651212c490042580076502148593b2a51004858007654242a593b46552446550046540042443b628d244a853b48552328552f40452a40452140452124450042480056840054780060ac005ea8005ea00074c00072bc0078e80076e40076c4004044007af0007aec004a9000488c004680004854004650007cf7004c97004c93004c8f0062bc005ea00054a000769000628c004a84005e80005480004280005078002c54002a50003c48002c4800284400244400223c001e34002420001a1400100c007c08000a04004c00 17)))))) (.M 0 0 2 251 (.M 0 0 0 253 (.LM 39 0xe04000c04000a04000804001a1c001818001a14001810001e34001c3000223f00203b002844002840002c53004258212459213c490042782156792b50790056a02b60a10056840060ac0060a00064c00068cb006ad0006ed40070df004487005078003c48002c4800242000100c007008004400 1) (.M 0 0 1 253 (.L 100 0x355279006aa4006a78353ca5355079352479354249006aa0006a843558a1352a850058a0006a542c3ca13568550058780068540042540042482c4a79346255343255212455213c49004a780042780068640062542156792b5079252479342c65346459316455322c550056a0006458004a483560a12b60a12c5279325459323459253e492534491a2c4900345800325400366b003667005684005278003e4800360000527f0060ac0060a40060a00084000089080068c40064c00064a80068cb009710006ad000992f009b30006ed400a1370070df0068c80064c4006ac00062bc006ab00058a4005ea00054a0005894004a7c005078006468004a68005458003258002c54002a50003c48002c48002a48002840002038001c3000242000181800100c00700800a004000c04 30 53) (.M 0 0 0 251 (.L 102 0x355279006aa4006a78353ca5355079352479354249006aa0006a843558a1352a850058a0006a542c3ca13568550058780068540042540042482c4a79346255343255212455213c49004a780042780068640062542156792b5079252479342c65346459316455322c550056a0006458004a483560a12b60a12c5279325459323459253e492534491a2c49003458003254002c54002a50002840002038001c30001810000804005684005278003e48000e04000a0400527f0060ac0060a40060a0001a1c001a140068c40064c00064a8001e340068cb00223f006ad0002844006ed40030500070df00366b0036670036630068c80064c4006ac00062bc006ab00058a4005ea00054a0005894004a7c005078006468004a68005458003258003c48002c48002a4800242000100c007008003600 30 53) (.M 0 0 1 247 (.LM 44 0x4258214859212459213c490042780048582156792b5079242a592446550056a00046542b60a1244a852328550056840060ac0060a00064c00068cb006ad0006ed4004a9000488c0046500070df004c97004c93004c8f004a84005078002c54002a50003c48002c4800284400223c001e34002420001a1c00100c007008000e04004c00 22) (.M 0 0 1 254 (.LM 90 0x6a78355279352479354249006aa4006a84353ca5352c85355079006aa0006a583558a13566590058a00066582c3ca13368590058780068580042580042482c4a79346259212459213c49004a780042780062582156792b50792524793164590056a0006458004a483560a12b60a12c5279325459354a59344a59324a59253e49252c49005684005278003e4800527f0060ac0060a40060a00068c40064c00064a80068cb006ad0006acc006ed4004a580070df004c970068cc0066c40064c4006ac00062bc006ab00058a4005ea00054a0006a94006894006494005894004a7c005078005458002c54002a50003c48002c48002840002038001c3000242000181000100c007008000804004c00 30) (.LM 44 0x4258214859212459213c490042780048582156792b5079242a592446550056a00046542b60a1244a852328550056840060ac0060a00064c00068cb006ad0006ed4004a9000488c0046500070df004c97004c93004c8f004a84005078002c54002a50003c48002c4800284400223c001e34002420001a1400100c007008000a04004c00 22)))))) (.M 0 0 0 247 (.M 0 0 1 251 (.L 110 0x3c62413122410062440078403150453c2a410078540050443c24552854450062a0007848005444002a403156a13c56492b50492a3c451548412422410056a0005478004844003c442b3ca12b42792a42791e4245312c45242c45004278002c44212479212c49164245004258002a48214859154849242445006258004858004848312a59242a593c4655314655244655244a49004654004a480042443c74ad3160ad1242953c628d31488d2a5685244a85232855252c492a40452140452124450042480056840060ac0074c00074ac0078e80078c4007af0004044007ef4004a9000488c004680004a580048540046500080ff004c97004c93004c8f0062c00062bc0056a8005ea00054a0006290004a84005480004280005078002c54002a50005048003c48002c4800284400244400224000223c001e34002420001a1400100c008008000a04004c00 16 60) (.L 141 0x3c62413122410062440078403150453c2a410078540050443c24552854450062a0007848005444002a403156a13c56492b50492a3c451548412422410056a0005478004844003c442b3ca12b42792a42791e4245312c45242c45004278002c44212479212c49164245004258002a48214859154849242445006258004858004848312a59242a593c4655314655244655244a49004654004a480042443c74ad3160ad1242953c628d31488d2a5685244a85232855252c492a4045214045212445004a58004854002c54004650002a5000404400284400223c001e34001a1c000e0400424800940400932a00930c00910c005684009f24009d200060ac00a53c00a3380074c00074ac00a94800a7440078e80078c400ad5000ab4c007af000b15b00af5700b36000b35c007ef4004a9000488c00468000a00400b567009b42009b3e008f220080ff004c97004c93004c8f009b3000992c008f18008d14009710008b100089080062c00062bc0056a8005ea00054a0006290004a84005480004280005078005048003c48002c4800244400224000242000b40c00100c008608008008008400004c00 16 60)) (.M 0 0 1 251 (.L 105 0x3d6641007a400066403d66413340410066803322813376453376410076440076403b62453b6241312241006244317245007acc0076c40072443d62cd3d78c53b78c53974c5395e450078c40074c40072bc005e443c5ec53a5ec53c74bd3974bd2f50450074bc0050443a50bd2854450074a0005ea00054443a56a12f56a12a3c450056a0005478003c442b3ca12b42792a42791e42450042780042442f60ad2a5685212479212c492f40452a40452140452124452022410042580042480056840060ac0074c00074ac0078e8007af0004044004487004483007ef40044000036000080ff00306e0078ec0074e40076cc0066c40062bc0060bc0056a8005ea00054a0005e80005480004280005078002c54003050002a50003c48002c4800284400244400224000223c001e34002420001a1400100c008008000a04 16 61) (.M 0 0 1 247 (.L 105 0x3d6641007a400066403d66413340410066803322813376453376410076440076403b62453b6241312241006244317245007acc0076c40072443d62cd3d78c53b78c53974c5395e450078c40074c40072bc005e443c5ec53a5ec53c74bd3974bd2f50450074bc0050443a50bd2854450074a0005ea00054443a56a12f56a12a3c450056a0005478003c442b3ca12b42792a42791e42450042780042442f60ad2a5685212479212c492f40452a40452140452124452022410042580042480056840060ac0074c00074ac0078e8007af0004044004487004483007ef40044000036000080ff00306e0078ec0074e40076cc0066c40062bc0060bc0056a8005ea00054a0005e80005480004280005078002c54003050002a50003c48002c4800284400244400224000223c001e34002420001a1c00100c008008000e04 16 61) (.M 0 0 1 254 (.M 0 0 0 253 (.L 99 0x3d6641007a400066403d66413340410066803320813376410076403b6241006240317241007acc0076c40072403d62cd3d78c53b78c53974c5395e410078c40074c40072bc005e403c5ec53a5ec53c74bd3974bd2f50410074bc0050403a50bd281c412856390074a0005ea00056383a56a12f56a12b3c392b3a390056a0005674003c382b3ca12b42790e20792b20752b42411e42410042780042402f60ad212479212c492f40412140412124410042580042480056840056780060ac0074c00074ac0078e8007af0003a38007ef40040740040400080ff0044870044830078ec0074e40076cc0066c40062bc0060bc005ea0005e80004280005078002c54002a50003c48002c48003a40002840002440002038001c3000242000181000100c008008000804004400 16 61) (.L 96 0x3a0e1100741c0074103a5a1d3a5a112d1a11005a34005a1c2d0c352d0c1d005a183a0c1d2d74190074183a1e1900743c3a5a3d2d1e19005a3c2d1c3d005a383a1c3d2d74392d2239005a440074382d20453a2239007444005a403a20452d74410074403a28410074503a30510074603a28613a2a510074543a32550074643a2a653a2c55007458001a18000e103a5eb53a54593a34592d28410d0819071a110074bc0074a8001a100078e8002238001e34001e1800223f007af0002844002840007ef40034580032540030500080ff00366b003667003663005eb4005ea00054a0005078007468005458002c54005a50002a50003c48002840002240002038001e38001c30002420001a1c000e18001810000c1000100c008008000804003600 4 58)) (.M 0 0 0 253 (.L 99 0x3d6641007a400066403d66413340410066803320813376410076403b6241006240317241007acc0076c40072403d62cd3d78c53b78c53974c5395e410078c40074c40072bc005e403c5ec53a5ec53c74bd3974bd2f50410074bc0050403a50bd281c412856390074a0005ea00056383a56a12f56a12b3c392b3a390056a0005674003c382b3ca12b42790e20792b20752b42411e42410042780042402f60ad212479212c492f40412140412124410042580042480056840056780060ac0074c00074ac0078e8007af0003a38007ef40040740040400080ff0044870044830078ec0074e40076cc0066c40062bc0060bc005ea0005e80004280005078002c54002a50003c48002c48003a40002840002440002038001c3000242000181800100c008008000c04004400 16 61) (.LM 131 0x2204111c05110e0500221c001c0411021d0e3e051f3805110c05003e700022180038041f0c71113e191f18191c8205003e300082041f74314174050074300074043a1e313a1e0500743c3a5a3d005a3c2d1c3d005a383a1c3d2d74392d2239005a440074382d20453a223900747c007444005a403a207d3a20452d74410074403a28410074503a30510074603a28613a2a510074543a3255007464003e40003e380e207d0c207d3a2a653a2c551f42411c1e19007458004240001e183a5eb53a54593a34592d28412128412124411f2239111a190f1a190f18191c1e050f18050042480056840060ac000e040074c00074bc0074a8001a1c001a180082e80078e8002238001e34001e3000223f007af0002844002840007ef40034580032540030500080ff00366b003667003663005eb4005ea00054a000427c005078008270007468005458002c54005a50004250002a50003c48003e4400284000244000224000383c002038001e38002234002030001c3000242000181800100c008008001804000c04003600 1)))))))) (.M 0 0 2 251 (.M 0 0 0 253 (.LM 31 0xe04000c04000a04000804001a1c001818001a14001810001e34001c3000223f00203b002844002840002c53004258005684002c2800140c00120c0052270060ac0060a40064c00068cb006ad0006ed40070df004487007008004400 1) (.M 0 0 1 253 (.L 359 0x1f3831003e700038301f18711f0c711c82311f1819008230003e30003e184156311f56311f561900567c0056300056182b1c7d2b5431411e312a1e312b1c312b0c312a0c312b54192a1e192b1c1900823c00543c005638411c3d2a1c3d4160392b60390060380054382b5439303e394122393022392a22393020392a203900607c00824400604400544400604000544030207d4120453020452a20454164413064412a644100644000543c3028453228413028412a28412a223d0064500060500054500054443268513068512a68512a64513230512a64452a5e453230453268413068412a6841006460006850005e44008240006840322a61322861306451342a51322a512a2a512f3045416841306441342a41322a412a2a41005e600068540064540054542f2a613228612f28612f64552a64553462552f6255324255343255323255312c553462512f6251324251312c51312a51346241324241312c41312a41006484006864006464006258006254006250006240322c85342c65322c65322a65322c61322861346459316459316455322c55316451306451322c51316441306441322c411f20391f20311f1c311c1e190064a8006458003e40003e38003830001e183466c54160ad3460a93260a9325ea93260850e207d346265323465322a653234612f2c613228612f2861325e59315e59343459323459183259325e553132551930552f2c552a2c55212c55325e51304251302c512f2c512a2c51212c51325e41304241302c412f2c412a2c41212c411f2c412f28412a28412128411628414118411f22391120391c1e311c1e190f1a190f18190e1819001a18002238001e34001e3000223f002844002a400028400068cc0068c40066c40064bc0062bc0060a8005ea800346400346000326000425800345800325400305400305000304400366b0036670036630014aa00568400567c006058005e58005458004258003e58003e30002c2800140c00120c00360000527f0052270060ac0060a400608400607c0060400084000089080082c80068c80068c40082c00068c00064c00064bc0068cb009710006ad000992f009b30006ed400a1370070df009b30009710008908006ed40082d0006ad00068cc0082c80068c80068c40066c40064c40082c00068c00064c00064bc0062bc0082ac0060ac0060a8005ea80056a80060a400648400608400568400607c00567c008270003e70006868006468006464006264003464006460005e60003460003260006258006058005e58005458004258003e58003458003258003058005e54005454004254003254003054002c54006050005e50005450004250003050002c50002a50008244003e44003044002844008240003e40002c40002a4000284000224000823c00383c00223c008238002238002038001e38001e34008230002030001e30001c30002c28001c18001a1800181800140c00120c00700800a004000c04008400003600 12 31) (.M 0 0 0 251 (.L 359 0x325435006434005434320c352a0c35325619321e1900643c00543400561800541832543d2a0c352a56193254192b54192a1e192b1c1900543c005638321c3d2a1c3d2b603900643c006438006038005438321c3d3260392b5439323e39303e393222393022392a22393020392a203900647c00607c00644400604400544400604000544032207d30207d3220453020452a20453064412a644100644000543c3028453228413028412a28412a223d0064500060500054500064440054443268513068512a68512a64513230512a64452a5e453230453268413068412a6841006460006850005e44006840322a61322861306451342a51322a512a2a512f3045306441342a41322a412a2a41005e600068540064540054540064342f2a613228612f28612f64552a64553462552f6255324255343255323255312c553462512f6251324251312c51312a51346241324241312c41312a41324e3500649c006484006864006464006258006254006250006240001e182750c93254a1322c85342c65322c65322a65322c61322861346459316459316455322c55316451306451322c51316441306441322c411f20390f1a190064a8006458003e40003e38004e34001a182854c93466c53260ad3460a93260a9325ea932608532607d0e207d346265323465322a653234612f2c613228612f2861325e59315e59343459323459183259325e553132551930552f2c552a2c55212c55325e51304251302c512f2c512a2c51212c51325e41304241302c412f2c412a2c41212c411f2c412f28412a28412128411628411f22391120392708350d08190068cc0068c40066c40064bc0062bc0060a8005ea8004258003458003254002c54003050002c50002a50003044006040002c40002a40002840002240002238002038001c30001e18001c18001a10001810000c10000c040008040014aa005684006058005e58005458004258003e58002c2800140c00120c000e04000a0400527f0052270060ac0060a400608400607c001a1c001a140068c80068c40068c00064c00064bc002238004e34001e340068cb00223f006ad0002844002a40002840006ed40034640034600032600030540030500030440070df00366b003667003663006ed4006ad00068cc0068c80068c40066c40064c40068c00064c00064bc0062bc0064ac0060ac0060a8005ea80056a80060a40054a000509c00648400608400568400647c00607c006868006468006464006264003464006460005e60003460003260006258006058005e58005458004258003e58003458003258003058005e54005454004254003254003054002c54006050005e50005450004250003050002c50002a50003e44003044002844003e40002c40002a4000284000224000223c002238002038001e38004e34001e34001c30002c28001a1c001c18001a18001a14004e10001810000c1000140c00120c007008000e04000c04000a04000804003600 13 50) (.M 0 0 1 247 (.L 36 0x244655242c55004858004654244a59254259232855004258005684002c2800140c00120c0052270060ac0060a40064c00068cb006ad0006ed4004a9000488c0046500070df004c97004c93004c8f004a84002c54002a5000284400223c001e34001a1c007008000e04004c00 21 36) (.M 0 0 1 254 (.L 393 0x325435006434005434320c352a0c35325619321e1900643c00543400561800541832543d2a0c352a56193254192b54192a1e192b1c1900543c005638321c3d2a1c3d2b603900643c006438006038005438321c3d3260392b5439323c39303c392a3c393222393022392a22393020392a20390064780060780054780064440060440054440060400054403260793040793220793020792a20793220453020452a20453064412a644100608000644000543c3064813028453228413028412a28412a223d1e2039006480006450006050005450006444005444003c40003c38006434001e183246810e20793268513068512a68512a64513230512a64452a5e453230453268413068412a68412a40411e4041324e350f1a1900648c006460006850003050005e44003044006840004040004e34001a18322a8d32288d104681322a61322861306451184651342a51322a512a2a512f4645184645306441342a41322a412a2a411e22392708350d0819001a10002238004e34001e34001e1800223f002844002840005e8c0046800068540064540054540046500046440046402f2a8d11288d232881322a611128612f64552a64553462552f6255344855324855184655324255312c55346251184651324251312c51312a51232a51346241324241312c41322a41312a41302a412a2a41232a411e2a41162a41003c54002a4000649c0068900064900064840062580062540048540046540062502750c93254a1342c91322c91322c8d322c85324a79322c61322a61346459316459234859184859316455306455234855322c55242c55316451306451322c513042410064a8004a780064580048580046580042402854c93466c53260ad3460a93260a9325ea9346291324a91324a8d2f488d326085102485325e81252c79324a61322a61325e59315e59344a59324a59244a59234a59254259325e553148552f2c552a2c55212c551e2c55325e51304251302c512f2c512a2c51212c51212c49325e412f40412a40412140411120390068cc0068c40066c40064bc0062bc0060a8005ea80042580014aa005684006058005e58005458004258003c58002c2800140c00120c0052270060ac0060a40060840060400068c80068c40068c00064c00064bc0068cb006ad0004040006ed4004a90004a8c00488c004680004a60004860004a580048540046500046440070df004c97004c93004c8f006ed4006ad00068cc0068c80068c40066c40064c40068c00064c00064bc0062bc0064ac0060ac0060a8005ea80056a80060a40054a000509c006894006494006490006290005e90004a9000648c005e8c004a8c00488c006484006084005684004a84006080005e80005480004680004280005478004a78004078006460004a60004860004660006258006058005e58005458004858004658004258003c58003058006054005e54005454004654004254003c54003054002c54006050005e50005450004250004050003050002c50002a50002c48003c44003044002844003c40002c40002a4000284000244000224000223c002238002038001e38004e34001e34001c30002c28001c18001a18004e10001810000c1000140c00120c007008000c04000804004c00 13 50) (.L 36 0x244655242c55004858004654244a59254259232855004258005684002c2800140c00120c0052270060ac0060a40064c00068cb006ad0006ed4004a9000488c0046500070df004c97004c93004c8f004a84002c54002a5000284400223c001e34001a14007008000a04004c00 21 36)))))) (.M 0 0 3 253 (.M 0 0 0 253 (.LM 35 0xe04000c04000a04000804001a1c001818001a14001810001e34001c3000223f00203b002844002840002c530042580056840060ac0074c00078e8007af0007ef40080ff008008007c08007afa007aec0076e40072bc005ea80044870014aa002c2800140c004400 1) (.M 0 0 1 253 (.L 588 0x1f3831003e700038301f18711f0c711c82311f1819008230003e30003e184156311f56311f561900567c0056300056182b1c7d411e312b1e312b1c312b1e192b1c1900823c00563c0056380056302b603d30543d2b543d411c3d301c3d2b1c3d4160392b60392b54312a1e312b0c312a0c312b54192a1e1900603c00543c006038301c3d2a1c3d4164393064392a64392b4e39303e393022392a223930203900607c006044005444006040006438004e3830207d305a453020452a20453064412774394122393a22393220392a2039008244007444005a440064400054403028454120453a20452d20454174413274412d74412a74413228413028412a284100749c00569c00645000605000545000744000543c3a649d2b609d3268513068512a68513464512a64513230513268413068412a68413a28412a223d00649c00609c0064600074500068500054440068400064380060384160ad2760ad327e9d307e9d322a613228613a78513064513442513a3051342a51322a512a2a513c20513420512d5e452a5e453a7841347841306441344241342a41322a412a2a41321839301839327e31307e3100527f0060a400609c0068c80082c00068c00064c00068a80068cb006ad0007ed4007ec8007ec0006884007460006854006454005454007850005e440082400078403f66d53f5ec93f5ec1342c853a2a613a28613228613464552a6455324255343255323255342c55324251342c513c2a513a2a512f3045417841324241342c413c2a413a2a41007ecc006acc007ebc00649c006484006864006464005e600068580078540074542f62fd3f78cd3578cd2750c93f78c53c66c53a64a93254a1342c85322c85342c65322c65342a65322a65322c612f2a613a28613228612f28613464593462593c74552f74553c62553462552f62553a42553c32553a3255322c55312c553064513c62513462512f62513a4251322c51312c51312a513064413462413a4241322c41312c41312a410078cc0078c40068c40064a80074840078640074640064580062580062540062500062402d62e93c62cd3c74c53474c5325ea93a2c853c2c653a2c653a2a65322a653a2c613a28613228613c7459317459325e59317455325e55325c553a2c55317451325e51325a513a2c51317441325e41325a413a2c411f20391f20311f1c311c1e190074c40064bc0064b80064b4007458003e40003e38003e30003830001e183c7ad53a78d13f78c94174c93c74c93f68c92d62c93466c53a5ec53f78c13c74c13f68c12750c13274bd3274b93a5eb93274b53a5eb53460a93a5ea93254a13054a1342c850e207d0c207d3c62653a34653234653a2a653a34613234612f2c613a28612f28613c74593464593164593a5e59315e593c34593a34593434593234591832593a5e553132551930552f2c552a2c55212c553a5e51304251302c512f2c512a2c51212c513042411f4241302c412f2c412a2c41212c411f2c413028412f28412d28412a28412128411628414118413c18413a18411f22391120391c1e311c1e190f1a190f18190e1819004258001a1800568400567c002238001e34001e3000223f0060ac0064a80060a80060a400648400607c006468005a44002844002a400028400074c80074c00074bc00748400746800346400346000326000345800325400305400305000304400366b0036670036630082e80078e80078c4003600007af0008400008908007ef4007ef0007ed4007ed0007e9c007e300080ff0097100062b4008008007c0800992f007afa009b30007ef4007ef0007aec0078ec0076e4006acc0068cc0066c40072bc0062bc0060a8005ea800a1370014aa009b30009710008908007ef40082f0007ef0007af0007aec0078ec0082e80078e80076e4007ad40078d40078d00074d0006ad00078cc006acc0068cc0082c80078c80074c80068c80074c40068c40066c40064c40082c00078c00074c00068c00064c00072bc0064bc0062bc0060bc0064b8005eb80064b40062b40060b4005eb40082ac0060ac0060a8005ea80056a80060a40054a0007e9c00749c00569c00509c00748400688400648400608400568400607c00567c00427c008270003e70007868007468006868006468007464006464006264003464007460006460005e60003460003260006258006058005e58005458004258003e58003458003258003058005e54005c54005454004254003254003054002c54006050005e50005a50005450004250003050002c50002a50008244005a44003e44003044002844008240007840007440003e40002c40002a4000284000224000823c00383c00223c008238007438004e38002238002038001e38001e34008230007e30007830007430002030001e30001c30002c28001c18001a1800181800140c008008007c0800a004000c04008400003600 12 31) (.M 0 0 0 251 (.L 583 0x325435006434005434320c352a0c350054340064180054182a0c352a5619321e192b1e192b1c1900643c00563c0056382b603d32543d30543d2b543d301c3d2b1c3d2b60393254192b54192a1e1900603c00543c006038321c3d301c3d2a1c3d3064392a64392b4e39303e393022392a223930203900607c00604400544400604000643c006438004e3830207d305a453020452a2045306441321c3d2774393a22393220392a2039007444005a440064400054403028453a20452d20453274412d74412a74413228413028412a284100749c00569c00645000605000545000744000543c3a649d2b609d3268513068512a68513464512a64513230513268413068412a68413a28412a223d301839300c3130081900649c00609c0064600074500068500054440068400064380060380064180060102760ad327e9d307e9d322a613228613a78513064513442513a3051342a51322a512a2a513c20513420512d5e452a5e453a7841347841306441344241342a41322a412a2a41321839301839327e31307e31320819300819327e11307e1100527f0060a400609c0060100068c80068c00064c00068a80064340068cb006ad0007ed4007ec8007ec0006884007460006854006454005454007850005e440078403f66d53f5ec93f5ec1342c853a2a613a28613228613464552a6455324255343255323255342c55324251342c513c2a513a2a512f3045324241342c413c2a413a2a41324e35007ecc006acc007ebc00649c006484006864006464005e600068580078540074542f62fd3f78cd3578cd2750c93f78c53c66c53a64a93254a1342c85322c85342c65322c65342a65322a65322c612f2a613a28613228612f28613464593462593c74552f74553c62553462552f62553a42553c32553a3255322c55312c553064513c62513462512f62513a4251322c51312c51312a513064413c62413462413a4241322c41312c41312a410078cc0078c40068c40064a8007484007864007464006458006258006254006250006240001e182d62e93c62cd3c74c53474c5325ea93a2c853c2c653a2c653a2a65322a653a2c613a28613228613c7459317459325e59317455325e55325c553a2c55317451325e51325a513a2c51317441325e41325a413a2c411f20390f1a193082110074c40064bc0064b80064b4007458003e40003e38004e34001a180082103c7ad53a78d13f78c93c74c93f68c92d62c93466c53a5ec53f78c13c74c13f68c12750c13274bd3274b93a5eb93274b53a5eb53460a93a5ea93254a13054a1342c850e207d3c62653a34653234653a2a653a34613234612f2c613a28612f28613c74593464593164593a5e59315e593c34593a34593434593234591832593a5e553132551930552f2c552a2c55212c553a5e51304251302c512f2c512a2c51212c513a5e413042411f4241302c412f2c412a2c41212c411f2c413028412f28412d28412a28412128411628411f22391120392708350d0819411a110042580056840060ac0064a80060a80060a400648400607c0064680074c80074c00074bc007484007468004258003458003254002c54003050002c50002a50003044002c40002a40002840002240004e38002238002038001c30001e18001c18008210007e10001a10001810000c10000c040008040078e80078c4000e04000a04007af0001a1c001a14007ef4007ef0007ed4007ed0007e9c002238004e34001e34007e30007e100080ff00223f0062b4005a44002844002a40002840008008007c08007afa007ef4007ef0007aec0078ec0076e4006acc0068cc0066c40072bc0062bc0060a8005ea800346400346000326000305400305000304400366b0036670036630014aa007ef4007ef0007af0007aec0078ec0078e80076e4007ad40078d40078d00074d0006ad00078cc006acc0068cc0078c80074c80068c80074c40068c40066c40064c40082c00078c00074c00068c00064c00072bc0064bc0062bc0060bc0064b8005eb80064b40062b40060b4005eb40060ac0060a8005ea80056a80060a40054a0007e9c00749c00569c00509c00748400688400648400608400568400607c00427c007868007468006868006468007464006464006264003464007460006460005e60003460003260006258006058005e58005458004258003e58003458003258003058005e54005c54005454004254003254003054002c54006050005e50005a50005450004250003050002c50002a50005a44003e44003044002844007840007440003e40002c40002a4000284000224000223c007438004e38002238002038001e38008234004e34001e34007e30001c30002c28001a1c001c18001a18001818001a14008210007e10004e10001810000c1000140c008008007c08000e04000c04000a04000804003600 13 50) (.M 0 0 1 247 (.L 40 0x244655242c55004858004654244a592542592328550042580056840060ac0074c00078e8007af0007ef40080ff008008007c08007afa007aec0076e40072bc005ea8004a9000488c004650004c97004c93004c8f0014aa004a84002c54002a5000284400223c001e34002c28001a1c00140c000e04004c00 21 36) (.M 0 0 1 254 (.L 610 0x325435006434005434320c352a0c350054340064180054182a0c352a5619321e192b1e192b1c1900643c00563c0056382b603d32543d30543d2b543d301c3d2b1c3d2b60393254192b54192a1e1900603c00543c006038321c3d301c3d2a1c3d3064392a64392b54392b4e392a3c393022392a223930203900547800604400544400604000643c006438004e382a2079305a453020452a2045306441321c3d277439325e39305e392f3c393a22392f22393220392a2039005e78007444005e44005a440064400054402f20793028453a20452f20452d20453274412f74412d74412a74413228413028412a284100749c00569c00645000605000545000744000543c3a649d2b609d3268513068512a68513464512a64513230513268413068412a68413a28412a223d1e2039301839300c3130081900649c00609c006460007450006850005444006840003c40006438006038003c38006434006418001e180060102760ad327e9d307e9d0e2079322a613228613a78513064513442513a3051342a51322a512a2a513c20513420512d5e452a5e453a78413478413064413442412a40411e4041342a41322a412a2a412f2841321839301839324e35327e31307e310f1a19320819300819308211327e11307e1100609c0068c80082c00068c00064c00068a80068cb006ad0007ed4007ec8007ec0006884007460006854006454005454007850005e50003050005e44007840004040004e34001a180082103f66d53f5ec93f5ec1342c851046813a2a61322a613a28613464552a6455324255343255323255342c552f4651184651324251342c513c2a513a2a512f4645324241342c413c2a413a2a411e22392708350d0819411a11001a10002238004e34001e34001e1800223f005a44002844002840007ecc006acc007ebc00649c005e8c0064840046800068640064640068580078540074540032540046500046440046402f62fd3f78cd3578cd2750c93f78c53c66c53a64a93254a12f2a8d11288d342c85322c85232881342c65322c65342a65322a65322c613a2a61322a613464593462593c74552f74553c62553462552f62553c48553a48551948552446551946551846553a4255322c55312c553064513c62513462512f62511846513a4251322c51312c51312a51232a513064413c62413462412f62413a4241322c41312c413a2a41322a41312a412a2a41232a411e2a41162a41003c54002a400078cc0078c40068c40064a80078900074900074840064580062580062540048540046540062502d62e93c62cd3c74c53474c5325ea93c2c913a2c913a2c852f6479324a79322c653a2c613a2a61322a613c7459317459325e59184859317455325e55325c552348553a2c55242c55317451325e51325a513a2c51325a413042410074c40064bc0064b80064b4004a780074580048580042403c7ad53a78d13f78c93c74c93f68c92d62c93466c53a5ec53f78c13c74c13f68c12750c13274bd3274b93a5eb93274b53a5eb53460a93a5ea93254a13054a13c62913a4a912f488d342c85102485252c79324a653a4a61324a613a2a613c74593464593164593a5e59315e593c4a593a4a59344a59324a59244a592542593a5e553148552f2c552a2c55212c551e2c553a5e51304251302c512f2c512a2c51212c51212c493040412f40412d40412a40412140411120390042580056840060ac0064a80060a80064940064840074c80074c00074bc0074940074840078e80078c4007af0007ef4007ef0007ed4007ed0007e9c007e30007e100080ff0062b4005e78004040008008007c08007afa007ef4007ef0007aec0078ec0076e4006acc0068cc0066c40072bc0062bc0060a8005ea8004a9000488c004680004a64004a60004860004a58004854004650004644004c97004c93004c8f0014aa007ef4007ef0007af0007aec0078ec0078e80076e4007ad40078d40078d00074d0006ad00078cc006acc0068cc0078c80074c80068c80074c40068c40066c40064c40082c00078c00074c00068c00064c00072bc0064bc0062bc0060bc0064b8005eb80064b40062b40060b4005eb40060ac0060a8005ea80056a80054a0007e9c00749c00569c00509c007894007494006894006494007490006290005e90004a90005e8c00488c007484006884006484006084005684004a84006080005e80005a80005480004680004280005e78005478004a78004078006464004a64004864004664007460006460004a60004860004660006258006058005e58005458004858004258003c58003258003058005e54005c54005454004654004254003c54003254003054002c54006050005e50005a50005450004250004050003050002c50002a50002c48005a44003c44002844007840007440003c40002c40002a4000284000244000224000223c007438004e38002238002038001e38008234004e34001e34007e30001c30002c28001c18001a18001818008210007e10004e10001810000c1000140c008008007c08000c04000804004c00 13 50) (.L 40 0x244655242c55004858004654244a592542592328550042580056840060ac0074c00078e8007af0007ef40080ff008008007c08007afa007aec0076e40072bc005ea8004a9000488c004650004c97004c93004c8f0014aa004a84002c54002a5000284400223c001e34002c28001a1400140c000a04004c00 21 36)))))) (.M 0 0 2 253 (.M 0 0 0 251 (.M 0 0 1 254 (.LM 68 0x74403a60413a28410074500060403a30513052410074600052403a28613a2a512956410074540056403a32552b3e41007464003e403a2a653a2c551f42410074580042403a56593a34593028412b284121284121264100424c00568400567c0060ac0060a40074c00074ac0078e8002840007af0003458003254003050007cf700366b0036670036630060a40056a400527c00427c007468005658002c54006050005650004250002a50003e4c002840002640002038001c3000262400181000120c007c08000804003600 16) (.LM 75 0x74403a60413a28410074500060403a30513052410074600052403a28613a2a512956410074540056403a32552b3e41007464003e403a2a653a2c551f42410074580042403a56593a34593028412b2841212841212641003458003254002c54003050002a5000424c002840002038001c30001818000c0400568400567c000e04000a040060ac0060a4001a1c001a140074c00074ac001e3400223f0078e8002844007af0003050007cf700366b0036670036630060a40056a400527c00427c007468005658006050005650004250003e4c00264000262400120c007c08003600 16)) (.M 0 0 1 253 (.L 697 0x3d6641334041007acc0066800066683d76cd3d32cd3376813322813b2081332081337a693376453b68453b20453320453b1e453b1a453b7a413b68413332413b1c413b18413b7a3d3b683d3b1c3d3b1a3d3b7a393b68393b18393b0e353b0c353b0c313b7a1d3b681d3b0c1d340c1d3b7a19347a193b6819007aec0076d0007680007a68006664007a1c007a183d32ed0d32ed0732ed0632ed3b32d13b32813d3269333269347a65337a65207a653b1e453b323d191a3d197a35190e35197a1d3d681d197a193d6819190819197a11007a6400686400681c0068183d20813d2065342065342045347a41341c3d347a3934781d3d1a1d341a1d340c1d190c1d347819197819341819197811007a40007a3c00683c007a38006838007a3400683400683000781c0078180078100f22f50d22f50e20f5040cf13d68453d684134223d34203934223534203119741d3c641d3c6419007a8000684400684000741c00641c0064183d68813d68453440453440413c1a1d321a1d3a0c1d320c1d190c1d327419197419197411006880006840006838007834006434006830007418007410040ce90d1ed134208120206534784534784119784134783d3c383d3c223d191c3d3478391978393c22353222353218351918353478313278311978313a421932181900688000787000784400684400644400784000783c00683c0078380078340068340078300064300042180e20f10c20f13422813c20713c1e713c74453474453274453c4a453240452540453c64413c4a413c32413c743d34743d19743d3a223d1920393c74353474353274351974353a22353220311920313a1a1d212419006480004a80007444006440004a4000324000743c0074340024180d1ee93220812520813a60453a20453274412574411974413a603d3a383d30383d30223d3a2c19212c19122c19007470006070006044007440002c180d74c90f22c13022713a20713020710f74650d74653250453050453a60413a2c19212c192118191618191218190064a00060a000648000747000504400604000743c00603c007434006434006430004230002c300024303256a13056a13252813020713a1c71301c713a56453056452856453052413a1c41301c413a1c3d301c3d3074391974393a18353218353274312174311974311674312156311656311256310056a00052800056440052400074380060380074300056300c1ce92b3ca12920810c1c592b3c492b3c453a2c45302c452b2c452956413a1c41301c41291c413a56393056392956393a42393042391642392b1c31211c31121c31005678003c44002c440056400056380042380024380c1cad2b42793a42453042452b42452842451e42451642452b3e413a2c41302c412b2c41292c413042392b42391242392b3e39293e39303a392b3a39213a391f2039005084004278006074005674004274007664004244003e40002c40003e382824852522810e207d2124793020752b2075212075211c753d78653b78653d74653c74650e20590c20593a40453040452b40452140453a42413042412b42412942411f4241164241212039212031007acc005674007a640078640074640040640042480040440042400038403a78d13d68cd3c74c93252a13052a13c74953c64951124953a56851d4085293e850e20850c20853a56813042812b4281293c812926812b3e79293e792b3e752120753d78693d74693c74693d64693c64693364693332693b72653c64653362653d2c653c2c653a2c652028652020653d74593c74593d56593c56593a56593a42593042592b42593c26593a265929265920424d16424d2b4249254249212c492126492126452020453042412b42412942411f42413040412b40412140411c40412926412126411f26413d18413c18413b18413a184119223d293a391f3a391620391220393d18393c18393b18393a18391922353c7a313a7a311620311220313c08193a08193c7a113a7a11003a38002c18004a8000428000407400407000406400425800424c00404000423000448700448300569400568400567c0044000064ac0060ac0064a40060a40064940060840064680062640084000089080074c80072c40074c00074ac0074940074840074680072640097100078e80076e40078c800992f009b30007af0007aec007ae8007ad0007a58007a40007a38007a30007a18007a1000a137007cf7009b30009710008908007af0007aec0078ec007ae80078e80076e4007ad00078d00076d00074d00076cc0068cc007ac80078c80074c80068c80066c80072c40066c40074c00064c0007aac0078ac0074ac0064ac0060ac0064a40060a40056a40056a00052a0007894007494006494005694007484006084005684005284005084004a84006080005680005280004a8000428000567c00527c00427c005278005078004278004078003e78005274004274004074003e74004070007a68007868007468006668006468007664007464007264006664006464006264004064003464006058005658005258004258003258002c54004050003250002a5000784c00744c00524c00424c003e4c002c4c005048003c48002c48002648005044004044003c44003844003244002c44002644002444007a40007840007640007440005240003e40003a40003840003240002c4000284000264000244000224000383c00323c00223c007a38007838007638007438003a38003838003238002c38002438002038001e38003234002234001e34007a30007830007630007430003230002c30002430002030001c30001a30002624001a1c007a18007818007618007418001a18001818000e18007a10007810007410000c1000120c007c0800a004000e04000c04000804008400004400 16 61) (.M 0 0 0 253 (.M 0 0 1 247 (.L 484 0x3d6665006664007acc0066643d20cd337a65334041006680007a643322813d1c65337645006680007644006644007a40007a380e20f53322813b72453372453928453d6841191e3900725000684000323c39225134404119623d00688000724400684000623c342281392251347845396245315e453948452f2845347841315e3d2f283d31223d191c3d197839006880005e50007844006844006244004844007840005e3c0078380e20f13422810e1e652f22513c74453474453c64453c4a453c32453b32453132452432453a28453c64413c4a413c32413222412522411922412f2c3d2f223d19223d007450006444005e44004a44003244006440002c3c3a22513274452574451974452454453150452f50452a284532744125744119743d16603d31503d2f503d30283d281a3d1974392860353028350062a0005ea000605000545000744400744000743c00603c0074380060340f22e90e20e93160a12f60a13a22513022512f22512a22513a60452f54453a604130223d3022350060a000644400604400544400504400604000503c0050340f22c10d22c13056a10f22a10d22a12856453252453052452a3c452b28453052410056a00054780056500052440052402b3ca12a56793a22513022512b22513a56453056452956453a5641305641295641005678005644003c440056402b42792842452542451e42452b3e453a2c45392c45302c452b2c45292c452128452424452b3e413a2c41302c412b2c41292c41005084004278007664004250004848003e44002c44003e40002c402824852124793d78653b78653d74653c74650f22593a22513022512b22512122512442493a42453042452b42452942451f42451642453a42413042412b42412942411f4241164241007acc0056900078640074640072580042480042440042400040403a78d13976cd3d68cd3052a13c64952b42913a5685293e852b3e793b72653c64653362653c2c653a2c653c74593c56593a56593956593a42593042592b42591028593c26593a26592926593a56513042512b4251212c513a22513022512b225116424d244249212c492126493a56453042452b42452942452542451f42453040452f40452b40452a40452140451928451628452926452126451f26453042412b42412942411f42413040412b40412140412926412126411f26412022413c18413a184119283d16283d3c18393a18393c7a313a7a3100425800424c00569400568400567c0054780060ac005ea80064a40060a40062a0005ea0006494006084006264005e580074c80072c40074c00072bc0074ac0072ac0074940074840072640072580074500072500078e80076e40078c8007af0007aec007ae8007ad0004884004280007a64004258004250004044007a40002840007a38007a30007cf7004487004483007af0007aec0078ec007ae80078e80076e4007ad00078d00074d00076cc0072cc0068cc0078c80074c80068c80072c40066c40074c00064c00062c00072bc0062bc0060bc0078ac0074ac0072ac0060ac005ea80056a80064a40060a40056a40062a0005ea00056a00052a0007494006494005694007290005690005490007484006084005684005284005084004a84004884006080005e8000568000548000428000567c00527c00427c005478005078004278003e78007664007464007264006664006464006264004864003260007258006058005e58005658005258004258003258002c54006050005e50005650005450004250003250003050002c50002a5000784c00744c00524c00424c003e4c002c4c005048004848003c48002c48002648005244005044004044003e44003c44003244002c44002844002644002444007a40007840007440005240003e40002c4000284000264000224000323c002c3c00283c00223c007a38007838007438003238002038001e38002834002234001e34007a30007830007430002030001c30002624001a1c00120c007c08000e04004400 25 61) (.M 0 0 1 254 (.L 529 0x3d6641334041007acc0066800066683d76cd3d32cd3376813322813b2081332081337a693376453b68453b20453320453b1e453b1a453b7a413b68413332413b1c413b18413b7a3d3b683d3b1c3d3b1a3d3b7a393b68393b18393b7a353b68353b18353b7a313b6831007aec0076d0007680007a680066643d32ed0d32ed3b32d13b32813d3269333269347a65337a65207a653b1e453b323d191a3d197a35007a640068643d20813d2065342065342045347a41341c3d347a39341835347a31007a40007a3c00683c007a38006838007a34006834007a300068300f22f50d22f50e20f50c20f53d68453d684134223d342039342235342031007a800068440068403d68813d68453440453440410068800068400068380068300d1ed134208120206534784534784119784134783d3c383d3c223d191c3d34783919783919183534783119783100688000787000784400684400784000783c00683c0078380068340078300e20f10c20f13422813c20713c1e713c74453474453c4a452540453c64413c4a413c32413c743d34743d19743d3a223d1920393474351974353a2235192031004a80007444006440004a4000324000743c0074340d1ee92520813a60453a20453274412574411974413a603d3a383d30383d30223d0074700060700060440074400f22c13022713a20713020710f74650d74653050453a60410060a000747000504400604000743c00603c0074343056a13020713a1c71301c713a56453056452856453052413a1c41301c413a1c3d301c3d3074391974393a18351974310056a00056440052400074380060380074300c1ce92b3ca12b3c453a2c45302c452b2c452956413a1c41301c41291c413a56393056392956393a4239304239005678003c44002c440056400056380042382b42793a42453042452b42452842451e42451642452b3e413a2c41302c412b2c41292c413042392b42392b3e39293e39303a392b3a39213a391f2039005084004278006074005674004274007664004244003e40002c40003e382824852522810e207d2124793020752b2075212075211c753d78653b78653d74653c74653a40453040452b40452140453a42413042412b42412942411f4241164241212039007acc005674007a640078640074640040640042480040440042400038403a78d13d68cd3052a13c74953c64951124953a56851d4085293e850e20853a56813042812b42812b3e792b3e752120753d78693d74693c74693d64693c64693364693332693b72653c64653362653d2c653c2c653a2c652028652020653d74593c74593d56593c56593a56593a42593042592b42593c26593a265929265916424d254249212c492126492126452020453042412b42412942411f42413040412b40412140411c40412926412126411f26413c18413a184119223d293a391f3a393c18393a18391922353c7a313a7a3100425800424c00569400568400567c0060ac0060a40064940060840064680062640074c80072c40074c00074ac0074940074840074680072640078e80076e40078c8003a38007af0007aec007ae8007ad0004a80004280004074004070004064007a58004258007a40004040007a38007a30007cf7004487004483007af0007aec0078ec007ae80078e80076e4007ad00078d00076d00074d00076cc0068cc007ac80078c80074c80068c80066c80072c40066c40074c00064c0007aac0078ac0074ac0060ac0060a40056a40056a00052a0007894007494006494005694007484006084005684005284005084004a84006080005680004a8000428000567c00527c00427c005078004278003e78005274004274004074003e74004070007a68007868007468006668006468007664007464007264006664006464006264004064003464006058005658005258004258003258002c54004050003250002a5000784c00744c00524c00424c003e4c002c4c005048003c48002c48002648005044004044003c44003844003244002c44002644002444007a40007840007640007440005240003e40003a40003840003240002c4000284000264000224000383c00323c00223c007a38007838007638007438003a38003838003238002038001e38003234002234001e34007a30007830007630007430003230002030001c30001a3000262400181000120c007c08000804004400 16 61) (.L 484 0x3d6665006664007acc0066643d20cd337a65334041006680007a643322813d1c65337645006680007644006644007a40007a380e20f53322813b72453372453928453d6841191e3900725000684000323c39225134404119623d00688000724400684000623c342281392251347845396245315e453948452f2845347841315e3d2f283d31223d191c3d197839006880005e50007844006844006244004844007840005e3c0078380e20f13422810e1e652f22513c74453474453c64453c4a453c32453b32453132452432453a28453c64413c4a413c32413222412522411922412f2c3d2f223d19223d007450006444005e44004a44003244006440002c3c3a22513274452574451974452454453150452f50452a284532744125744119743d16603d31503d2f503d30283d281a3d1974392860353028350062a0005ea000605000545000744400744000743c00603c0074380060340f22e90e20e93160a12f60a13a22513022512f22512a22513a60452f54453a604130223d3022350060a000644400604400544400504400604000503c0050340f22c10d22c13056a10f22a10d22a12856453252453052452a3c452b28453052410056a00054780056500052440052402b3ca12a56793a22513022512b22513a56453056452956453a5641305641295641005678005644003c440056402b42792842452542451e42452b3e453a2c45392c45302c452b2c45292c452128452424452b3e413a2c41302c412b2c41292c41005084004278007664004250004848003e44002c44003e40002c402824852124793d78653b78653d74653c74650f22593a22513022512b22512122512442493a42453042452b42452942451f42451642453a42413042412b42412942411f4241164241007acc0056900078640074640072580042480042440042400040403a78d13976cd3d68cd3052a13c64952b42913a5685293e852b3e793b72653c64653362653c2c653a2c653c74593c56593a56593956593a42593042592b42591028593c26593a26592926593a56513042512b4251212c513a22513022512b225116424d244249212c492126493a56453042452b42452942452542451f42453040452f40452b40452a40452140451928451628452926452126451f26453042412b42412942411f42413040412b40412140412926412126411f26412022413c18413a184119283d16283d3c18393a18393c7a313a7a3100425800424c00569400568400567c0054780060ac005ea80064a40060a40062a0005ea0006494006084006264005e580074c80072c40074c00072bc0074ac0072ac0074940074840072640072580074500072500078e80076e40078c8007af0007aec007ae8007ad0004884004280007a64004258004250004044007a40002840007a38007a30007cf7004487004483007af0007aec0078ec007ae80078e80076e4007ad00078d00074d00076cc0072cc0068cc0078c80074c80068c80072c40066c40074c00064c00062c00072bc0062bc0060bc0078ac0074ac0072ac0060ac005ea80056a80064a40060a40056a40062a0005ea00056a00052a0007494006494005694007290005690005490007484006084005684005284005084004a84004884006080005e8000568000548000428000567c00527c00427c005478005078004278003e78007664007464007264006664006464006264004864003260007258006058005e58005658005258004258003258002c54006050005e50005650005450004250003250003050002c50002a5000784c00744c00524c00424c003e4c002c4c005048004848003c48002c48002648005244005044004044003e44003c44003244002c44002844002644002444007a40007840007440005240003e40002c4000284000264000224000323c002c3c00283c00223c007a38007838007438003238002038001e38002834002234001e34007a30007830007430002030001c30002624001a1400120c007c08000a04004400 25 61))) (.M 0 0 1 247 (.L 124 0x312445006248006244316449317245006448007244322049392845327841122a41007250007840002a403976513c64411548413222412422410076500064440048443b2a51325245322c45312c45242c45007654005244002c443b4a55252c55295645164245004a580042580056443248592548592148591548492b3e45242445006258004858004854004848003e44312a59242a59314655244655244a491f4245004654004a480042443b649512269531488d244a853b485523285525424d324a49252c492b404521404521264500424c00568400567c0060ac0064a40074c80074c00078e80076e40078c80076c8004044007af0007aec004a9000488c004680004a58004854004650007cf7004c97004c93004c8f0072c40064c40064c00060a40056a4006494007690006490006290004a8400568000428000527c00427c002c54002a50003e4c002c4800264800284400264400244400224000223c001e34002624001a1c00120c007c08000e04004c00 17 49) (.M 0 0 1 254 (.LM 125 0x30401076613b7a41007aec3d32ed007a643d2065007a403d68410068403440410068803478810078803c4a813c2081347841004a800078402574813c64410074800064400032403a20813274411974410074403a60410060403052410052403b72612956410076640076600072600056403b78653b78613c32613b2a61392a613b72552b3e41007864007464007254003e403d2c653c2c653a2c653d74593c74593974553a2c551f42410074580042403c64953a56813c64653a56593a4a593948553040412b404121404121264100424c00568400567c0060ac0060a40074c80074c00074ac0078e80076e40078c8004040007af0007aec007ad0004680004a58004854007cf7004c97004c93004c8f0078ec007ae80074e40078d00068c80064c00060a40056a400749400649400729000608000568000428000527c00427c006464003260005658003258003054002c54002a50003e4c002840002640002038001c3000262400181000120c007c08000804004c00 16) (.L 124 0x312445006248006244316449317245006448007244322049392845327841122a41007250007840002a403976513c64411548413222412422410076500064440048443b2a51325245322c45312c45242c45007654005244002c443b4a55252c55295645164245004a580042580056443248592548592148591548492b3e45242445006258004858004854004848003e44312a59242a59314655244655244a491f4245004654004a480042443b649512269531488d244a853b485523285525424d324a49252c492b404521404521264500424c00568400567c0060ac0064a40074c80074c00078e80076e40078c80076c8004044007af0007aec004a9000488c004680004a58004854004650007cf7004c97004c93004c8f0072c40064c40064c00060a40056a4006494007690006490006290004a8400568000428000527c00427c002c54002a50003e4c002c4800264800284400264400244400224000223c001e34002624001a1400120c007c08000a04004c00 17 49)))))) (.M 0 0 0 251 (.M 0 0 1 254 (.LM 69 0x74403a60413a28410074500060403a30513052410074600052403a28613a2a512956410074540056403a32552b3e41007464003e403a2a653a2c551f42410074580042403a56593a34593028412b284121284121264100424c00568400567c0060ac0060a40074c00074ac0078e8007af0002840007ef40034580032540030500080ff00366b0036670036630060a40056a400527c00427c007468005658002c54006050005650004250002a50003e4c002840002640002038001c3000262400181000120c008008000804003600 16) (.LM 76 0x74403a60413a28410074500060403a30513052410074600052403a28613a2a512956410074540056403a32552b3e41007464003e403a2a653a2c551f42410074580042403a56593a34593028412b284121284121264100424c00568400567c003458003254002c54003050002a50002840002038001c30001818000c040060ac0060a4000e04000a040074c00074ac001a1c001a140078e8001e3400223f007af0002844007ef40030500080ff00366b0036670036630060a40056a400527c00427c007468005658006050005650004250003e4c00264000262400120c008008003600 16)) (.M 0 0 1 253 (.L 88 0x3f6a41007e40006a403f58413540412c4041006a800058803520812c2081357a412c7a41007a403d68410068403440410068803420813478410078403c64410064403274410074403a6041006040301c410060383056390056382b3e392b3a39005674003e380e207d2b20752b42411f42410042403f6ab121404121264100424c003a3800568400567c0040740040400044830060ac0044000074c80074c00084000089080078e80078c8009710007af0007ad000992f009b30007ef4007ed400a1370080ff007ad40078d0006ad00068c80064c0007ab0006ab00060a400428000527c00427c003e4c003a40002640002038001c3000262400181800120c00800800a004000c04 16 63) (.M 0 0 0 253 (.M 0 0 1 247 (.L 90 0x3f6a41007e40006a403f58413540412c4041006a800058803522812c2281357a452c7a45357a41007a44007a403d68453d68410068440068403440453440410068803422813478453478410078440078403c64453c64413222410064443274450074443a60450060443052450052442956450056442b3e45003e441f42450042443f6ab13040452b404521404521264520224100424c00568400567c0060ac0060a40074c80074c00078e80078c8007af0007ad0007ef4007ed40040440080ff004483007ad40078d0006ad00068c80064c0007ab0006ab00060a40056a400608000568000428000527c00427c003e4c00264400224000223c001e34002624001a1c00120c008008000e04004400 16 63) (.M 0 0 1 254 (.L 81 0x3f6a41007e40006a403f58413540412c4041006a800058803520812c2081357a412c7a41007a403d68410068403440410068803420813478410078403c64410064403274410074403a6041006040301c410060383056390056382b3e392b3a39005674003e380e207d2b20752b42411f42410042403f6ab121404121264100424c00568400567c0060ac0074c80074c00078e80078c8007af0007ad0003a38007ef4007ed40040740040400080ff004483007ad40078d0006ad00068c80064c0007ab0006ab00060a400428000527c00427c003e4c003a40002640002038001c3000262400181000120c008008000804004400 16 63) (.L 90 0x3f6a41007e40006a403f58413540412c4041006a800058803522812c2281357a452c7a45357a41007a44007a403d68453d68410068440068403440453440410068803422813478453478410078440078403c64453c64413222410064443274450074443a60450060443052450052442956450056442b3e45003e441f42450042443f6ab13040452b404521404521264520224100424c00568400567c0060ac0060a40074c80074c00078e80078c8007af0007ad0007ef4007ed40040440080ff004483007ad40078d0006ad00068c80064c0007ab0006ab00060a40056a400608000568000428000527c00427c003e4c00264400224000223c001e34002624001a1400120c008008000a04004400 16 63))) (.M 0 0 1 247 (.L 132 0x3d6a55007a54006a543d78553d6855345c553520553576410068b80078540076403422b93c20553478453b2a41007844007840002a403c64453c6441154841322241242241006444004844325245322c45242c45007654005244002c443b4a55252c55295645164245004a580042580056443248592548592148592b3e45242445004858004848005c44003e44242a59244655244a491f42452e28450076d4004654005c50004a480042443b7ed53b78953c6495122695244a853b48552328552e465125424d252c492e40452b404521404521264500424c00568400567c0060ac0064a40074c80074c00078e80078c8007af0007ad0004044007ef4007ed4004a9000488c004680004a580048540046500080ff004c97004c93004c8f007eec0078ec007ad40078d0006ad00068c80064c00060a40056a4006494007690006490005c8c004a84005c8000568000428000527c00427c005c54002c54002a50003e4c002c4800264800284400264400244400224000223c001e34002624001a1c00120c008008000e04004c00 21 61) (.M 0 0 1 254 (.LM 140 0x30401076611072613b7a41397a410072600076e4007aec007ae43d32ed3d2ce5007a64007a583d20653d1c59007a40007a380e20f53d6841006840344041006880347881007880002c383c4a813c2081347841166439004a800078400064382574813c64413220390074800064400032403a20813274411974410074403a60410060403052410052402956410076640076600056403b78653b78613c32613b2a61392a613b72552b3e41007864007464007258007254003e403d2c653c2c653a2c653d74593c74593974593974553a2c551f42410074580042403c64953a56813c64653a56593a4a59324a593948553040412b404121404121264100424c00568400567c0060ac0060a40064940074c80074c00074ac0078e80078c8007af0007ad0004040007ef4004680004a580048540080ff004c97004c93004c8f0078ec007ae80076e40074e40078d00068c80064c00060a40056a400749400729000608000568000428000527c00427c006464003260005658003258003054002c54002a50003e4c002840002640002038001c3000262400181000120c008008000804004c00 16) (.L 132 0x3d6a55007a54006a543d78553d6855345c553520553576410068b80078540076403422b93c20553478453b2a41007844007840002a403c64453c6441154841322241242241006444004844325245322c45242c45007654005244002c443b4a55252c55295645164245004a580042580056443248592548592148592b3e45242445004858004848005c44003e44242a59244655244a491f42452e28450076d4004654005c50004a480042443b7ed53b78953c6495122695244a853b48552328552e465125424d252c492e40452b404521404521264500424c00568400567c0060ac0064a40074c80074c00078e80078c8007af0007ad0004044007ef4007ed4004a9000488c004680004a580048540046500080ff004c97004c93004c8f007eec0078ec007ad40078d0006ad00068c80064c00060a40056a4006494007690006490005c8c004a84005c8000568000428000527c00427c005c54002c54002a50003e4c002c4800264800284400264400244400224000223c001e34002624001a1400120c008008000a04004c00 21 61)))))))))))))
private lemma ok_G22_L1_R2 : ckA 12 1024 1 5 9 91 Q_G22_L1_R2 T_G22_L1_R2 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e ha hc he4 hen hem full x y x' y' hxy hxy'
  subst hc; subst he4
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 4, a + 4 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 4 - 1, a + 4 - 1 + 1, a + 4 + 4 - 1, a + 4 + 4 - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 4, a + 4 + 4}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  rcases ha with rfl | ⟨rfl, hq⟩
  · rcases (show 0 + 4 + 4 = n - 2 ∨ 0 + 4 + 4 = n - 3 ∨ 0 + 4 + 4 ≤ n - 4 by omega) with hr | hr | hr
    · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8])
        rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (C := 4) (E := 8) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G22_L0_R0
    · have Y := lay_of (n := n) (Z := 10) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (C := 4) (E := 8) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G22_L0_R1
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (C := 4) (E := 8) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G22_L0_R2
  · rcases (show 1 + 4 + 4 = n - 2 ∨ 1 + 4 + 4 ≤ n - 4 by omega) with hr | hr
    · have Y := lay_of (n := n) (Z := 10) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
        rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 5) (E := 9) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G22_L1_R0
    · have Y := lay_of (n := n) (Z := 12) (f := 1024) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 5) (E := 9) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G22_L1_R2
