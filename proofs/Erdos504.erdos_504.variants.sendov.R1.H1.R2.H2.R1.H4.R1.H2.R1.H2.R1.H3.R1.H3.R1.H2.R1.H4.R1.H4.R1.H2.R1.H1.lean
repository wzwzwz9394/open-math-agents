import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
The opposite pairs (a, a + 4) and (a + 3, a + 7) cannot coexist when e = a + 8,
e < n - 1 and only the class (true, a, a + 4, e) is empty, for the end positions of this leaf. Contracted
layouts, each refuted by a kernel-checked propagation certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1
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

def Q_G22_L1_R1 : ℕ := 0x6981a851985179519651a84198417941784169416841954185413981395138513941a6219621a521952185217521652129414621452135211981a51185117511651119411841461136113511a211621152110951085108410621052105110211a950a850985079507850a65096508650a940a840984079406940684095408540398039503850394038403540a62096207620a520952085207520652029402840462045203520a610961086107610a5108510751065101940184046104510361035108210621052103210095008500940084006200520061005100842084305120513
def T_G22_L1_R1 : Tr := (.M 0 0 0 254 (.LM 16 0xe04000c04000a04000804001c1c001a18001c14001a10002238002034002647002443002c4c002c4800325b003200 1) (.M 0 0 3 247 (.LM 17 0x8008007e08007008006e080080f8007ef8007cf4007ae80070d8006ed8006cd4006ad00074c80068c80064bc0016be00160c 2) (.M 0 0 2 253 (.M 0 0 1 253 (.M 0 0 0 251 (.LM 84 0x74483a64493a2c490074580064483a3459325a49007468005a483a2c693a2e592d5e4900745c005e483a365d2f444900746c0044483a2e6d3a305d224c49007460004c483a5e613a3861322c492f2c49262c49262a490074c80074bc0064b4005eb4005e88005a88004c54004454002a2400120c005e9800140c005c2b0064bc0062b80074c80072c4007ae80078e4002c48007cf4007cf000386000365c00345800d60c00386f00386b00d7a800d5a000d19800cd9000c98400c36c00b74800a518007ef8004c88007470003a70005e6000305c006458005e58004c58002e58002c48002a48002440002034001a18008c08007e08000c04003a00 18) (.LM 991 0x8c20468621466a21461e21431421351221460c21460421081219090419097c09081209008cd4008c3c00483c008628007c24006a24004820008c18001208000c084630d5460461247c3d46303d46043d4304293e30253530253e0425350425247c213e042124042146301946141909061906140d187c090f62090f5c090f30090a3009093009083009061409007c90008c60007c60006a60003018001418001018006208005c080048080030080014083e6a913e1a61351a61460461467e3d467c3d3f7c3d246a3d357c353e28210a3019093019083019181a190f7e090f7c091874090a7409316e092e6e09186e090a6e09246a09181a09008d0c006ec4006eb8006a90006e60007c50007e3c007c3c006a3c007c34006a34003034006e28007c20008608007408001a0800120846050d0d20f9374ac5024ac5374ab9024ab9377e953f7c95377c95376a95375295357a91377e613f4a613e4a61354a610d4a613e4a513e3c513e6a41353c4135244146523d3f4a3d3e4a3d354a3d35483d35423d3f3c3d3e3c3d257c35352435022435377e293f4a293e04253504253e4a21257e09317c092e7c09257c09126a093152092e52092552090f5209434c093a4c09094c09007cc4007cb8008ca4006ea4007e94007c94006a94007a90006a84007e78007c78006a78004850006a48006a40008c3c00483c006a34005208004c08001e082905190f05191e3efd1e3ef9247cd5214ad51e3ed53e48c5374ab93e48b93748b9376ca53648a5357c95376c953f48953e48953748953648953d68913d52913f6a7d3e6a7d35467d245251357a49354649357a4124523d357a352520351820352452212652090f52093148092e4809294809254809007e90007c90006e90006c90006890005290006a8c003c50007a48007a40004a40003040003c3c007a340048080014080d20f52450d5357aa13546a10d20953f74913e74913774913674913474912974913d5091357a8d0d20611e52511e4a513d68493d36493d20493d6841256841186841253c412524411824411e523d1e4a3d2524351824350a8c09247409007aa0006aa0007a90007490006890007a8c006a7c006a78005278004a78006848004a48003648003048006840008c283d74a13574a13564a13d46a13d74913574913a50913450913a46913546913d3e91353e91343e913d688d3d528d3a508d343e8d357a7d347a7d357a79297a792968792568793474492574491b7449187449347441257441187441343c412574351874354630290074a00068a00064a0007a8c006a8c00688c00528c007a7c007a78006878008c6000744800744000743418a5191e3ef50d20e91e3ea53a46a13446a13246a13d748d35748d34748d29748d3d687d29687d343e79293e793a6449345249343e49293e493a20493a644100748c00688c00648c00687c00527c00687800a4600064480064403a3e8d343e8d323e8d34747d32747d29747d347479297479257479524a61325a49325a41323c412d244100a49400747c007478006478005a48005a4025b7491e3ee91024b53f76953a647d323e793f76613a5e49325e492d5e493f762900b69400769400647c007660005e480076285b72953b5295325a7d325a792d3e793d746d3b52612f44492d44412224413b522900b6e40076a4007294005a7c005a78007a6c00746c0044480044405b66e51e3eb53b4ca53b4aa53a46a13e74953974953b4c953a4a913a4a8d1024893a5e7d325e7d2d5e7d3a4a7d3d306d3a306d3e74613d74613b4c613a4c49324c492f4c492d4c49224c493a4a493b1629431029292821431221007ed400b6cc007698007494005e7c007460005250004850004c4800523c00762c00742800862400862039a36d33a36d39a16d339b6d5ba3415bb33508070d3f7ce95178e55b02e5316cdd3e6add3a64dd3f04dd3e04dd3a04dd3a7cd93f7cd53a7ad53f6cd5376cd54604d53d74d1517acd3d68cd376cc93d74a53d68a53b54a5314aa52e4aa5142aa50f2aa53d68a13452a13a4ca1324ca13b74993a5e993b54990254992852992d44993e74953b74953f6c953668953568953a5e953a52953652953552953452951e3e953a5e912950913a5e8d29508d356885355285345285294a8532467d2f467d25467d2f447d3d3c7d3a3c7d2d3c7d3d7c793a7c792d44792d4079224079253e79223e79203e793d686d3a526d34526d3e74613d74613b74613f6c613668613568613a5e613d52613a5261365261355261345261294a61294c55294a55294a51244a512930511e26511e20511e404d1e204d3246492f46492646492546492d2a49262a49222a493d1a493a1a492d40412240411824411424411324413e1a413d1a413a1a41294a3d244a3d29303d1e1a3d3d7c353a7c351824353b742d3b542d2a4c2d3b74293f6c293668293a5229365229345229294a292930293a1629430029356425355a25325a25262a25351025430625356821355221345221294a21244a212930210a02193a7c09357c092a6e09121a095ba4050a1601003028003024003020003018004a60004c54004a54004a50004a3c004a34004c2c004a28004c24004a20005ea4005e98005c94005e8800742c00140c001404001600005e2f005c2b008d0c006cc40064bc0062b80064b4006ea80068a400869800649800629400407800404000862800642400860c006e0800860000910c007ed8006ed8007cd4006cd4007ad00074d0006cd0006ad00072cc0074c8006ac80068c80072c40074bc006ab40064b4005eb40074a4007498007294005a8800488400468000487c00467c005a5400445400464800742c002a2400160c00120c00100c00ab20007ae80078e40052a000529400509000508c00526c00526000de0c00a40400ad570052a300dfb800ddb400dbb000d99400cb8800c57000b76400b35800b94800b74400a54400b74000a34000b33400a134009b30009924009310007cf4007cf0007ce800b6e40054a4005498007c94007c78007c60007c3400d60c001a0800a404008800005400004e0000b96f00b96700dfb800ddb400dbb000d7a800d5a000d19800d99400cd9000cb8800c98400c57000bb7000c36c00b76400b35800b94800b74800b74400a54400b74000a34000b33400a134009b3000992400ab2000a51800931000910c008d0c008cfc008cf8007ef800a2f4007cf400a2f0007cf0007eec007ee8007ce8007ae80076e800b6e400a2e400a0e40078e40074e4007edc007cdc0074dc007ed8007cd80074d8006ed8007cd4007ad40074d4006ed4006cd4007ad00074d0006cd0006ad0009acc0072cc0068cc0074c8006ec8006cc8006ac80068c80072c4006ec4006cc40074bc0064bc0062b8006ab40064b4005eb40076a8006ea8007aa40076a40074a4006ca4006aa40068a40062a4005ea4005ca40054a40074a00068a00064a00052a0008698007498006498005e98005a98005498005298005098004e98007294006294005e94005c94005294004c94006290005e90005c90005290005090004a9000648c005e8c00528c00508c004c8c004a8c00488c005e88005a88004c88004a84004884005a80004680004480007e7c007c7c007a7c00747c005a7c00527c004a7c00487c00467c00447c00407c007e78007c78007a78007478005278004a78004478004078003e7800746c00686c00526c005e60004c60004a6000366000305c002e58005a54004c54004a54004454004a50004850003c50003050002a5000404c003c4c00284c007a48007448005a48004448003e48003648003048002c48002a48002848002648007c40007a40007440003c4000304000284000264000244000623c005c3c004a3c00483c00423c003c3c00303c002a3c007c34007a34007434003c34003034002434002034001e3400742c004c2c008628004a28003028001628007c24006a24006424005a24004c24003024002a24004a20004820003020002820001e20001420001220008c18001a1800141800101800de0c00d60c00160c00140c00120c00100c008c08008608007e08007c08007408006e08002408001a08000c0800ba0400b60400a404007204000c04008800008600005400004e00 8)) (.M 0 0 0 251 (.LM 91 0x74483a64493a2c490074580064483a3459325a49007468005a483a2c693a2e592d5e4900745c005e483a365d2f444900746c0044483a2e6d3a305d224c49007460004c483a5e613a3861322c492f2c49262c49262a490074c80074bc0064b4005eb4005e88005a8800386000365c00305c003458002e58004c54004454002c48002440002034002a24001a1000120c000804005e9800140c000e04000a04005c2b0064bc0062b8001c1c001c140074c80072c4002238002647007ae80078e4002c4c007cf4007cf000345800d60c00386f00386b00d7a800d5a000d19800cd9000c98400c36c00b74800a518007ef8004c88007470003a70005e60006458005e58004c58002a48008c08007e08003a00 18) (.M 0 0 0 253 (.M 0 0 1 254 (.L 759 0x3e605d304a5d006094007c5c303095302e953e7a5d3e6a5d30565d35485d006a90006060007a5c00565c256cc13522913520913056613d525d29485d35225d3d085d35085d2b085d29085d357a453d40453d2645357a41357a11297a11177211296811294811242e11006c94005290007a80005660007a4c007a44006a44007a40007a10007210006810002e101024f50424f5256ad93056952922913d24813d22812b08612b085d3d744d3d524d29464d3d68493d52493d74453574453a2645242241174a11393011342411292411006a9400569400528c00744c006848005248004844004840004a100030103548952b089529248d2b08612b1a5d041a5d3a644d3a244d347449297449242e45242e41174a35175c11184c11251a11006a9000644c007448002e44002e40004a34005c10004c102468d50468a52b20952b08612b205d041a5d32584d3a6449297445174a45174a41174a352530352520352e2011252011261a11181a110064b000689000584c006448007444004a44005c40004a40004c34003034006810041ab9325eb13446912b20612c5e4d2c2e4d3a224d32224d2c224d325a493a20493220493a5e45325e452c5e452540453a30452530453a20453220453274411874412e4a412e4241253e412e3041253041267435187435265e35185e352e4235263c35210835347411297411267411187411265e11215e11185e11005eb000688c005c84004a80004a7c004c78005e4c002e4c005a48005e44003044007440006440003040007434005e34007410005e100d20e90420e92f42b12b24952b2095345a8d2e5e8525248125208125247d25207d262079261a792b20610d206104206111265d2b245d10245d0d245d04245d174a4d2f424d3a304d32304d2f304d2d5e49174a493a20493220492d20493a4c45324c452f4c45184c452f42452c42452526452126453a5e41325e412d5e413a4c41324c41184c412524412124412524352124352f20352620352120352524112124112f2011262011212011005a8c005e84004a4c00424c00304c005e48004a48004248004c44004244005e40004c400042400042340042100d20bd0420bd1126952b24951024950d2495042495041a952d408d2f4c850d20850420852d5e8125268125247d3a4c4d324c4d2f4c4d2c4c4d214c4d184c4d25284d214c492f44493a30493230492f30492d30492528493a4c452f4c45214c45184c453a40453240452f40452c4045264045214045262645324c412f4c41214c412f44412d4441323e412f3e41263e41222441251e35005898004c84007480006480005e80004c8000647c005e7c004c7c004a50004c4c004448003048004044004440004040004a3c2c289929268d1024892628853a24813224812f248126248132247d2f247d26247d26207d262479261a792b24611024610d2461042461254c513a464d32464d2f464d2c464d26464d25464d21464d3a4c49324c492f4c492d4c49224c49184c49202045262441202441254c3d262435262411005e7c00726000725c004c5000464c004c48004048004c3c3a7ad5325ab13d74a53d68a51328a51128a53a5e992d44991f40991e40990f28991126991024990d24990424992b40951f40953a5e8d324c8d2f4c8d2c428d2d408d2d2a8d234a852f44852646812546812f44812d44812626812f447d26247d2624793a5e61395e61305e613a4c61324c61304c612f4c612b2c613a2a612d2a612b2061395e5d2f4c5d394a5d2e4a5d2c4a5d244a5d26305d2b2c5d2b205d2b46592b2059234c55184c55234a55294c51263051262a51262a4d23244d324c492f4c492d4c49224c49214a493246492f46492646492546492046491e3e492d2a49262a49222a493a08492426451826451726451426452d3e412b3e41223e41213e412b3c411f3c411824411724411624413d08413a084126303d1824351724353a08353d7c113a7c11182411172411121a11005ea4003010002e10007cd4006cd4007ad0006ad00074c80068c80074bc0072bc0060bc0068b40064b4005eb4005e88005a88004c60004a60004a5c005a54004c54004a54004454004a50004a3c002a2400120c005e98005c94005e88005c84005c6000140c005c2b0064bc0062b80068b40064b40068a40064980074d00074c80072c40074bc0072bc0074a4007498007294007260002010001a10007ae80078e4005678004078003e78004040003e40003c40003c34003e7b007cf4007cf0007ce8004c94004a9000568c00528c004c8c004a8c00488c00468000467c004c60004c5c004a5c00484c004648007c1000d60c004c97004c93004c8f00d7a800d5a000d19800cd9000c98400c36c00b76800b56400b35800ad5400b74800ab2000a51800910c007ef8007cf4007cf0007ce8007ae80078e4007cd4007ad40074d4006cd4007ad00074d0006ad00074c80068c80072c4007cc0006cc00074bc0072bc0064bc0060bc0062b8005eb80068b40064b4005eb4005eb0005ab00060ac007aa40074a40068a4005ea4007498006498006098005e98005a98005898005298004e98007294005c94005894005694004c94005290004a9000648c005e8c005a8c00588c00568c00528c004c8c004a8c00488c005e88005a88004c88005c84005884004c84004a84004684004484005a80005880005680004c80004a80004680004480004280005a7c00567c004c7c004a7c00467c00447c00427c00407c005678004c78004078003e78007260006460005e60005c60005a60005660004c60004a60005e5c005c5c00585c00565c004c5c004a5c00485c00305c005658004658003058002e58007454005a54004c54004a54004454003054005850004a50004250003050002a5000584c00464c00424c00404c00304c002e4c002a4c00284c007a48007448005a48005648004448004248004048003e48003c48003048002e48002c48002a48002848002648004044003044002e44002844002644007a40007440005640003e40003c40003040002e40002c40002440002240004a3c00303c00283c007434005634003c34003034002e34002434002034001e34002a24007c10007a10007410007210005610002010001a1000d60c00140c00120c008c08007e08000804008600004e00 23 62) (.M 0 0 1 251 (.LM 456 0x784c3c724d3c344d392c4d00725800344c3926591a724d00724c39265939664d00664c33624d3c364d33364d312c4d00625800624c00364c3122591b744d33584d31584d31224d0066b00062b000744c0062443364b13164b13122593a644d322c4d31224d315c45314a450064b000645800644c00584c005c44004a44325eb13222592c5e4d325a4d392e4d312e4d2c2e4d2f2c4d3a224d32224d2c224d2c1c4d2c5e45314a452e4a452e42452540453130452e30452530452f2c45252c452c1c452c5e392f2c39005eb0005c84004a80005e58004a58005a4c002e4c007444006444003044005e382f42b12e5e852526812522813126592f26592526593222592f22592d5e4d314a4d174a4d3a224d32224d2d224d3a5e45325e452d5e453a4c45324c45184c452c42452526452f2239005e84005e4c004a4c005e44004c440042440e22bd1126952f4c853c72692c4c4d2f444d3a304d39304d32304d2f304d2d304d262c4d25284d3a4c45324c452f4c45214c452f44452d44453a40453240452f4045264045262c45005898004c84007480006480005e80004c8000786c007868007268004c58004a5000444c00304c0044442c28991126892628853a26813226812f26812626812622813c7a6d3d746d3c7a693d36693c2e69392e691126613c725d392e593226592f2659262659254c513a4c4d324c4d2f4c4d2d4c4d224c4d184c4d262645007a6c00746c00726000725c004c50004c4c325ab13a5e992d44991126992f44852646812546812f44813c726d3d686d3d306d3a306d3d68693d74613d5e613a5e61395e613a4c61324c612f4c613d2a613a2a612d2a613c725d395e5d2f4c5d3c4a5d394a5d314a5d2c4a5d26305d324c592f4c59314a59263059252e593226593126592f2659184c55263051262a513a5e4d324c4d2f4c4d2d4c4d224c4d314a4d2c4a4d32464d31464d2f464d26464d25464d1b2c4d1a2c4d182c4d172c4d2d2a4d262a4d222a4d2d40452c4045224045214045182c45007ad00074c80068c80066c8007abc0074bc0072bc0064b4005eb4005e88005a88004c60004a60004a5c005a54004c54004454004a50002a2400120c005e98005c94005e88005c84005c6000140c005c2b0064bc0062b80064b40066b00062b000649800629400666c0062600074d00072cc0074c80072c40074bc0072bc00749800729400726c007260007258007ae80078e4004044007cf4007cf0004c94004c8c004a8c004680004c60004c5c004a5c004c58004a5800464c00d60c004c97004c8f00d7a800d5a000d19800cd9000c98400c36c00b76800b56400b35800ad5400b74800ab2000a51800910c007ef8007cf4007cf0007af0007ae80078e4007ad00074d00072cc0074c80068c80066c80072c40066c40064c4007abc0074bc0072bc0064bc0062b8005eb80064b4005eb40066b00062b0005eb0005ab0007498006498005e98005a98005898004e98007894007294006294005c94005894004c9400648c00628c005e8c004c8c004a8c005e88005a88004c88005c84005884004c84004484005a80005880004c80004a8000468000448000428000786c00746c00726c00686c00666c007268006868003668007260006460006260005e60005c60005a60004c60004a6000366000625c005e5c00585c004c5c004a5c00345c00305c006458006258005e58004c58004a58003658003458003058002e58007a54007454005a54004c54004454003054005850004a50004250003050002a50005a4c00584c00464c00444c00404c00364c00344c00304c002e4c002c4c002a4c00284c004044003044002c44002644002c38002638002238002a24001c1400d60c00140c00120c008c08007e08000a04008600004e00 19) (.LM 460 0x72380e26e539664d3950392848390072a000505c00664c004838391ca1281c5d33624d33364d312c4d392e39242e3900625800624c00364c002e383122591b744d33584d31584d31224d391c4d174a390066b00062b000744c006244007238004a383364b13164b13122593a644d322c4d31224d315c45314a45174a393930392530392522390064b000509400645800644c00584c005c44004a44003038325eb1282c953222592c5e4d325a4d312e4d2c2e4d2f2c4d3a224d32224d2c224d2c1c4d2c5e45314a452e4a452e42452540453130452e30452530452f2c45252c452c1c452c5e39185e392f2c39252c39005eb0005c84004a80005e58004a58005a4c002e4c007444006444003044005e382f42b12e5e852526812522810e22610e265d3126592f26592526593222592f22592d5e4d314a4d174a4d3a224d32224d2d224d3a5e45325e452d5e453a4c45324c45184c452c42452526452526392f2239005e84005e4c004a4c005e44004c440042440e22bd1126952f4c852c4c4d2f444d3a304d39304d32304d2f304d2d304d262c4d25284d3a4c45324c452f4c45214c452f44452d44453a40453240452f4045264045262c45005898004c84007480006480005e80004c80004c58004a5000444c00304c0044442c28991126892628853a26813226812f26812626812622811126610e2661282c5d3226592f2659262659254c513a4c4d324c4d2f4c4d2d4c4d224c4d184c4d26264500746c00726000725c005058004c50004c4c005038325ab13a5e992d44991126992f44852646812546812f44813a306d3a5e61395e613a4c61324c612f4c613a2a612d2a61395e5d2f4c5d394a5d314a5d2c4a5d284a5d244a5d26305d324c592f4c59314a59284859263059252e593226593126592f2659184c55263051262a513a5e4d324c4d2f4c4d2d4c4d224c4d314a4d2c4a4d32464d31464d2f464d26464d25464d1b2c4d182c4d172c4d2d2a4d262a4d222a4d2d40452c4045224045214045182c45284839283c39242c39182c39172c390074c80066c80074bc0072bc0064b4005eb4005e88005a88004c60004a60004a5c005a54004c54004454004a50004a38002a2400120c005e98005c94005e88005c84005c6000140c005c2b0064bc0062b80064b40066b00062b000649800629400666c0062600072cc0074c80072c40074bc0072bc007498007294007260007ae80078e4004044003c38003e7b007cf4007cf0005094004c94004c8c004a8c00468000467c004c60004c5c004a5c004c58004a5800485800464c00d60c004c97004c93004c8f00d7a800d5a000d19800cd9000c98400c36c00b76800b56400b35800ad5400b74800ab2000a51800910c007ef8007cf4007cf0007ae80078e40072cc0074c80066c80072c40066c40064c40074bc0072bc0064bc0062b8005eb80064b4005eb40066b00062b0005eb0005ab00072a0007498006498005e98005a98005898004e98007294006294005c94005894005094004c94005090004a9000648c00628c005e8c004c8c004a8c005e88005a88004c88005c84005884004c84004484005a80005880004c80004a8000468000448000428000467c00507800746c00666c003668007260006460006260005e60005c60005a60004c60004a6000366000625c005e5c00585c00505c004c5c004a5c00485c00305c006458006258005e58004c58004a58004858003658003458003058002e58007454005a54004c54004454003054005850004a50004250003050002a50005a4c00584c00464c00444c00404c00364c00304c002e4c002c4c002a4c00284c004044003044002c44002644003c38003038002e38002c38002638002238002a24001c1c00d60c00140c00120c008c08007e08000e04008600004e00 14))) (.M 0 0 1 254 (.LM 1232 0x808020c11066a09041409006a180014083578193500190ad0090678013c66013352010066000066a4006690006a3000781800d008006a003372913504313c661968780906680135040100d0f0007890007290006818006618007808006a083ccda102cda13974913c50913950913a4a91347419337419667a09357a093c66093c360900ccf400ccf00078a00072a0007494007418007a08006608003608000c003c7ba13c7b9968a4f566a4f5526af55236f55204f5282cf1282ce53a6695335091526a6d3978593a4a193c08193408193308193c66113c36110a7209336e091b6e093d68093d52093d380968100906080100a4d40078cc0074cc006ecc0078a00066a0006690006e6c007858004a1800681000661000361000720800680800520800380800100800080000040035a3490236f12826f12826e55104d5377ecd3f7acd3c7acd3a7acd247acd3736cd2826cd0268a53c7aa13d66a13d2e913c2e91332491026871527e6d377e6d3f7a6d3c2e593c265939265933244d337a493a08192508193472113372111b7211337e091b7e09087e09087c09346e09296e091c6e096830095130093930090a3009083009047201066e01026e01376801045e01045c01025401044201023a0100ccf4007ef400a2d4006ed0007ecc007acc006ea4007890006e70007e6c00a260007a5c00785c00784c00724c00664c007e20007c20007410007210005e10005c10004a10004210005408003a08003008001008006e001778f53f68f53f52f55238f53f38f50238f56636f5177cf16636f15138d55136d5377ed13752d13738d13f72cd3f6acd3d6acd136acd0238a9377ea53738a53c2491023875527e71377e71527c713f7c71377c713f726d3f606d66466d3f306d5172613f72613c7c4d397c4d337c4d3e404d3c244d39244d33244d3c7c49397c493c6a49396a49336a493c20493920493320493c1a49391a49331a493c7c41397c413c6a41396a41336a413c1a41391a41331a413c7c35397c353c6a35396a35336a35331835336a313f7c213f12213e1221021221371a193a08192508193a30113930112f30112e30112530112130113a1411347e09297e091c7e09347c09297c091c7c09097c09186e090a6e09081209375401007cf000a2e4007ee4007ce40078d40072d4007ed0007cd0007ccc006acc006ea8007ea4007ca4007c8000a47000a270007e70007c70006e70006a6c00606c00466c006e60007c5c007858006e34006e28007e24007c24007e20007c20006618004a18006610005c10004a10004210003610003010001410003808001208006a003e36f11636f10236f15136e55130e53f30e53e30e50230e53c36d53930d53f36d13e36d10436d13f36cd3e36cd3736cd3536cd0d36cd0436cd0236cd0436bd0430bd0430b93736a93f36a53e36a53736a50430950428853e46815236715136713f36713e3671373671353671023671527c6d517c6d3f7c6d377c6d357c6d307c6d237c6d377e61517c613f7c61377c61376a615136613e305d1b7c590430513336411b1a411b7c35372435377e293f30290430293f30253e30250230253f10253e10253f30213e30213436193336192530191b08191808191b7c11187c11187e09337c091b7c09187c09357c01067c01047c013e3601007ccc006ea4007c8c00a26c007c6c006a6c00a260007e60007c60006a60006e480068080052080018083f24cd3e24cd3720a53e248d3e208152246d51246d3f246d3e246d37246d35246d30246d5120613f20613e20613720613520613e244d35244d517c49357c49307c49370449517c41357c41370441357c35370435351a193324091b24090c24093420092920091820090c20090c1a0900a448007e48007c48007e40007c40006a40007c34006a34006a30002408002008001a081024fd1024f90d24f90c24d5357a4d3f6a493e6a49520449352441022441352435022435126a0900cc8c007c8c007c58007a4c006a48666a8d3e6a8d3e6a593546593d404d3f6a49354649006a8c007a80357a8d3d4681345241061a01007a90007a8c006a8c006a48006a40005240003040006a34001a003d24913d688d3d528d3d248d35248d34248d29248d23246d357a49347a49297a491b7a49357a41297a411b7a41296841186841357a351b7a35341a190d7a010d5e0100688c00528c007a8000466c007a4c006a4c00a248007a4800a240007a40006840007a34006834005e341025452074f51374f51024f50d24f51374d51024a534748d29748d29248d3a46813a268123746d5168493d68492968495152493d52493d36493336493424412924411b24411824413424351b24352f20350d68010d200100748c00688c00744c006848005248003648003048006840005e400068340020003a248d34248d3a244d3474492974491b74491874493474412f74412974411b74411874412f64413474352f74351b74352f64351064010d64010074800074480074400064400074340064340d20e93a3e813a64493a6441323c4132244132243500747c0064780064480d20c93a647d323e79325a49325a412d244100647c006478005a48005a401024b5325a7d325a793a5e49325e492d5e492f24410024412f2435002435125e01123e01005a7c005a7800786c005e48003e000d20bd1e3eb53a5e7d325e7d2d5e7d2d20793e7a6d3c7a6d3e746d3d746d2f44492f44412d44412224411f5e0100647c005e7c007c6c007a6c00746c00726000725800444800444000722835c99910248900288532247d2f247d3e306d3d306d3a306d3e74613d74613974613974593a30593a4c49324c492f4c492d4c49224c4939742914520100c8d4007ed4005e7c007460005250004c48007428002400002000001a000ad7a13c11a168c94966c9493974fd527cf53f7cf53f7ce95178e5336cdd3e6add3f04dd3e04dd3f7cd53a7ad53978d53f6cd5376cd56604d56404d55204d5517ad13e7ad13e74d13d74d13f6cd1376cd13c72cd3d68cd3f6cc1517aa53e7aa53e74a53d74a53f6ca53e68a53d68a53668a52348a5142aa53d68a13452a13a5e992d44993a5e953a5e912950913a5e8d0044852f447d2d447d3a3c7d3a7c79517a713e7a713e74713d74713f6c713e68713d6871366871356871517a6d3c726d3d686d3a526d34526d2f526d23346d232c6d235069232c693e74613d74613f6c613668613568613a5e613d52613a52613652613552613452616814613a5e59294c552930513246492f46492646492d2a49262a49222a49511a493d1a493a1a492d4041224041182441002441511a413d1a413a1a413d7c353a7c35002435510c353f6c293668293a52293652293452292930293a162968102968d6215108193e08193c08193a08193a7c110a021168c80966c8093d7c093c7c09397c09357c092a6e091d6e090c6e090608093e7a013d74013c72013e68013d68013c68013568013564012e5e01225e01142a01122a013e0401006ccc006ea8005ea4006e74003028003024003020003010006e08006e00006400005e00002a00007ed8006ed8007cd4006cd4007cd0007ad00078d0006cd0006ad00074c8006ac80068c80074bc0064b4005eb4005e88005a88004a60005a54004c54004454002a2400120c00100c00d7a0005e98005c94005e88005c6000742c00d62800d60c00160c00140c001404005e2f005c2b0064bc0062b80064b40068a40066a400669400687000666c0068000066000074d00072d00072cc0074c80072c40074bc0074a400747000726c00726000404000742c007228007400007200007ae80078e400468000484800464800a2f8007cf4007cf0007ce8007ce40052a000509000508c007c7800526c007c6000526000505800504c00a448007c48007c40007c3400243000203000d62000d02000a210007c1000d60c00a2080052a300d7a800d7a000d5a000d19800d19000cd9000c98400c36c00d14800cd4800c94800b74800a54400a34000a134009b3000992400a51800931000a4fc00a4f800a2f8007ef800a4f400a2f4007ef4007cf400a2f0007cf0007af0007ee8007ce8007ae800a2e4007ee4007ce40078e40074e4007edc007cdc007ed8006ed800a2d4007cd4007ad40078d40074d40072d4006ed4006cd4007cd0007ad00078d00074d00072d0006ed0006cd0006ad00078cc0074cc0072cc006ecc006ccc006acc0068cc0074c8006ac80068c80072c4007ec0007cc0006cc00074bc0064bc0062b8005eb80064b4005eb4006ea8007ca4007aa40074a4006ca4006aa40068a40066a4005ea40054a40072a00068a00066a00052a0006498005e98005a98005298006694005e94005c94005e90005290005090004a9000cc8c00648c005e8c00528c00508c004c8c00488c005e88005a88004c88004484005a8000468000448000747c005a7c00447c00407c007c78007478003e78006e74007c70007a70007470006c70006a70006870005470005270003a7000786c00746c00726c00686c00666c005e6c00546c00526c00466c00386c005068004668003668007260005e60005c60004a6000426000366000485c00305c005e58004658003658003458003058002e58005a54004c54004454004250003050002a5000404c002c4c00a44800a248007e48007c48007a48007848007448007248005a48004448003e48003648003048002c48002a4800264800a240007e40007c40007a40007840007440007240003c4000364000304000244000a234007c34007a34007834007434007234003634002434002034006e30006a30006630002430002030001a3000742c00d628007228003028001628007c24003024002a2400d62000d02000782000302000142000122000a218007c18007818007418001a1800a210007c10007810007410007210001a10001410000c1000d60c00160c00140c00120c00100c00d00800cc0800c80800a40800a208008c08007e08007c08007a08007808007208006e08002408002008001a08001808000c08000808000c04000804008800007c00007a00007800007400007200006e00006a00006800006600006400005e00005c00005400005200004400004200003e00003a00003600000400 2) (.M 0 0 1 251 (.LM 1570 0xd008681409680009027a013d5401007aa8005ea8007a00007af0005eb800785c005c5c007a0800140800d0003c7c5d3c6a5d3c605d2e605d3c2c5d2e045d3c7c593c26593c22593c1c593c7c4d3c6a4d3c244d3c224d3c1c4d3c7c493c6a493c22493c20493c1c493c1a493c7c453c6a453c20453c1c453c7c413c6a413c1c413c1a413c0e393c0c393c0c353c7c1d3c6a1d3c0c1d350c1d3c0a1d3c7c19357c193c6a193c0a193c7c153c6a153c08153508153c7c11357c113c6a113c36112e6e090a6e096838093d38090a0c0968000968cc01026e01376801007cf00078d4006ed00078c0006eb80060b800d07000605c007c5800604800d028006e28007c1c007c18007c14006a14007c10006a10003610003808000c0800cc00000400050ef9040cf90236f53e36f13c36d5377ed13752d13736d13c36c13730b93030b93024b9377ea53736a5683671023671377e6d687c6d3f7c6d377c6d307c6d376a6d377e613f7c61377c61307c61376a61357c5d307c5d306c5d36485d30485d3c365d3e2e59306c49364649304649377e293f3029680c293e6a1d3e6a19350e151b7c11350c111b7e091b7c09066a09667e01377e01027e013f52016642013f3601007ed0007ea4006c90006090006c8c00608c00cc84007e6c007c6c006a6c00606c007e60007c60006a60006060007c5c006c5c00605c00365c006c48006a1c00d018006a18006a14006a10002e083f1ad1371ab93f1aa536269130269136249130249136268d30268d36248d30248d665c853f1a6d3e1a6d371a6d351a6d301a6d3f1a613e1a61371a61351a61301a613e7a5d367a5d307a5d3e6a5d1b525d3e2659367c4d307c4d36244d35244d30244d367c49357c49307c49352045357c413c36393c0e39357c35307c353436352936352e3035370435357a1d3c361d3e1c1d351c1d350c1d1b0c1d687a19357a191b7a196868191b68196836193c3619351a19681419357a15350815357a111b7a111b6811177a09176a091b1a0900ccb8007a5c006a5c00525c007c4c007c48007c44006a44007c40006a40007c38006a38003638007e34007c34006a34003634003034007a1c00361c007a18006818003618001418007a14007a10006810003610001a080d24fd1126f90e26f91024f90d24f9050ef5040cf5040cd1665ab96658b96658b5666cb1040c6d3d2c5d352c5d292c5d297a593e26593e6a4d3f6a493e6a493526453524413526391b0e393452353524350224351b0c35180c353d521d1b521d3d381d3d52193452191b52191852190a52193d3819343819290e191c0e19126a0900ccfc00ccd800ccb400ccb0005c8400d06c007c5c007a58006a58007c4c006a4c006a4800523400521c00381c0052182c5b99666afd6668d96668d56668b52e5e8568206d3e6a5d35485d02485d3d74593574593526593e6a4d35464d3546493c36451b22411b22391b523518523529383529203529381d291e1d1c1c1d293819181e191c1a19246a0900ccd0006a90006a8c005e84007458006a4c006a48006a4400364400d040006a40005240006a38003838006a34003834001e1c001e18667ad1685ad135269135249135268d35248d2f00853d26593a2659357a4d3c364d35244d1b244d357a491b7a491b6849357a451b68453520453420451b2045687a41357a41347a41297a411b7a412968411b6841294041293841357a391b68391c5439351a39341a392a1a391c1a391b1a39357a35347a352a7a35297a351c7a351b7a352968351b68351868351c54350f3a1d3d1c1d0f001d0f3a19341a191d0e19073a0100d0f800d0f400ccf400d0b4005280007a4c00744c00364c007a48006848003648007a44006844007a40006840003840007a38006838005438007a34006834005434003a1c00d0180042001053a13dd19934d1992dd199687af9686af96852f51126f50e26f51024f50d24f56868d56864d51022d10d1cd16844b5682ab56628b10d52a91068a50d68a5685e89682a896628852926812922811036710d367110686d0d686d11266d0e266d10246d0d246d07106d0d24613d26593a26596852556652513d684d3a644d3d524d1b524d322c4d3d68493d52491b5249185249342649342645292645685e411c54412924411c54392a3a393426392a22392a00391c54352a3a352924352a20351d1c351d0035083a1d1d1c1d683a191d1c190d68010e3a016828012128010d1c01071c0100d0f400ccf400d0d000ccd000d0c800d0bc006cb000d0a400cca4006a9000645800684c00644c00524c005248006844005444006840005440006838003a38006834003620002800001e00001c003201a12f01a16848f56648f56848d16648d16848c96848bd3660b16848a56648a5355a913d52913452913252912f529168289168107568107168106d3d36593236593a2259322259245251345a4d325a4d3d524d3a524d34524d32524d3d464d34464d29464d3a224d32224d3452493446492946493474452a74452974451b74452a3a453420452a00453474412f74412a74412974411c74411b74412a3a416810416800412a00413474392a74391c74391b74391d5e392f2c39341a393474352a74352974351c74351b74351874351d5e35103a211b38211000210e5e010d5e01683a01143a01113a01103a010f3a01083a010060b0007a90006890005a90005290007a8c00688c00528c00d074005e58003658003a50005a4c005248007444006444003a44007440005440005240003a40003a3c007438005e38007434005e34005434005234003a200038200020002ed1990e22e90d20e93042b1102ca90d2ca91022a90d1ca9122ca5102ca50d2ca51226a51022a50d1ca53d2c91342c91292c912d2691292691345a8d3d2c8d342c8d292c8d29268d002885292c812922816810750e00750d00750e2c71071071132c6d112c6d0e2c6d3d52593452591c52591b52592f26593a22593222592f22591d54512d5e4d292c4d3a224d32224d2d224d3a5e45325e452d5e453a4c45324c452a2c45292c451d00453a5e413a4c411d00411d543d2a2c39292c392f22390022392f20350020351d54212a28211c1221115e01105e011454010f540111400110400100d0b8005a8c006084005458005258005450005e4c005e44004c44005e40004c4000543c005e34003824004000002000001a002ed19924d1990e22bd0d20bd6848b90e22a90e22a5102c992d408d29268d3052852d5e812922810022810e00752a4c59294c592a3851294c4d2f444d262c4d2426492a4c45294c452f44452d44451d44453a40453240452f4045264045262c45002c452f44412f40412640412a383d002c391c3a252a3821205e01164c011144011044010e44010d440100d09000cc90005284007480006480005e80004c8000d070004c5800485000385000484c00444c00444400444000383c004438004434003a2400382035c9a135c9992c6cc16828a5682691662691002a891126890e26891024890d24892928850028853a26813226812f2681262681262281222a756828713e74613d505d29505d3e3c593c3c593a30593a26593226592f26592626591d54552a52511d52511c52512426513a4c4d324c4d2f4c4d2d4c4d224c4d242c4d224c492626452624412a523d1d523d1c523d1d54252a2a251c52212928211554011452010f520100c8d4007ed4006cb000786c00746000505c004858003c58005454005250004c4c004c4800523c0ad7a113cda110c3a106b7a12411a12cd19921d19914d19936c99968c98568c96d6604fd6804f93e6add3f04dd3e04dd3d7cd9666ed9646ed92c5ad93f7cd53a7ad53f6cd5376cd56868d56804d56604d56404d53d74d13f6cd1376cd16836d13d7cc13c7cc13c6cc12144c16626b96814b93664b53564b56810b16610b13d52a9142aa90f2aa91126a90e26a93d74a53f6ca53d68a53668a52348a52048a56836a5142aa50f2aa51126a50e26a53d68a13452a13a5e992d44991126991024992950912d42916626912d408d305e892f5a892f44852d44850044856810856610852646812f44812d44810044812f3875293875222a750710752f00752a00752900752200751500751400751100750f00750e00753d68710254713d36713e7a6d3e746d3d746d3c726d3f6c6d3e686d3d686d3c686d36686d35686d3d526d3a526d36526d35526d34526d32526d30526d68306d68286d3e74613f6c613668613568613a5e613a5261365261355261345261305261122c610d2c61681461282c5d3d68593a52593452593252592f52592652593450592a50592950592450591e50592046591e46592a4c55294c552a38551d3855244a512930511d30511c30516810516610513a5e4d2a4c4d294c4d32464d2f464d2e464d26464d1b2c4d2d2a4d262a4d222a4d2e4649264649262a49222a492426492326493d1a492d40452240451d2c451b2c452240412022413d1a413a1a4129303d1d303d1c303d1d2c391c2c391b2c393d7c353a7c353f6c293668293652293452292930296810292a382568d62166d621244a212930211b30211d12213d08193d7c1168c80966c8093d7c09357c092a6e093d74013f6c013d6801366801366401225e011b3a01142a01112a010f2a010e2a013f0401006ea8005ea4003028003020006e08006e00006400005e00002a0000ccdc00c8dc007ed80078d8006ed8007cd4006cd4007cd0007ad00078d0006cd0006ad00074c8006cc8006ac80068c80074bc0060bc0068b40064b4005eb4005cb4005e88005a88004a60005a54004c54004454004a50003a24002a24004a2000120c00100c00d7a000d798005e98005c94005e88005c84005c6000d628005c2800d60c00140c005c2b0064bc0062b80068b40064b40068a40068700068000074d00074c80072c40074bc0074a80074a400747000726c007458004044007400007ae80078e400488000468000467800484c00464c007cf4007cf0007ce800c8dc00c8d800d0b00052a000509000508c00d084007c78007c6c00526c007c6000526000505800d050007c48002c48007c40002c40007c34002c3400d62000d020007c18007c1000d60c003a00002c000052a300d7a800d7a000d5a000d79800d19800d19000cd9000d18400c98400d16c00c96c00c36c00b74800a54400a34000a134009b3000992400a51800931000ccfc00d0f8007ef8007cf4007cf0007af0007ce8007ae80078e400ccdc00c8dc007edc007cdc00ccd800c8d8007ed8007cd8007ad80078d8006ed8007cd4007ad40078d40074d4006ed4006cd4007cd0007ad00078d00074d0006ed0006cd0006ad00074c8006cc8006ac80068c80072c4007cc0007ac00078c0006cc00074bc0064bc0060bc0062b80060b8005eb800d0b400ccb40068b40064b4005eb4005cb400d0b000ccb00060b0005cb0005ab0007aa80074a8006ea8005ea8007aa40074a4006ca4006aa40068a40064a40060a4005ea40054a40068a00054a00052a0006498005e98005a98005498005298005c9400d090006490005e90005c90005a90005290005090004a9000648c005e8c005c8c005a8c00528c00508c004c8c00488c00d088005e88005a88004c8800d08400cc84005c84005a84005884005284004884004484005a80005280004c80004880004680004480007c78007878005078004678005e74005474005274004474007a70007470006870005e70005470005270003a7000786c00746c00726c00686c00646c00526c003a6c00386c003668005e60005c60004a60003a60003860003660005c5c00505c00485c00365c00305c006458005e58004c58004858004658004058003c58003a58003858003658003458003058002e5800d054005a54004c54004454003a5400385400d05000cc50005850004a50004850004250003a50003850003650003050002a5000d04c00cc4c005a4c00464c00444c00404c00364c002c4c002a4c00284c007e48007c48007a48007848004448003648003048002c48002a48002648004044003a44003644002c44002a4400264400244400d04000c240007c40007a40007840007440003a40003840003640002c40002440002240003a3c00383c00303c002a3c003a38003838003638002c38002a38002638002438002238002038007e34007c34007a34007834007434003a34003834003634003034002c34002434002034001c3400d628005c28003028003824002a2400d62000d02000cc20005820004a20004820004220003620003020002820002020001420001220001e1c001c1c00101c00d01800b618007c18007a18007818001e18001c18001a18001418000e18001c14000e14000c14007c10007a10007810000c10000a1000d60c00140c00120c00100c00d00800cc0800c808008c08007e08007c08007a08006e08002408001a08000c08000e04000c04000a04000804008800007e00007a00007400006e00006c00006800006400005e00005400005200004c00004400004200004000003a00003600000400 2) (.LM 859 0x14080ad6090a6e090a0c09006e2800d608000c08377e293f30296b7e09066a0900d6fc007e60006a183fd1ad3f1a61357a19351c19351a19061c0900d0fc006a38007e34006a34003034007a18001418001c083fd3a10d24fd3f6a49352639022639352435180c353d52191852190a52193d3819290e191c0e19136a0900d2fc006a4c006a4800521c00381c6948fd3f6a9135464d02464d35464918523529383529203529381d291e1d1c1c1d2938191c1c191c1a19236a09006a90006a8c006a4c006a48005240006a38003838006a34003834001e1c35269135249135268d35248d357a4d35244d357a49297a41296841294041293841357a391c5439351a392a1a391c1a39357a352a7a35297a351c7a352968351868351c54350f3a1d0f001d3d1c19073a01005280007a4c007a48007a40006840003840007a38005438007a34006834005434003a1c686afd0e26f51024f50d24f56868d56864d51022d10d1cd10d52a91068a50d68a52926812922811036710d367110686d0d686d10246d0d246d0d24613d684d3d524d3d68493d52491b52491852493426493426452926451c54412924411c54392a3a393426392a22392a00391c54352a3a352924352a20351d1c351d00351d1c1d0d68010e3a010d1c01071c0100d0d000d0c8006a9000684c00524c005248006844005444006840005440006838003a38006834001e00001c003201a16848d16848c9355a91345291325291682891245251345a4d3d524d34524d3d464d34464d29464d3446492946493474452a74452974452a3a453420452a00453474412a74412974411c74411b74412a3a412a00413474392a74391c74391d5e392f2c39341a393474352a74352974351c74351b74351874351d5e350e5e010d5e01683a01113a01103a010f3a01006890005a90005290007a8c00688c00528c00d074005e58005a4c005248007444003a44007440005440005240003a40003a3c007438005e38007434005e340054340052340e22e90d20e9102ca90d2ca91022a90d1ca9122ca5102ca50d2ca51226a51022a50d1ca5342c91292c912d2691292691345a8d3d2c8d342c8d292c8d29268d292c812922816810750e00750d00750e2c713d52593452591c52592f26592f22592d5e4d292c4d2d224d3a5e452d5e453a4c452a2c45292c451d00453a5e413a4c411d00411d543d2a2c39292c392f22390022392f20350020351d54212a2821115e01105e010f5401114001104001005a8c005458005258005450005e4c005e44004c44005e40004c4000543c005e34004000002000001a000e22bd0d20bd0e22a90e22a5102c992d408d29268d2d5e812922810022810e00752a4c59294c592a3851294c4d2f444d262c4d2426492a4c45294c452f44452d44451d44453a40452f4045264045262c45002c452f44412f40412640412a383d002c392a3821205e01164c011144011044010e44010d440100d29000d090007480005e80004c80004c5800485000385000484c00444c00444400444000383c00443800443400382035c9a1692691682691002a891126890e26891024890d24893a26812f2681262681262281222a752f26592626591d54552a52511c52512426513a4c4d2f4c4d2d4c4d224c4d242c4d224c492626452624412a523d1d523d1c523d1c52212928211554010f520100c8d4007ed4007460004858005454005250004c4c004c4800523c3fbda513cda12411a16804fd5e04fd3f7cd53f6cd56868d56804d56404d56836d13564b53d52a9142aa90f2aa91126a90e26a93d74a53d68a52348a52048a5142aa50f2aa51126a50e26a53a5e992d44991126991024992950912d42912d408d2d44852646812f44812d44810044812f3875293875222a752f00752a00752900752200751500751100750f00750e00753d68713d36710730713d746d3d686d3d526d3a526d34526d68306d68286d3f6c613668613a5e613a5261365261345261122c610d2c616814613d68593452592f52592652593450592a50592950592450592046592a4c55294c552a38551d3855244a512930511c30516810513a5e4d2a4c4d294c4d2f464d26464d2d2a4d262a4d222a4d264649262a49222a492426492326493d1a492d40452240451d2c452240412022413d1a413a1a4129303d1d303d1c303d1d2c391c2c393d7c353a7c353f6c2936682936522934522929302968102968d621244a21293021180e190e0e193d08193d7c1168c809357c09225e01112a010f2a01005ea400302800302000301c006e08006400005e00002a00007ed8006ed8007cd4006cd4007ad0006cd0006ad0006ac80068c80074bc0068b40064b4005eb4005e88005a88004a60005a54004c54004454004a50002a24004a2000120c00100c00d7a0005e98005c94005e8800d62800d60c00140c005c2b0064bc0062b80068b40064b40068a40068700068000074d00074c80072c40074bc0074a80074a4007470004044007ae80078e400488000468000484c00464c007cf4007cf0007ce80052a000509000508c00526c00526000505800d050002c48002c40007c34002c3400d62000d020003a1c007c1000d60c00bc08003a00002c00001c000052a300d7a800d7a000d5a000d3a000d19800d19000cd9000c98400d37800bf7800c36c00b74800a54400a34000a134009b3000992400a51800931000d0fc007ef8007cf4007cf0007ce8007ae80078e4007edc007ed8006ed8007cd4007ad4006cd4007ad00074d0006cd0006ad00074c8006ac80068c80072c40074bc0064bc0062b80068b40064b4005eb4007aa80074a8007aa40074a4006ca40068a40064a4005ea40054a40068a00054a00052a0005e98005a98005498005298005c9400d29000d090006490005a90005290005090004a90005e8c005a8c00528c00508c004c8c00488c005e88005a88004c88005a84004884004484005a80005280004c80004880004680004480005e74005474005274004474007a70007470006870005e70005470005270003a7000746c00686c00526c00386c003668005e60004a60003a6000386000366000305c005e58004c58004858004658004058003a58003858003458003058002e58005a54004c54004454003a5400385400d050004a50004850003850003650003050002a5000d24c00d04c00cc4c005a4c00464c00444c00404c002c4c002a4c00284c007e48007a48004448003648003048002c48002a48002648004044003a44002c44002a44002644007a40007440003a40003840003640002c40002440002240003a3c00383c00303c002a3c003a38003838002c38002638002238007e34007c34007a34007434003a34003834003634003034002c34002434002034001c3400d628003028002a2400d62000d020004a20004820003020002820001420001e1c001c1c007a18001c18001a18001418000e18007c10007a10000c1000d60c00140c00120c00100c00d00800c808008c08007e08007c08006e08000c0800be04000e04000c04000804008800006800006400005e00005400005200004c00004400004000003a00 2)))))) (.M 0 0 1 253 (.M 0 0 3 254 (.M 0 0 0 251 (.M 0 0 2 254 (.L 92 0x365a85006cb4006c843642b5365885362885364c51006cb0006c983660b1362e990060b0006c5c3042b1366a5d006084006a5c004c5c004c5030528535665d35365d26285d264251005284004c84006a6c00665c265e852f588529288535306d35686133685d34305d005eb00068600052503664b12f64b1305a85345c613438612944512938511c3051005e98005a84004450005a8b0064bc0064b40064b0006acc0068c80068b8006ad3006cd400386000365c00386f006ed8006ad00068cc006cc80066c4006cc00060b40062b0005cb00060a4005288005884006870005270003a70005c6000366000305c002e58004250003050002e50002c48002440002034002820001a1800100c006e08000c04003a00 33 54) (.M 0 0 2 251 (.L 92 0x365a85006cb4006c843642b5365885362885364c51006cb0006c983660b1362e990060b0006c5c3042b1366a5d006084006a5c004c5c004c5030528535665d35365d26285d264251005284004c84006a6c00665c265e852f588529288535306d35686133685d34305d005eb00068600052503664b12f64b1305a85345c613438612944512938511c3051005e98005a84004450005a8b0064bc0064b40064b0006acc0068c80068b8006ad3006cd400386000365c00386f0070d8006ad00068cc006cc80066c4006cc00060b40062b0005cb00060a4005288005884006870005270003a70005c6000366000305c002e58004250003050002e50002c48002440002034002820001a1800100c007008000c04003a00 33 54) (.LM 118 0x74b43a1ab52d3c35003c341e44350044342274350074343a22350074443a62450062443120450062403a204531744131264100624c00744031244d3a264100748800744c0062483a24893a244d3174490074483a2c490074583a34590074682d3e793a2c693a2e59005a7c005a7800447800745c1e3eb52d5e7d2d20792220793a365d2d4441005e7c00746c0044480044401024890d24892f247d3a2e6d3a305d2f4c49224c49007460004c482f427d3a5c613a3861312c49262c49262849222641004c50005e98005e840064bc0074c80074c40074b8002640002234002647007ae8002c4c002c48007cf400386000365c00345800386f00386b0080f8005eb40062b0005cb0005a88004c8800588400427c003e78007470003a70005c6000305c006258004c58002e5800425000444c003e48002c48002848002648003c40002440002240003c34002434002034002820001a1800100c008008000c04003a00 45))) (.M 0 0 2 254 (.L 537 0x3f6409007ec80064083f6ec9328e09008ec8006ec8328b1d455ac9375ac9025ac9456eb5376cb54564b54512b5456425455225451025456421455c21455221322a2145062145640d45520d29120d2d6e092d6c09325e092d5e09007e08008f14007ef8007cf00078e4008ac80072c4008ab80062b8006eb4006cb40064b4008aa4005c84006454005224005c20008e08005e08005a08028b1d47b91532b9152eb91529b9153297152d97155c4ac95c42c90258bd5c4ab94558b53758b53658b50258b53642b53242b5456cb1376cb15c4aa53668853664852e64853658855c4a853210552910252906252e642132120d29100d2c6c0900b91400971400b8b8006cb000b89400b884006884006484006424006420005220299d71259d71329b712e9b713297712e97712597712197712597395ca3354eb72d5caf2d5baf2d45af2d5ba12d57b9155c9f152e05154b5ec94b4ab94b5eb5375eb53642b53660b14e4aa54e66954b5e954b42953664853464853660854b5e85325e85305885344c85324a852f4a85320625292a2132142132140d00b95c00b75c00b74000b93c00a334009ccc0096bc006ebc009ab80060b0006898006694006494005e94009684005e84004c84005254006428005c085c9b5d5b9b5d5c995d5b995d5b9b415c9d3d5c8b3d33b73951b7355c9b315b9b315b9b2d5c9d152c05154772c94d64b94564b93042b1344a993368953268954b42952f4295265e854b58852f588529285529105532682929282529062529282129280d2e640900b93800b93400b73400b6cc0072c80064b80096b0005eb0006894006084005250006828008e08005808329b7133a36d339b6d5cb35d5bb35d5ca5455ba3415ca5393305395cb3355bb33551a1355c9d355b9d355c9d315b9d315b9d2d57992d5ca51547a5152c05152c64dd516acd456cc9376cc94d68c93962c93958c92c6cc14d68b93258b93664b54b64b14564b13764b13664b12f64b10264b1346499345c95335c953452953242954b5a85305a853258852e5885345285305285364a85294a85264a85294455294451293051345c29345229293029321029294425142a252906251406253258212e5821293021090621478c09336c09326c092c640900a51c00a51400a2d400b94800b74800b74400b93c00b93800b73800b91c00c57000c36c009f14005e98005e84005a84004454004450005a24004424002a24002a2000120c008c0800c13f00c31b005a8b005a57005a2700cb8800c98400cb800096bc0064bc0096b80064b40064b000649800969400488400645400642400640c00cf9400cd9000af3000ab2c00a12c00a51c006acc0096c80072c80068c80068b800529400509000526000520c00d39f00d19b00ad57006ad30052a300d5a400d5a000b96400b76400b35c00b35800b94800b94400b74400a54400b74000a34000b33400a13400af30009b30009924009310006cd4006ccc006cc80054a4006c94008800005400004e0000b96f00b96700d7a800d5a400d5a000cf9400cd9000cb8800c98400cb8000c57000bb7000c36c00b96400b76400b95c00b75c00b35c00b35800b94800b74800b94400b74400a54400b74000a34000b93c00b73800a538009f3800b33400af3400a33400a134009d3400af30009d30009b3000ab2c00a12c009d2c009b2c00992c00992400b91c00a51c008f1800af1400a514009f14009d14009714008f14009310007ef8007cf0008ee40078e4008adc007edc008ad8006ed800a2d4006cd4009ad0006cd0009ccc009acc006ccc006acc0068cc009ac80096c8008ac80072c8006ec8006cc80068c80072c40066c40064c4006cc00096bc0064bc0096b80066b80064b80062b80096b4006cb40064b40060b4005eb40096b00072b00062b00060b0005eb0005cb0005ab00068a40060a40054a4006898006498005e98004e98009694006694006494005e94005c94005294004c94005090004a9000488c005288005c84005a84005884004c84004a8400488400467c003e7800305c002e58006454005254004454004450004250003050002a50002c48002440003c34002034006428005c28003028006424005a24005224004424002a24002824005c20005820003020002a20002820001420001220001a1800d60c00280c00140c00120c00100c009c08008e08008c08008a08007e08006e08006c0800660800640800ba04000c04008800005400004e00 2 63) (.M 0 0 2 251 (.L 564 0x1d1201003a00003a7000386c00365c0012001b6a5d098801006a5c0088241760d5442a2500605c0088541593111730c1306c61364c610072d4006ac0006c980092541599253958d5355cc13558c1364299362899366a85495a554c1255366a51364251006ab80092b4006ab0006c84006a84009854006a500098242d99250901113978d53558b93542b94c64b5355eb13542b1365e85355e85365a85354c8535288535285d4c64554c12554c1055354c514454254c52254c10254c64214c5221322a214c06214c520d29120d0954010078d40078e40098c80072c4006cbc006abc0062b80060b8006cb40064b40098a4006a98005c840060600064540088240054240052240012004c4ac94c42c93658bd364abd354abd3642bd304ab93658b53642b53242b54c4aa5365899363099353099362899366a953658953668853568853664853564852e64853658854c4a85366a61365861304c61304a6135305d3210553668513568513664513564513658512630514410252a10252910250010252906254452212a522129100d085201006cb0006098009894006a94006094005894006884006484006a60005860004c60006850006450004c50003a240064200052201501251501110801114c5ec9364abd354abd304ab94c5eb53642b53660b12f42b13042993566953664953564953364952c64954c5e95305e954c5c953664853564853464853660854c5e85325e85305885344c85324a852f4a853566613664613564613364612c646126286135665d495455445455366451356451346451366051305851344c512642513230511d54252a2a251d10251d3821442a212a2a21292a21321421155401082a010098bc0098b80060b0006898006694006494005e94005e84004c84006a6c00666000646000665c009254008854005454005254006428003820002a004c64b93564b93064b93042b12c5e99364a99354a99344a993668953568953368953268952f4295265e852f588535306d36686135686133686132686133685d34305d4928554428552a28552928550028552910554952514452512a52513042513268292928252906251c522129282129280d1452010064b8005eb00058980068940060840068600052500068282d01251401251401113966d54c68c93362c9356cc1326cc12c6cc13664bd3564bd3258b93664b54944b50044b53664b13564b12f64b14c00a53664993564993464992c6499305e992c4299345c95335c953652953552953452953052953242952c4295495489494c892a4c89004c894c5a85305a853258852e5885365285355285345285305285294a85264a8535666d345c61335c613652613552613452613052613228612c2861345c5d2a4c552944553258513652513552513452513052514944514444512a4451294451293051345c293452292930293210292a4c25294425142a252906251406253258212930211d2a211c2a210906214c92012654012d4c01224c01004c54004c50004c24005e98005a88005e84005a84004454004450005424004424002a24002a2000120c005a8b005a57005a270064bc0064b40064b0006498004884006454006acc006ac80068c80068b800529400509000526000520c003a00006ad30052a30099240093100072d4006cd4006cc80054a4005498009800009200008800005400005200004e00004c000028000099240093100078e40070d80078d40072d4006cd40098d0006cd0006ad00072cc006acc0068cc0098c8006cc8006ac80068c80066c80072c40066c40064c4006cc0006ac00064c00098bc006cbc006abc0064bc0060bc0098b80066b80064b80062b80060b80098b40092b4006cb40064b40060b4005eb40072b00062b00060b0005eb0005cb0005ab00092a80088a80098a40092a40088a4006ca4006aa40068a40060a40054a4009298006c98006a98006898006498006098005e98005a98005898005498004e98006694006494005e94005c94005894005294004c94005090004a9000488c009288008888005a88005488005288004c88005c84005a84005884004c84004a8400488400467c003e78005474005270003a7000666c00386c006660006460005c60005860004c60004a60003660005c5c00365c00305c002e58006454005a54005254004c54004454003a54003854005850004450004250003050002e50002a50002c48002440003c34002034006428005c28003028005224004c24004424002a24002824005820003020002a20002820001420001220001a1800280c00140c00120c00100c007008000c04009200008800005a00005400005200004e00004c00004400003a00 0 29) (.L 1074 0x47769d008eec008e9c474aed47529d008ea4008e9429a11d4724ed47249500a0a4008e94008e4829a541299f1d259f1d129f1d524aa54f52954f30954f28614f1e614f28494f1a494f1e35009ea400a494009e94009e50009e3c299b41299b3d259b3d149b3d0f9b3d4d5295523e954d52514d523d009aa4009a9400a47c299d49259d491f9d49299b41299d35259d354e42a54e42954e427d4e3c7d4e4279009c844e6085009cc04e58c1009cb000a494009c94009c84009c7c009c78251f49301f392c1f39251f39211f39521ea54e1ea55230954e30954e288552247d4e247d4e2079521e614e1e614e1e51521a494e1a494e1a41521e354e1e3500a43c009c3c0fa1490f8f490f8f410f9f390f9b390f9f3500a03c009e3c009a3c008e3c298f49188f490f9941298f410fb13d0fb139299f39189f39149f39299f35149f350f99350fb11d4f28614e2861472861009ea4009ca4008ea4009e60008e60009e50009c50008e5000b03c00983c29b13d18b13d14b13d29b13918b13914b139129f39109f390d9f390faf3129b11d18b11d14b11d5828a55828614f1a494e1a494f1a414e1a4158283d00b06000b050009e48009e4000ae3c009e34009c340f995d12b13d10b13d0db13d12b13910b1390db1391499355828615858514c283d00b0b000985000b04800b04000b0342c4f61144f610f4f611025610d25614c5851584c490098b000b09c00b098264f612601612c4f31144f310f4f3158b89d58009d58b80100b89c00989c00b8004c929d5c769d4c549d4c4c9d5c009d58009d4c54995824415cb20158b20158ae015c760100b8ec0098a800b0a400929c00b04800b20000ae002cb96129b96126b96114b96112b9610fb961004f5d0fa341144d310f4d315c52ed5c4eed5c4aed5c28b14c4ca95c28a549b69d57b29d5c52995c52955c30955c28615c28495c283d594e0100b8a400b89c00b69c00b29c00989800b86000b85000a43c00a23c27b37126b37129a57118a57114a57127b3610fb7490fb54529a3410f9b410fb3352693314c28b15b549d59549d5b4c9d594c9d5b54995954994c52994c4a994c52955228614c52514c523d00b6a800b2a800a4a400a2a40098a400929800a46000a450009a5000b63c00b43c00b23c0fb35d29b74918b74914b74929b54529994114b33529993525993526b7254c42b15b4ca9594ca94c4aa55b28a55a28a54c4a855b28615b283d5a283d59283d00b89800b69800b29800989400b66000b85000b65000b45000b25029b37126b37114b37114b76927b76514b7652593352593315b00a95b769d5b74995b52995952995c4a995b4a99594a995b52955952955b28615b52515a52515952515b42515b523d5a523d59523d5b760100b6ec00b6e800b6a400b4a400b2a400b89400b29400929400b68400b65025b77129b76929b76525b76525b7255b4aed5b4ae95b4aa55b4a855b505100b6a000b69400b6845b46a15b48955b488d5b488500b69024b36d00b09c00ae9c00b29027af6126af6157549d574c9d57549959509159469159508d00aea800b2a02aaf6526af650f4d5d574ca95946a158529900b0a400b09800ae9800b28c00b05029af6126af6114af61575299574a99575295593e8d57525157523d00aea400b27c29af6528af6525af6524af6523af651faf65574aa55746a157467d00ae9400ae9000ae8c25975d24975d23975d2c97312597312197314b42b14b4a853b4a4900b8b00096b000969400769400969000968c2cb7715b6cb14b42b159769d3b52954b42954b42914b408d3b4e0100b6d800b0b00076a400769c0096840096802c656d21912d20912d5b6ad95b6ac9586cb14e6cb13b4ca53b4aa53b4c9d574c953b4c95574c91574c8d482885482681574c7d3b4c4900b6d4006cb000b29800ae9800769800905000904c35b56d25b76524b76523b7651f935d1311213660b15b4aa55974995774993b74995b72955b72915b728d49247d48105130583d00b6e400b4d40060b000749800729400729000728c00505000924800603c00902012e125088721144f21134f215b66e55a68d53042b15a00a53a4a993974953974913a4a9139748d3a4a8d28525130423d00b4d000b6cc008e9c007494006084005250004e50004e4c00e048009248004c4800523c004e3c00862000b40012cbc13b8d713aa36d39a36d35a36d33a36d28a36d3ba16d3aa16d39a16d339b6d329b6d2c9b6d39056d35a369359b69349b6934996929936900936959b9613a9b5d259b5d249b5d239b5d1f9b5d3a995d0f835d5ab7453975455ba3412c65395bb3355ab3355aa1352c65355aa1313a9b31215f3157992d215f2d205f2d5aa125260125250125120125214f21144d21134d2150a31d589f1d518d1d508d1d5ca51950a31957b3054780ed517ae92c64d9517acd215ec15900a95700a94c00a93b54a5144ca50f4ca55900a55700a55000a54d00a54c00a5517aa13d66a15900a15700a129549d144c9d134c9d0f4c9d2c429d49009d47009d4954993b54994d74953b7495397495595c953a5c95395c954952953a52954d7491595c913a5c914d748d595c8d3a5c8d305285484a85294a85274a854846812f428126467d25467d59247d59047d52047d4d047d214079213e79203e7929305126284d2646492546492628495c1a49591a493b1a49520449470449294a3d25423d29303d26283d3b803552043543062159b6095ba409528e09121a095992015792015092014d92014c9201478c0126540125520112280100a51c00a31c00a51800a31800a2f400a2d400a47c004c5000a44800a43400a40800b94800b74800b74400b72400b6d8005e98005e8400b60800c57000c36c009f1c00a318008cec0064bc0064b000407800860c008c0000c16300c13f00c31b00cb8800c98400cb8000910c0098d00074d00074c80096bc0074b80074a400909c00909800749800969400909400969000968c00908c00488400468000467c00464800e19400cf9400cd9000af3000ab2c00ab2000a51c00a31c00a11c00a31800a11800aee8009ae80098e8007ae8007acc0052a000529400509000508c00526000a408009a0800d39f00d19b00ad570052a300d5a400d5a000b96c00b76800b96400b76400b56400b35c00b35800b94800b74400a54400b74000b54000a54000a34000b33400a13400af3000a130009b3000e12400b32400af2400a124009b2400992400b91800931000b304007cf400b8ec00b6ec00b6e800b6e400b2b80054a4005498004e8400b63c00b43c00b23c00583c00423c002620001a0800b20000ae0000a000009a00009800009200008800005400005200005000004e00004c00004a0000280000b96f00b96b00b96700d7a800d5a400d5a000e19400cf9400cd9000cb8800c98400cb8000c57000bb7000c36c00b96c00b76800b96400b76400b56400b96000b36000b35c00b15c00b35800b94800b74800b74400b54400a54400b74000b54000a54000a34000b13c00b13800a538009f3800b33400af3400a134009f34009d3400af3000a130009b3000ab2c00992c00e12400b32400af2400a124009b2400992400ab2000972000b11c00a51c00a31c00a11c009f1c00b91800a51800a31800a118008f1800931000910c00b30400af04008f000080f800a2f4007cf400b8ec00b6ec00b2ec00a0ec008eec008cec0080ec00b6e800b2e800aee800a2e800a0e8009ae80098e8007ae80076e800b6e400a2e400a0e40074e400b6d800b0d8009cd800b4d400a2d4009ad4006cd4009ad00098d00074d0006ad0009acc0072cc009cc8009ac80074c8006cc8006ac80066c4009cc0006cc00098bc0096bc0064bc0060bc0072b80098b00096b00062b00060b0005cb000b2a800aea80098a80092a80076a800b2a400aea400a0a4009aa40098a40092a40076a40074a40060a40054a400b2a000aea00066a00052a000929c00909c00769c00589c00549c00529c009298009098007498005e98005498005298004e98009694009294009094007294005c94005294004e94004c94009690005c90005090004c90004a9000968c00908c005c8c00508c004c8c004a8c00488c009084005884004e84004a8400488400908000468000428000b27c00a47c00927c004c7c00467c00427c00407c004278004078003e78004a6000305c002e5800585000505000425000305000404c00284c00e04800ca4800b84800b24800a448008e48007648003e48002c48002848002648003c4000244000b83c00b63c00b43c00b23c00b03c00ae3c00823c00583c004a3c00423c00303c00283c00b83400b23400b03400a434008034007634003c34002434002034001e34002820002620001a1800d60c00100c00b60800b20800a408009a08008e08008c08008008007208003e08002408001a0800ba04000c04009200008800008600005400005200005000004e00004c00004a00 39 71)))) (.M 0 0 3 253 (.M 0 0 0 251 (.M 0 0 2 254 (.L 78 0x365e95006cbc006c94364abd365c95363095364c61006cb8006c983660b9362e990060b8006c5c304ab9366a5d006094006a5c30529535665d35365d005294006a6c00665c29309535306d35686133685d34305d0068600052603664b9305e95346261294c6134386129386126305d004c60005e98005e940064bc0064b8006acc0068c80068c4006ad3006cd400386000365c00386f006ed8006ad00068cc006cc80066c4006cc00060bc0062b80060a4005298005c94006870005270003a70006260004a6000366000305c002e58002c48002440002034003028001a1800140c006e08000c04003a00 37 54) (.M 0 0 2 251 (.L 78 0x365e95006cbc006c94364abd365c95363095364c61006cb8006c983660b9362e990060b8006c5c304ab9366a5d006094006a5c30529535665d35365d005294006a6c00665c29309535306d35686133685d34305d0068600052603664b9305e95346261294c6134386129386126305d004c60005e98005e940064bc0064b8006acc0068c80068c4006ad3006cd400386000365c00386f0070d8006ad00068cc006cc80066c4006cc00060bc0062b80060a4005298005c94006870005270003a70006260004a6000366000305c002e58002c48002440002034003028001a1800140c007008000c04003a00 37 54) (.L 92 0x3e64b9007cc8007cb83e5cc93e62b93e4ab93e5e95007cc4007cbc3e6cc53e4abd006cc4007c94365cc53e30953e4c61006cb8007c983660b93e2e990060b8007c5c304ab93e7a5d006094007a5c3e52953052953d665d3d365d005294007a6c00665c2930953d306d3d746133745d3a305d0074cc0074600052603a62cd3e74c53664b9305e953a6261294c613a386129386126305d004c60005e98005e940064bc0064b80074c80074c4007ae8007acc007cf400386000365c00386f0080f8007ce8007cd8006cc80066c4006cc00060bc0062b8007ca40060a4005298005c94007470005270003a70006260004a6000366000305c002e58002c48002440002034003028001a1800140c008008000c04003a00 46 62))) (.M 0 0 2 254 (.L 471 0x464a09008c94004a08026495463e95327e09256e09007ec8006e94008c7c258b191f8b193f6ec9376c95376a95376895376495256c09006ed4006ed0006ec8008c94008a94006c94008a7c258b191f8b191fa515259b15375ed5375ed1375ec9376cbd456c95376c95456695375e95365e95025e954d309545667d4d38612f6e092f6c09255e09008acc006ebc006cbc006abc009a9400a47c009a70009a60005e081f9d4925b9351cb93518b93525a5351ca53518a535259d352599351c99351899351cb93118b93133a515259715375cbd365cbd025cbd364abd354abd376cb9366a95365c954e4a7d5c30712e6c0900b93000971400a4cc006cb800b89400a494009c94009894006a9400b87000a47000b86000a46025af7118af71259d711c9d71189d71259771259d5d189d5d339d49259d491f9d491c9d49189d49339b4957b9392597395ca1355caf315ca1314eb92d45b92d5caf2d5ca12d4da5153660b94d68954e6695356695366495356495346495336495345e954c5c955730954e667d334a7d4e30714d30715768614d68614e66614c5c61575261344c6100b95c00b94000a534009ccc0068bc0098b80060b800aea400689800669400649400667c0066600038605c9b5d5c995d5c9b4133b73952b9355c9b315c9b2d5c9d15364abd354abd344abd4c68b9304ab9574aa534309936689535689533689532689533687d344a7d3368611c526100b93800b73800b93400b6cc0068b800ae94006894006094006860005260005c0833a36d339b6d5cb35d25975d5ca5415bb9395ca5393305395cb3355bb33552a1355c9d351c93355c9d311c93315c9d2d57992d5ca5153305152e64dd376cd5376cd1516acd376cc9335cc92e6cc13664bd3564bd3464bd4c68b93764b93664b93464b90264b93462b93362b94c4ab9304ab92f4ab95700a53464995768954d68953462953362954c5e954b5e95325e95305e9535529534529530529534627d314a7d31467d25467d4d6861346261336261345261294c61336c09326c092e6409579201008c7c008c0800a51800a51400a47c00b94800b93800c570004c6000cb88005e98005e9400d9940098bc0096bc006ebc0064bc0064b800649800969400467c00dbb000af3000ab2c00a12c006acc0068c80068c400529400508c00927000526000ad57006ad30052a300ddb400b96400b76400b35c00b35800b94800b74400a54400b94000a54000a34000b33400a13400af30009b3000af24009b24009924009310006cd4006cd0006ccc006cc80054a4006c94007e0800ae00009200008800005400005200004e0000b96f00b96700dfb800ddb400dbb000d99400cb8800c57000bb7000b96c00b96400b76400b95c00b35c00b35800b94800b74400a54400b94000a54000a34000b73800af3800a53800b33400af3400a53400a134009d3400af3000a130009d30009b3000ab2c00a12c009d2c009b2c00992c00af24009b2400992400a51800a514009d14009714008d14009310007ef8007cf00078e4007edc008ad8006ed800a2d4006ed4006cd400aed0009ad00098d0006ed0006cd0006ad0009ccc009acc008acc006ccc006acc0068cc006ec8006cc8006ac80068c80066c80072c40068c40066c4006cc00098bc0096bc006cbc006abc0068bc0064bc0060bc0098b80066b80064b80062b80060b8005eb800aea4006aa40068a40060a40054a4006898006498005e98005298004e98009694006694006494006294005e94005c94005294004c94004a9000628c00508c004a8c00488c00a47c008c7c004a7c00467c003e78009a70009870009270005270006660006260005c60004c60004a6000386000305c002e58002c48002440003c34002034003028001a1800de0c00140c009c08008c08008a08007e08006e08006c0800660800640800ba04000c04009200008800005400005200004e00 2 70) (.M 0 0 2 251 (.L 1476 0x5e38255e042500bc240038240012080215795e14715e04715e3a291c3a295e04295e10251c10250210251c06250206255e3a211c3a215e04211c3a0d1d140d02140d0a3a09083a09033a0900bc7400bc28003a28003a20003a0c00bc08003a080038085e36750236755e32755e2a755e00755e36710236715e00715e6e6d5e006d5ea4651d54292a30295e2a291d54212a28211d540d2a300d1b6e091b6c095e6a091c6a090a6a09036a095e66091c66090a66090366095e62091c62090a62090362091c5c095e2a091d00095e6e01026a01026601025c013736015e2a0100bc7000bc6c006e6c006c6c00bc6400a46400546000bc54005450006a08006608006208005c08002a08001008002a005e30d55e30cd5e30c55e2c71375c6d372e6d362e6d5e2c6d5276655e6e65526e655e30655e6e612a38615e52555e28555e6e512a38512a38292a38211d14212a380d354a09334a09314a092e4a095e30093530093330093130092e30091530090a30090930090830090330095eb8015cb2015c4e011b3a01153a01003a28003a08003a0000a4ec00bcdc00a4dc006eb800bca400b89c005470003a7000386c00a464006e6400365c003858003658004a0800300800140800b200357779337779317779004f7937a34919a3495eb8ed5e30ed5230ed5e2ced5e30dd5230dd5e1edd5e30d55e2cd55e30cd5e2ccd374ab93730b95e2ca55eb89d5e769d5c769d5c6e9d026495513065373065516e610264611b6a5d1b6a591c5259352e595e2c555e2655374a3d37283d026429327e095e76015c7601594e0100bcec00b8ec00b8dc00a2dc00bcd400bccc007ec800bcc400b89c00b29c006e9400bc6000a46000a260006e60006a5c00bc5800525800bc50006e5000485000bc4c00bc3c002a0837b97935b97933b97931b97929b9791cb9791bb97918b97916b97914b97913b9790fb97937b77135b37127b3711cb37113297118a3495eb8ed5c30ed516add5c30dd1760d5594cd55c30d55c30cd3f6ec95c30c55e30a55c30a559549d594c9d595499376a953768953764955c307137686d5c306d37306d373065516c61376c61376a613768613764615160612946591546595c2e59235255232855022855376c513764512452512352515c30515c303d18700914700915280900b6dc00a2d800a2d4006ed4006ed0006ec800a2c000b2a800b8a4006e9c00b29800529000528c00bc7000b87000b27000bc6c00b86c00bc6000b860007060006c6000b85c006e5c006c5c00605c00b858007050006c5000300800280800120829a5791ca5791ba57918a57929b37118b37114b3711731711431710f31712ab76526b7651cb76518b76518a54536a14535a14530a1451430e15b4cdd1430dd5060d9515cd91430d9595ed5374cd55930d5374cd1024acd374cc9024ac5506ac1515cc11730c1024ab95b4ca95e4aa55c4aa55c30a5374c9d5952995930995e78955c7895296a91296a8d35488d5c30715b30715230715c306d52306d374c655c78615c6c61306c615b52615952615c4c615b4c61384c61374c61364c61384a615b18615c785d374c5d364c5d5c7859595251384251020625257009184c09144c0900bcf000b8f000a0d800a0d400a0c0006ac000b2bc00a2b800b6a400b2a400a4a400b89800b698007098006e98006c98007094006a9000708400a47000a46c00a46000b630004c080006083cb9792fb76529b76529b7491cb7491bb74918b7492ea1455c6cf15c4af15c4aed505cd93c4ad9246cd55064d55c5ed55c4ad55c4acd5c4ac5515cc1505cc1355cc15c6cbd516ab95064b95b4ca95b4aa55b30a55c4a995b4a99384a99374a99364a993830993630995c6c955b6c95376c95386a953868953864955b4c95386485386a61386861386461364a613b30593864513642515b5e31037609354a09264a0900b8d80070d40070d000b8cc00a0c80070c800b8c400b8bc00b6bc00a2b8006ab800b69800b89400b694007694007094006c94006c90007084006c8400b67000b66c00b66000766000760c004a0836b77133b77131b7712fb77125b771329b41214ae1214ad9385ed5375ed5025ed5385ed1375ed15b4acd385ec9375ec95b5cc55b4ac55b6cbd5b6abd5b5cbd5b6cb95b6ab9516ab93662b9355eb95b4ab9514ab9354ab95b4aa559769d5b6a99385e995b6c955b6a95516a95385e95375e95365e95355e953b5295365e91355e91355e8d3662855b30715b306d5b6a61516a61354c613b3861354c5d3c305d354c593c3059361e5136623d3b380d2f7009355e09255e093b4e01354c0100b6d800a0c8009ac8006cc40070bc006ebc006cbc006abc0076a400769c006a9800789400767000766400786000785c007858006c3c003030005e08005c082e656d2faf652aaf6526af651caf6518af653299413299355b6ad95b6ac94c4ac9365cc5385cbd375cbd365cbd025cbd364abd354abd386cb9376cb95b7aa9574ca93b4ca55930a53b30a53b4c9d365c993630993530993c6a95366a95365c953b4c95354a913658853b4c715730713b3071365c6d3b4c653c6a61366a61365c613b4c613c6a5d35305d3c6a593b4c59353059365851365c3d36583d1860313b160d2e6c0900b6d400aebc006cb8006cb0007aa8006aa400b29800ae98007698009894006a94005894006a70005c6c00b26000ae60006a60006060003a54005e3000762c006a28006a0c006a0035b57135b56d505cc15968bd5768bd3660b93660b13d30a95b4aa53b4aa5354aa53530a55968995768993b68995752995730993b68955b66955166953566953c64953664953564953464953364953164952c6495345e954c5c95356691334a9135668d334a8d366485316485324a853536713b3071353071333071366a6d2e686d5968615768613b68615166613d66613566613d64613c6461366461356461346461336461316461575261344c61304c6135665d33305d3566593330591d54553664513230512f4c313b682d3566293564293364293164293b680d35660d35640d33640d31640d34160d35660115540133300100b4d40068bc0098b80060b80060b000aea400689800609800669400649400669000668c005c70006c6c006a6c00686c00666000646000386000665c006658005454005254003850004c3000682c00662800642800382800382000660c00640c00380c005c00002a0029af655a68d53b62cd5b66c5364abd354abd344abd5068b94c68b9304ab9305cb1304ab13042b1574aa5304a990c4a993630993530993430993030993c6895366895356895336895326895336891344a9133688d344a8d2e687136306d35306d34306d3d68613c68613668613568613368613268612a52611c5261304a6133685d34305d3368593430592a28552928550028552914552a52511c525125603134062d3568293368293268291c52292930291c522129282135680d33680d32680d1c520d29300d2e680118520114520100b4d000b6cc0076c40068b80064b000ae9400689400609400589000608400686000526000525000682800680c377f79027f79377f71367f713da36d35a36d33a36d339b6d329b6d319b6d2e9b6d377f6d367f6d359b69349b69359b65349b652f975d25975d5eb949377f45367f45307f45369b41359b41349b41309941367f41307f415bb3355ab3355aa13557992d5eb8fd5bb8fd5ca4fd51a4fd50a4fd5ca4ed5c7eed527eed2c5cd93c66d1516acd3d6acd4d68c94c68c94c5ec93c5cc9335cc94d68c53b68c54d5cc51c4ac5356cc12e6cc1214ac13664bd3564bd3464bd5068b94d68b94c68b94d64b93764b93664b93564b93464b91c64b93c62b93462b93362b94c4ab9304ab92f4ab91c4ab9004ab9325cb1304ab11430a95900a95700a93b54a53b4aa51430a55900a55700a5366499356499346499305e992e5e993b54993754992e30990c2c995768953b68953c62953462953362954c5e954b5e95325e95305e95365295355295345295305295346291295091314a912f4a912c4a9134628d29508d314a8d2f4a8d365285305285294a853268713168713b54712552713130712e307135666d34526d34306d2e306d3b4e653b68613c62613462613362613d5261365261355261345261305261324c612a4c61294c6134625d31305d26305d3b6859346259294c593130592630592a4c552944553652512930512630511c305134642d3b542d2a4c2d3462293362293552293452292930291c2a25182a252930213b680d34620d33620d35520d34520d32160d3b7e095992015792012654012552012e300114300100a4fc00a4dc00b94800c570004c64004c60004c54004c2c00cb88005e98005e9400445400542c002a28002a2400160c00120c005a8b005a57005e2f005a2700d9940098bc0096bc0070bc0064bc0064b80064b400649800969400488400642c00dbb000af3000ab2c00a2fc00a0fc006acc007ac80078c8006ac80068c80068c400529400509000508c00526c00526000520c003a0000040000ad57006ad30052a300ddb400b96c00b96800b76800b96400b76400b56400b35c00b35800b94800b74400a54400b54000a54000a34000b33400a13400af3000a130009b3000b32400af2400992400931000b8fc00b6f400b8ec0078d80078d4006ed4006cd4006ed0006ec8006cc8006cc40054a4005498006284005470004a70004c6400623c005c3c004a3c007e0800b20000ae00009200008800006a00006800006600005400005200004e00004c00004a0000300000b96f00b96b00b967002c6600dfb800ddb400dbb000d99400cb8800c57000bd7000bb7000b96c00b96800b76800b96400b76400b56400b35c00b35800b94800b74800b74400a54400b54000a54000a34000b33400a13400af3000a130009b3000ab2c00992c00b32400af2400992400931000b8fc00b6fc00a4fc00a2fc00a0fc007ef800b6f400a2f400b8f0007cf0007af000b8ec00b2ec00a4ec007eec0078e400b6dc00a4dc00a2dc007edc0070dc00b6d800a2d800a0d8009ad8007ed80078d80070d8006ed800b4d400b2d400a2d400a0d4009ad4007ad40078d40076d40070d4006ed4006cd400b2d000aed000a0d0009ad00098d0007ad00078d00076d00070d0006ed0006cd0006ad0009acc0078cc0076cc006acc0068cc009ac80098c8007ac80078c80070c8006ec8006cc8006ac80068c80066c8009ac40078c40072c4006cc40068c40066c40064c400a2c000a0c00098c0007ec0006cc0006ac00098bc0096bc006cbc006abc0068bc0064bc0060bc0098b80078b80066b80064b80062b80060b8005eb80064b40060b0005cb000b2a800aea8007aa80076a8006ea800b2a400aea4007aa40076a4006ca4006aa40068a40060a40054a40052a000769c006e9c00549c007098006c98006a98006898006498006098005e98005c98005498005298004e98009694007894006694006494006294005e94005c94005894005294004c94006290005e90005890005290005090004a9000628c005e8c00528c00508c004a8c00488c005288006284005884004a8400488400467c003e7800547400b27000ae70007670006a70006870006670006470006270005c70005470005270004c70004a70003a7000686c00666c005c6c00526c003a6c00386c007664006e64004e64004c64003a64007860006660006460006260005c60004c60004a6000386000366000326000625c004c5c00365c00305c00bc58006258004c58004658003858003658003058002e58005254004c54004454003a54003854003054002c54005850004850004650004250003850003050002a5000bc4c002a4c00284c002c4800264800244000bc3c00b83c00623c005c3c00583c004a3c00303c00283c003c3400203400b630006030005e30003030002c3000682c00642c004c2c006628006428006228003028002a28003824003024002a24003020002820001420001220001a1800de0c00660c00640c00620c00300c00160c00140c00120c00100c00bc08007e08007008006e08006c08006a0800660800620800ba04000c04009200008800006a00006800006600005c00005400005200004e00004c00004a00003a00003800003600003200000400 9 94) (.LM 83 0x7cb83e64b93e4ab93e5e95007cc8007cbc3e5cc93e4abd3e62b9007cc4007c943e6cc53e7895006cc4007894365cc53c6a95006cb8006a943660b9356695006acc0060b80066943574cd304ab93374950074cc0074940060943a7ad53a62cd3e74c53664b93a6295305e953e52953a5295355295305295005e940064bc0064b80074c80074c4007ae8005294007cf4007cf00054a4005400004e000080f8007ce80078e4007cd8007ad40078d4006cc80072c40066c4006cc00060bc0062b8007ca40074a4006aa40060a4004e98006294005c94004c94004a9000488c00467c003e78004a60003c34003028001a1800140c008008000c04 46)))) (.M 0 0 0 251 (.LM 75 0x74483a64493a2c490074580064483a3459325a49007468005a483a2c693a2e592d5e4900745c005e483a365d2f444900746c0044483a2e6d3a305d224c49007460004c483a5e613a3861322c492f2c49262c49262a49004c54005e98005e880064bc0064b40074c80074bc007ae8007cf4002c480080f800386000365c003458008008007008006e0800386f00386b0070d8006ed8006cd4006ad00068c80064b4005eb4005a88004c88007470003a70005e6000305c006458005e58004c58002e58004454002c48002a48002440002034002a24001a1800120c000c04003a00 18) (.LM 79 0x807c406c7d36467d006c8c367c8d007c8c3e3e8d007c7c3e6a8d3e6a7d35467d006a8c357a8d007a8c3d528d00528c3d748d29748d00748c3a3e8d00747c3a647d00647c325a7d005a7c2d5e7d005e7c3d68a53a5e8d32467d2f467d2f447d005e880064bc0064b40074c80074bc007ae8007ad000467c007cf4007cd400508c0052a30080f80080d80054a4008008007008006e08005400004e00007cd80070d8006ed8007ad4006cd4006ad00068c80064b4005eb40074a40068a4004e98004c94004a9000648c005e8c00488c005a8800467c00447c003e78004454003c34002a24001a1800120c000c04 31)))) (.M 0 0 3 254 (.M 0 0 0 251 (.M 0 0 2 254 (.L 101 0x365a85006cb4006c843642b5365885362885364c51006cb0006c983660b1362e990060b0006c5c3042b1366a5d006084006a5c004c5c004c5030528535665d35365d26285d264251005284004c84006a6c00665c265e852f588529288535306d35686133685d34305d005eb00068600052503664b12f64b1305a85345c613438612944512938511c305100386000365c00305c002e58002c48002440002034001a10000804000e04000a04005e98005a84004450001c1c001c14005a8b0064bc0064b40064b0002238002647006acc0068c80068b8002c4c006ad3006cd400345800386f00386b006ed8006ad00068cc006cc80066c4006cc00060b40062b0005cb00060a4005288005884006870005270003a70005c60003660004250003050002e5000282000100c006e08003a00 33 54) (.M 0 0 2 251 (.L 101 0x365a85006cb4006c843642b5365885362885364c51006cb0006c983660b1362e990060b0006c5c3042b1366a5d006084006a5c004c5c004c5030528535665d35365d26285d264251005284004c84006a6c00665c265e852f588529288535306d35686133685d34305d005eb00068600052503664b12f64b1305a85345c613438612944512938511c305100386000365c00305c002e58002c48002440002034001a10000804000e04000a04005e98005a84004450001c1c001c14005a8b0064bc0064b40064b0002238002647006acc0068c80068b8002c4c006ad3006cd400345800386f00386b0070d8006ad00068cc006cc80066c4006cc00060b40062b0005cb00060a4005288005884006870005270003a70005c60003660004250003050002e5000282000100c007008003a00 33 54) (.LM 145 0x74b43a1ab52d3c352d0c352d3e19005a7c003e78003c34003e181e44351f4c19004434004c182274352674190074340074183a22353a22190074443a62450062443120450062403a204531744131264100624c00744031244d3a264100749800748800744c0062483a24993a24893a244d3174490074483a2c490074583a34590074683a2c693a2e59005a7800447800745c1e3eb52d5e7d2d20792220793a365d2d4441005e7c004c7c00746c0044480044401024890d24892f247d26247d3a2e6d3a305d2f4c49224c49261c19007460004c48001c180e1e992f427d3a5c613a3861312c49262c4926284922264126283d0e081900386000365c00305c003458002e58004c50002c48002648002640002440002234002034002218001c10001a10000c10000804005e98005e84000e04000a040064bc001c1c001c140074c80074c40074b8002238002647007ae8002c4c007cf400345800386f00386b0080f8005eb40062b0005cb0005a88004c8800588400427c003e78007470003a70005c60006258004c5800425000444c003e48002848003c4000224000283c001e38002434002820001a1800100c008008003a00 45))) (.M 0 0 0 253 (.M 0 0 2 254 (.LM 36 0xe04000a04000804001c1c001c14001a10002238002034002647002443002c4c002c4800305b004c60262861264251004c84265e852f5885005eb02f64b1005e980064bc0064b00068c8006ad3006cd4006ed8004e9800588400425000305000282000100c006e08004e00 1) (.M 0 0 2 251 (.LM 36 0xe04000a04000804001c1c001c14001a10002238002034002647002443002c4c002c4800305b004c60262861264251004c84265e852f5885005eb02f64b1005e980064bc0064b00068c8006ad3006cd40070d8004e9800588400425000305000282000100c007008004e00 1) (.M 0 0 1 254 (.LM 383 0x78483c66493c34490066480034483372491a72490078cc0072483c7acd3d74cd3c74cd3974cd3c7469397469396249392049391a49390849396241395c41391a41390841396235395c35390835396211395c11007acc0074cc0072c40072b8007468006248006240006234005c34006210005c103d62cd3a62cd3d74c53974c50d20c50420c53974b93a2e693158493174412e7441315c41315841314a412c24413174352e74353158352c24352e20353174112e74113158112c24112e20110062b8007ac40074c40074b800745c005848007440005c40005840004a400074340058340074100058100d20e90420e93d58c53a58c53a42b90d20b10420b13a285d315c492c5c49392e49312e492c2e492c20493a5e412c5e412c5c413a4c41314a412e4a412c4a41313e412e3e41253e412e24412c3c352e24352e2411007ab00074b00062b000748400627c005c7c004a7c005878007868007268007450005c48002e48005e40004c400d20b90420b93d5eb13a5eb1315eb11e3eb13a5e993a5e852f58852c5e7d31247d2e247d25247d2e207d25207d2c20793c7a693d36693c2e69392e693c725d3a5e512f58512f4251314a492e4a49174a492e42493a5e412f4c412f42412e42412c42412f3e41263e41252441212441005e7c007abc0074bc005eb0005e84005c84005e7c004c7c007a6c00725c004a480042480042402f42b11242b11024952f4c852e4c851024852f247d26247d25247d26207d3d306d3a2e693d746139745d3a305d174a512f4c492c4c49214c49252849262441005898004c84007460004a50004c483d74bd3164bd2e5e991f40992c28991024991f40952e58852628852646812546812626812f427d2c427d26247d3d666d3d66693d74613a5c613d4c613a4c613c5c5d3a5c5d395c5d3c4a5d394a5d314a5d2e4a5d2c4a5d2f4c51254c5126305126284d314a492e4a492c4a49214a493146492f46492e46492646492546492c28492628492128492c3e41213e411f3c41121a11004c60004c50005e98005e840064bc0074c80074c40074bc0074b8007498002010001a10007ae8007acc003e78003e40003c40003c34003e7b007cf4004c8c004a8c00468000467c004c60004a5c004648004c97004c8f0080f8007cf4007af0007ae80078e80078e40074e40078cc0074cc0072cc0074c80072c40066c40064c4007abc0074bc0064bc0062bc0078b80072b80062b8005eb80062b0005eb0005cb0007a98007498005e98005c98005898004e98007894007294006294005c94005894004c9400628c005e8c005c8c004c8c004a8c005c84005884004c84004a84004c80004a8000468000587c004c7c004a7c00467c00427c00407c003e7800666c007468007268006668003668005c60004c6000366000625c005c5c00585c004a5c00345c00305c002e58005850004a50004250003050002e5000404c00284c007848007248005848004248003e48003448002e48002c48002848002648007440007240003e40003c40002440007434007234003c34002434002034002820007410007210002410002010001a1000100c008008000804004e00 18) (.M 0 0 1 251 (.LM 606 0x78483c66493c34493326491a2649331a49334835241c3500669000664c00344c00664800483800483433229133724d1a724d337249242e39242e35171c350078cc00724c007248004844002e383c7acd3d74cd3c74cd3974cd3c746939746939624d39224d391c4d396249392249392049391c49391a49337445396245395c45242e45391c45396241395c41391c41391a41396239395c39175c39393039337435396235395c35175c35007acc0074cc0072c40072b800669000746800664c00624c006248006644006244002e44006240006238005c38003038006634006234005c343d62cd3a62cd0d62cd3d74c53974c50e22c50d20c53974b93346913326913a2e69244a5d0e225d0d205d33584d31584d315849317445315c45335845315845314a45174a453930452e2c453120453174412e7441177441315c41315841314a41174a41317439185e393158392f2c392e2c392e2239311a393174352e74351774353158352e2035004a5c005c94005c5c0062b8007ac40074c40074b800668c00745c005e58005c5800584c005848007444005c44005844004a44003044007440005c40005840004a40007438005e380058380074340058340e22e90d20e93d58c53a58c53a42b90e22b10d20b133588d0e22613a285d2f26592e26592f2259315c4d2c5c4d392e4d312e4d2c2e4d2c224d315c492c5c49392e49312e492c2e492c22492c20493a5e452c5e452c5c453a4c45184c45314a452e4a452c4a453140452e4045254045252c452e26453a5e412c5e412c5c41255c413a4c41314a412e4a412c4a413140412e40412540412e24412e26392f22392e2435007ab00074b00066b00062b000588c007484006280005c80004a80007868007268004a58007450005e4c005c4c002e4c005c48002e48005e44004c44005e40005c40004c40005c340e22bd0e22b90d20b93d5eb13a5eb1335eb1315eb13a5e99102c992c408d3a5e852f58852c5e813126812e26812526812e22812522813c7a693d36693c2e69392e693c725d11265d0e265d10245d0d245d2e26592526593a5e512f58512f4251314a4d2e4a4d174a4d2f424d2e424d39304d2f304d314a492e4a49174a492e42493a5e452f4c452f42452e42452c42452f4045264045262c452526453a5e412f4c412f42412e42412c42412f4041264041252441007abc0074bc005eb0005e84005c84005e80004c80007a6c00726000725c004c58004a4c00424c00304c004a480042480042440042402f42b11342b11242b11126951024952f4c852e4c851126851024852f26812626812622813d306d3a2e693d74613974611126610e266139745d3a305d2f2659262659174a512f4c4d2c4c4d214c4d184c4d25284d2c4c49214c49252849262645262441005898004c84007460004a50004c4c00484c004c483d74bd3364bd3164bd335cbd2e5e992c28991126991024992c428d2c408d2e5885234a852628852646812546812f42812c42813d666d3d66693d74613974613a5c613d4c613a4c612f4c61392e613c5c5d3a5c5d395c5d3c4a5d394a5d314a5d2e4a5d2c4a5d122c5d102c5d0d2c5d2f4c592e4a59263059252e592f26592e26592f4c51254c512630512f4c4d314a4d2e4a4d2c4a4d214a4d31464d2f464d2e464d26464d25464d24464d242c4d1a2c4d182c4d172c4d2c284d26284d21284d314a492e4a492c4a49214a493146492e46492646492546492c28492628492128492326492c4045214045242c45182c45172c452c4041214041202241242c39182c39172c39004c60004c50005e98005e840064bc0074c80074c40074bc0074b8007498007ae8007acc004044003c40003c34003e7b007cf4004c8c004a8c00488c00468000467c004c60004a5c004c58004a5800485800464c002c48002c40002c34004c97004c93004c8f0080f8007cf4007af0007ae80078e80078e40074e40078cc0074cc0072cc0074c80066c80072c40066c40064c4007abc0074bc0066bc0064bc0062bc0078b80072b80066b80062b8005eb80066b00062b0005eb0005cb0007a98007498005e98005c98005898004e98007894007294006294005c94005894004c94004a9000628c005e8c005c8c00588c004c8c004a8c00488c005c84005884004c84004a84004684005880004c80004a8000468000428000467c00666c007468007268006668003668007260005e60005c60004c6000366000625c005c5c00585c004a5c00485c00345c00305c005e58005c58004c58004a58004858003458003058002e58005850004a50004250003050002e5000584c00464c00424c00404c00344c00304c002e4c002c4c00284c007848007248005848004248002e48002c48002848002648004044003044002e44002c44002644002444007440007240003c40002e40002c40002440002240003038002e38002c38002638002438002238002038007434007234003c34002e34002c34002434002034001c34002820001c1400100c008008000a04004e00 18) (.LM 539 0x72a000505c3948a1391ca1392291392091281c5d242241392e39007244004844007240004840002e383948a1391ca139269139229139624d39224d391c4d396245395c45392e45242e45391c45396241395c41392e41242e41391c41391a41396239395c39175c39393039396235395c350072c40072b800729000624c006244002e44006240002e40006238005c38003038006234005c343974c50e22c50d20c53974b93948a13974913a4a9139745d284a5d244a5d0e225d31584d397445317445315c453158453a4a45314a45174a453a30453930452e2c453120453974413174412e7441177441315c413158413a4a41314a41174a413a3041317439185e393158392f2c392e2c392e2239310e393174352e74353158352e203531741d3a1c1d3a1a1d004a5c005c94005c5c0062b80074c40074b800749400745c005e58005c5800584c007444005c44005844004a44003044007440005c40005840004a40003040007438005e380058380074340058340e22e90d20e93a58c53a42b90e22b10d20b1282c953a28950e22613a285d2f26592e26592f2259315c4d2c5c4d312e4d2c2e4d2c224d3a5e452c5e452c5c453a4c45184c45314a452e4a452c4a453140452e4045254045252c452e26453a5e412c5e412c5c41255c413a4c41184c41314a412e4a412c4a413140412e40412540412e24412e26392f22392e24350074b00062b0005ca0007484006280005c80004a80004a58007450005e4c005c4c002e4c005c48005e44004c44005e40005c40004c40005c340e22bd0e22b90d20b93a5eb1315eb12e42a13a5e99102c993a5e953a5e913a5e852f58852826853126812e26812526812e228125228111265d0e265d10245d2e26592526593a5e512f58512f4251314a4d2e4a4d174a4d2f424d2e424d39304d2f304d2e4a49174a492e42493a5e452f4c452f42452e42452c42452f4045264045262c452526453a5e412f4c412f42412e42412c42412f40412640412524410074bc005eb0005e84005c84005e80004c8000726000725c004c58004a4c00424c00304c004a480042480042440042402f42b11342b11126951024952f4c852e4c851126851024852f26812626812622813974611126610e266110246139745d3a305d282c5d2f2659262659174a512f4c4d2c4c4d214c4d184c4d28484d25284d214c49184c49252849262645262441005898004c84007460005058004a50004c4c00484c004c480050383164bd2e48a12e5e992c28991126991024993a5c952f4c953a5c912f4c912e4a912e58852628852646812546812f42813974613a5c613a4c612f4c61392e61122c61102c613a5c5d395c5d394a5d314a5d2e4a5d2c4a5d122c5d102c5d2f4c592e4a59284859263059252e592f26592e26592f4c51254c512630512f4c4d314a4d2e4a4d2c4a4d214a4d28484d31464d2f464d2e464d26464d25464d24464d242c4d182c4d172c4d2c284d26284d21284d2e4a49214a492e46492646492546492628492128492326492c4045214045242c45182c45172c452c4041214041202241284839283c39242c39182c39172c39004c60004c50005e98005e840064bc0074c80074c40074bc0074b8007498001a1c007ae8004044003c40003c38003c34003e7b007cf4004c94004c90004a90004c8c004a8c00488c00468000467c004c60004a5c004c58004a5800485800464c002c48002c40004c97004c93004c8f0080f8007cf4007ae80074e40074c80072c40064c40074bc0064bc0062bc0072b80062b8005eb80062b0005eb0005cb00072a0005ca0007498005e98005c98005898004e98007294006294005e94005c94005894005094004c94005e90005c90005090004c90004a9000628c005e8c005c8c004c8c004a8c00488c005c84005884005084004c84004a84005880004c80004a8000468000428000467c005078007260005e60005c60004c6000625c005c5c00585c00505c004a5c00485c00305c005e58005c58004c58004a58004858003058002e58005850004a50004250003050002e5000584c00464c00424c00404c00304c002e4c002c4c00284c004248003048002e48002c48002848002648004044003044002e44002c44002644007440007240003c40003040002e40002c40002440002240003c38003038002e38002c38002638002238002038007434007234003c34002434002034002820001c1c001a1c00100c008008000e04004e00 40))))) (.M 0 0 1 247 (.M 0 0 2 254 (.L 101 0x6bd47100d67000d4706b3a716a2e7100d67400d45c00385c6b06751c525d6a305d00d46000525c003a0c6a4c61294c5d1d540d1d120d2a100d00d498004c60004c5c003a240054206a069926286126285d2642511d10252a38211d38212a2a2126420d004c84005454003820265e852f588529505d2a28552a52511c5221292821005eb000505c0052502f64b1282c5d2944512930511c2a21005e98004450002a2000120c005a8b005a57005a270064bc0064b40064b00068c8006ad3006cd40052600050580052a300d7a8006ed80054a40052a0005298005288005884005474005470005270003a7000386c00366800305c003458002e58003854004250003050002e50002a50002c4c002644002238002820001220001c1c00d60c00d40c00420c00100c006e08000e04005400 28 107) (.M 0 0 2 251 (.L 101 0x6bd47100d67000d4706b3a716a2e7100d67400d45c00385c6b06751c525d6a305d00d46000525c003a0c6a4c61294c5d1d540d1d120d2a100d00d498004c60004c5c003a240054206a069926286126285d2642511d10252a38211d38212a2a2126420d004c84005454003820265e852f588529505d2a28552a52511c5221292821005eb000505c0052502f64b1282c5d2944512930511c2a21005e98004450002a2000120c005a8b005a57005a270064bc0064b40064b00068c8006ad3006cd40052600050580052a300d7a80070d80054a40052a0005298005288005884005474005470005270003a7000386c00366800305c003458002e58003854004250003050002e50002a50002c4c002644002238002820001220001c1c00d60c00d40c00420c00100c007008000e04005400 28 107) (.LM 529 0xa220002e20518c21177821176621513a21463a2151302146002100a274008c7400a26000785c00665c008c00177cf1177ccd3e78cd3c72cd513875463875517e71467e71517261517e213358215138213f3821467e013f3801003020004a60005c940062b80066b00072cc0072c40078e40078cc007cf000a2e4007ccc00a270008c70007e703e36f15136e55130e53e36cd5136714636713f3671517c6d467c6d3f7c6d517c61513661517c213f7c215136213f36213e3621007ccc00a26c008c6c007e6c007c6c00a260007c6000a220007e20007c20083745082efd082ef93e2ecd517c6d462e6d3f2e6d3e2e6d517c613e2e613c365d173621008c5c007e5c007c5c00365c467a5d3f7a5d3e7a5d1b7a5d007a5c3d2c5d007a583d74590074583a265900744c3a26593a684d00684c3a225934644d322c4d3a224d34224d3a6845346445322c4500645800644c00684432225932224d34644534364500644400364432225932224d325e453a52453452451b5245005e4400524434364d32364d3a304d3452453252452f52452f42453a404534404529404500748000688000528000364c00304c0042441100853a268134268129268129228111266d3a524d34524d1b524d18524d29264508280111260100524c0038200036200042000028000026000028853d36593236593a524d34524d32524d34464d29464d1c3a211b3a21134601143a01083a0100688c00528c003658003a50003a20004600342c8d292c8d29268d002885292c81292281132c6d112c6d3a52593452591b52591d5451292c4d324c452f4c45292c451d54212a2821145401232c01132c01112c01005258005450004c44002c0029268d00268d292281517a71294c592a3851294c4d262c4d002c4d294c453240452f4045264045262c45002c452a3821164c01006480005e80004c80007a7000786c007260004c580038500038200028853226812f26812626812622813d36713e7a6d3c7a6d3e74613974613d505d33505d3a30593226592626592a52511d52511c5251324c4d2f4c4d2626451c5221292821145201007a6c00746000505c005250004c4c3f8d453e8d4539754551a519517ae9144ca9144ca52348a52048a51126a53d66a11126992950912646812f42812938754600752a00752900751400753f54713d3671517a6d3e746d3d746d3c746d39746d33686d3d666d3c666d3e526d3d526d3a526d34526d32526d3e74613974613a5c61395c613e52613a5261282c5d3d66593a52593252592652593450593350592950592046592930511d30511c30513a5c4d294c4d32464d2f464d2e464d26464d1b2c4d182c4d26284d2140451b2c453368213358213452212930211c3a0113280111280100a518004c5000b748005e98005e8400c36c00a318008cfc008cf8008cf40064bc0068a4008c0000c31b00c9840074d00074c80074b80074a400745800404400cd90007ae8007acc00488000468000464c00d19b00d5a000a31800a2fc00a2f8007ef4007cf4007cf00052a000509000508c00526c005260005058003a20003a00002c000028000052a300d7a800d5a000cd9000c98400c36c00b74800a54400a34000a134009b3000992400a51800a31800931000a2fc008cfc0080fc00a2f8008cf80080f8007ef800a2f4008cf4007ef4007cf4007cf0007af000a2e8007ce8007ae80078e800a2e40078e40074e40074d00078cc0072cc0068cc0074c80068c80072c40066c40064bc0072b80062b80066b00062b0005cb0007ea8007ca4007aa40074a40068a40064a4005ea40054a40068a00066a00052a0006498005e98005498005298005c9400529000509000648c005e8c005c8c00528c00508c004c8c00488c005884005280004c80004880004680004280005474005274007a70005470005270003a7000786c00746c00726c00686c00666c00646c00526c003a6c00386c003668007260005c60004a60003a6000386000366000505c00365c00305c006458004c58004658004058003658003458003058002e58004250003a5000385000305000464c00404c00364c00304c002c4c00284c004044003644002c44002844002644002238007820006620005820003620003020002e20002820001c1c00d60c00100c008c08008008007e08000e04008800005400005200004c00004600004200003a00003800 8))) (.M 0 0 1 254 (.M 0 0 2 254 (.LM 516 0x1200098801093a01003a00003a7000386c00365c0088241b6a5d442a25006a5c0088541593111760d500605c0092541599251730c1306c61364c61495a550072d4006ac00092b4006c980098542d99253958d5355cc13558c14c64b53642993628994c64553642510098c8006ab8006ab0006c843978d54c28c94c12c93558b93542b94c12b5355ab13542b1365a85355a854c12550078d40078e40072c40062b80060b8006cb4006ab40064b4005c84009850009824304ab93028b93658b53642b53542b53242b5365899362899366a853668853268852e68853658854c12554c0655366a513668513064513658514c06514c52254c06254c520d0064c0006cb00098a4006094006a84006884006060006a50006850006050003a2400520c0901113258c13028b93642b53660b14c4aa5305295303095366085305885354c85344c85352885342885304c6135285d4912554412554c5c51305851354c51344c51304c513044514954254454251d542529120d0954010060b0006a98006898006098005294006088006454005c500092240088240054240052240012004944b53042b13042993630993530993430993028992c2899293095495489494c892a4c89304289302889262885366a61294c6135305d3210553664513564513464512e64513042512630512a4c254910254410252a10252910250010252906254952214452212a522129100d085201009298005498009894006084006a60004c60006450004c50006424003a240064200052201501250801251501110801114c5e95305e954c5c9536528535528534528530528535666136646135646134646133646126286135665d3664513564513464512642513230511d10253206251d3821492a21442a212a2a21292a2132142132140d082a010098b80068b8005e94005284004c84006a6c00666000646000665c009254008854005454005254006428003820002a004c64b93564b93464b93064b92c5e992f4295265e852f588529288535306d36686135686133686132686133685d34305d4928554428552a28552928550028552910554952514452512a52513268292928252906251c522129282129280d1452010064b8005eb00058980068600052500068282d01252601252201251401251401113966d54c68c93362c9356cc1326cc12c6cc13258b93664b53564b53664b13564b12f64b14c00a53664993564993464992c6499305e99305a89305a853258852e588535666d345c61335c61355261345261305261322861345c5d2944553258512e58513552513452513052514944514444512a4451294451363051293051345c29345229293029321029294425142a252906251406253258212930211d2a211c2a210906214c9201004c50004c24005e98005a88005e84005a84004454004450005a24005424004424002a24002a2000120c005a8b005a57005a270064bc0064b40064b000649800645400642400640c006acc006ac80068c80068b8006ad30072d4006cd4006cc8006c6000526000520c0028000099240093100078e4006ed80078d40072d4006cd40098d0006cd0006ad00072cc006acc0068cc0098c8006cc8006ac80068c80066c80072c40066c40064c4006cc0006ac00064c00098bc0064bc0060bc0098b80066b80064b80062b80060b80098b40092b4006cb4006ab40064b40060b40072b00062b00060b0005eb0005cb0005ab00092a80088a80098a40092a40088a4006ca4006aa40068a40060a40054a4009298006c98006a98006898006498006098005e98005898005498005298005e94005c94005294009288008888006088005a88005488005288004c88005c84005a84005884005284004c84004a84004484005474005270003a7000666c00386c006660006460005c60004c60004a60003660005c5c00365c00305c002e58006454005a54005254004454003a54003854005c50005850004450004250003050002e50002a50002c48002440002034006428005c28003028006424005a24005224004c24004424002a24002824005820003020002a20002820001420001220001a10002a0c00280c00140c00120c00100c006e08000804009800009200008800005a00005400005200004c00004400003a00 0) (.M 0 0 2 251 (.LM 516 0x1200098801093a01003a00003a7000386c00365c0088241b6a5d442a25006a5c0088541593111760d500605c0092541599251730c1306c61364c61495a550072d4006ac00092b4006c980098542d99253958d5355cc13558c14c64b53642993628994c64553642510098c8006ab8006ab0006c843978d54c28c94c12c93558b93542b94c12b5355ab13542b1365a85355a854c12550078d40078e40072c40062b80060b8006cb4006ab40064b4005c84009850009824304ab93028b93658b53642b53542b53242b5365899362899366a853668853268852e68853658854c12554c0655366a513668513064513658514c06514c52254c06254c520d0064c0006cb00098a4006094006a84006884006060006a50006850006050003a2400520c0901113258c13028b93642b53660b14c4aa5305295303095366085305885354c85344c85352885342885304c6135285d4912554412554c5c51305851354c51344c51304c513044514954254454251d542529120d0954010060b0006a98006898006098005294006088006454005c500092240088240054240052240012004944b53042b13042993630993530993430993028992c2899293095495489494c892a4c89304289302889262885366a61294c6135305d3210553664513564513464512e64513042512630512a4c254910254410252a10252910250010252906254952214452212a522129100d085201009298005498009894006084006a60004c60006450004c50006424003a240064200052201501250801251501110801114c5e95305e954c5c9536528535528534528530528535666136646135646134646133646126286135665d3664513564513464512642513230511d10253206251d3821492a21442a212a2a21292a2132142132140d082a010098b80068b8005e94005284004c84006a6c00666000646000665c009254008854005454005254006428003820002a004c64b93564b93464b93064b92c5e992f4295265e852f588529288535306d36686135686133686132686133685d34305d4928554428552a28552928550028552910554952514452512a52513268292928252906251c522129282129280d1452010064b8005eb00058980068600052500068282d01252601252201251401251401113966d54c68c93362c9356cc1326cc12c6cc13258b93664b53564b53664b13564b12f64b14c00a53664993564993464992c6499305e99305a89305a853258852e588535666d345c61335c61365261355261345261305261322861345c5d2944553258512e58513652513552513452513052514944514444512a4451294451293051345c29345229293029321029294425142a252906251406253258212930211d2a211c2a210906214c9201004c50004c24005e98005a88005e84005a84004454004450005a24005424004424002a24002a2000120c005a8b005a57005a270064bc0064b40064b000649800645400642400640c006acc006ac80068c80068b8006ad30072d4006cd4006cc800526000520c0028000099240093100078e40070d80078d40072d4006cd40098d0006cd0006ad00072cc006acc0068cc0098c8006cc8006ac80068c80066c80072c40066c40064c4006cc0006ac00064c00098bc0064bc0060bc0098b80066b80064b80062b80060b80098b40092b4006cb4006ab40064b40060b40072b00062b00060b0005eb0005cb0005ab00092a80088a80098a40092a40088a4006ca4006aa40068a40060a40054a4009298006c98006a98006898006498006098005e98005898005498005298005e94005c94005294009288008888006088005a88005488005288004c88005c84005a84005884005284004c84004a84004484005474005270003a7000666c00386c006660006460005c60004c60004a60003660005c5c00365c00305c002e58006454005a54005254004454003a54003854005c50005850004450004250003050002e50002a50002c48002440002034006428005c28003028006424005a24005224004c24004424002a24002824005820003020002a20002820001420001220001a10002a0c00280c00140c00120c00100c007008000804009800009200008800005a00005400005200004c00004400003a00 0) (.LM 2016 0x700c38940d38040d0070080094e00070d8006cd4006ad00068c80064b40012b6005aa8004e2400940c2d04a92754252a2a252a04254a040d0064a8005454004e24005a080012080006082da4a915a4a9529ea9329ca94e3aa9153aa95204a94e04a93204a92d04a909049d4ebc7515bc7515a475529e754e8e755204754e04752a16555206552a042d27322552040d4a040d32d6092dd60909d60903d6096bd409039c093216092d1609091609031609009cc800a4b4009ea80068a800bc74009e74008e7400322400a40c009c0c00700c00d60800d408005408003a0800160800060832bdad2dbdad52b93d32a339038d394eb9190316e1522ab54f3aa9343aa9023aa94fa67547a67534a67515a4755e307547307538322d19162546d40d528c0d4e8c0d6bd40909d40903d40909c60932a8092da8091da6096a8c09638c09038c090b320900b93c00b93800bd7000d77800d17800bd4c00d51800c7180094e000d6c800a8c800a2c800d6b400a8b400a67400a474003a6000a45400322c008c0c00a808001608328fad2d8fad68a57968a3796b8f79328f792d8f79188f79158f796b8d795ea54d1da54d15bd495ea545328f39038f3938a72932d71d18d71d6bd51d6bbf1d6bd51963d5196b8f196a8f19638f19038f19544cc9514cc9542ab54706b5544499514499542a89512a895ece7552ce7515ce7553a475188c7552327552bc650ba4650b8e65470655272a25192a2563102547d60d4ad40d47d40d6bbe096b8e090b8e09548c0900d77800d17800d14800cf4800bd4800d52800d71c00d51c00c71c00bf1c00a91800a6e000ce7400a674009e74008e74008c7400a46400a85400a254004e5400325400a42c008e2c00c620008e0c008c0c00be08003a08158f9d08a58d68a3796b8f79688f79328f792d8f79188f79158f79688d7915bd5146a551028f5154c74968a349678f495e8f490b8f49678d495e8d4915bd451da73d6a8f296bd51d54c71d5fbd1d6aa51d63a51d03a51d68a31d6a8d1d688d1d638d1d6aa51963a51968a319678f195e8f195318e14738c96b30c95430c9472ab55428b515329d5430995428895334756732755e327547327546327502327547bc6546bc6515bc6538806552046515006547385554285547742d52062152d40d46100d5fbc0919bc096aa40915bc0100d54800c74800d14400cf1c00bd1c008ee800bcc800bcb4008e7000a66800ce6400bc64008e6400806400d66000a86000ce5400bc5400a85000a63000a420008c2000940c00bc08004e08003208189fad188fad028da9188f51148f51349f4d0c2d4d6aa34963a34908a34903a34968934503a339039f291c9f1d6a8d1d688d1d678d1d638d1d5e8d1d1c051d6abd1968bd1963bd1908a3194730e9476ac9475ec95e4cc94760bd4744b55e2ab502329d5e52994760894f5271532e6947a6654784654004656700655e006552006553305d5330596752555e52554730515106214fd60d4fd40d19a6092794095e8c091c880967bc0100d54400c74400d73c00d53c00d12400cf1800bd18008f08008ed400a6d0009ed0008ec000cea400bca4009ea400949c00887000a66400706400a660008e60008c6000a42000a22000a20c009e0c00bc0000a400189d79189d51188f5134b14d349f4d189f4d179f4d169f4d188f4d178f4d168f4d6ad34563d34508d34503d3455eb54532a54526a54522a54515a5451cb93d18a73d34a53d29a53d6b9d3d6a9d3d039d3d188f3d34313d29313d6bd3396ad33903d33932a539189f39188f396ad329699d2968c92564a12535a51d30a51d189f1d179f1d169f1d67b5195eb519189f191ca31147b9094730e9524cc95e2cc9522ab55e26b56728a55e1ea56700a55e00a54a329d5252995e2c99522a895c28715128715c1e71511e7153b865389e655c84655302655c00655300655200654600654636615252555e2655521e21511e2167b4015eb4015e9e015c9e01529e015394015a8c01528c0100cf6800bd6800d34400c94000d33800a32400a31000b90800a4d400b0d000a4d000a4c000cea400a4a400a29800a28800b870008c6c009e6400946400bc6000a660009e60009c60008e60009e5c00bc58009e5800a25400ce5000b85000a25000bc4c00bc3c00b83c00a43c00a23c00320400b400009e00009400008c0029a59d14a59d29a57918a57916a57913a5790fa57914a5710fa571148f710f8f7167a1695ea169679b695e9b6934a5610c9f4d1a8f4d18894d358f49308f4935314934314930314929314913294926014922014915014914a5450fa5456999451499450f99452601452201451501451401450f014564994129a73d18a53d17a53d16a53d298f3d0c353d17313d16313d18b93918a53969993967a1355ea1354ea33127012951b7251a9f1d18891d1b9f195489191b8919188919518d111b8d115305114705115c87094701095352d15252d15252c9474cc9474cbd5252b5472ab54f00a95200a54f00a54a329d475299472a895c36714f36714f36694fc4654fba654aba656284655d84654f00654a00654700654000653800655c36614f36614e366152305d5230594752555c36515230514c30515c363d52303d4c303d448c093200092d00092a00092700091900091900055c8e01538e014f8e014a8e01408e01388e01028e015a8c01528c01518c014f8c014a8c01408c01388c01028c0146880100cf4000bd4000d33000c93000a33000c92400b724008d1000b90c00c50800bb08008ed4008ec000a6a4008ea4008e98008e8800b86c009e6c009c6c008c6c00886c00a668008e6800b86000a460009e60009860008860008e54008e50008e3c008e000002001b9d711b937118897114017167cb69679b695e9b691a9f4d1a8f4d1889492601492201491501491401490f014967cb415ecb416499411b933d18893d1b9f391b99391899391b933918893967cb355ecb3565a13569cb3164c33164b73151b73165a13118933127012964c32551b72564a52561a5255ca5255ba5254fa52518a5256199255b99251b8d25359f1d309f1d1a9f1d26011d22011d15011d14011d0f011d49a5191b9f1946c5111bc5115ca51153a5114fa51147a51146a51118a5115c93115393115293115cc50d5c930d5c010d5cc50947bb096287095d87094f6ac14f00a95300a55200a54f00a54700a54f666d4f66695272614c366152725d5272594c36514c363d5ca40153a4014fa4014aa40147a4015c920153920152920101920100cb6800cb4000cb3400c33000b73000b92400a72400a524009d2400931800c510009d1000c50c00bb0c00a4e4009ed4009ecc009ea400986c00926c009204659969349f612d9749329b4565994135b93d34b93d33a53d328f396599351bc53164b73161b7314eb7315baf3164a53161a5315ba5311ba5315ba131619d311b93315cc52553c52552c5254ec5251bc52501c5255ba125619d2549c5194ec5116293114f93115dc50d62930d62910d62010d5d010d5266e55c6ad14f00a94f00a55dc4016292014f920100b75c00b74000c33800a33400cb3000a53000a52c00c524009f2400c52000b8d400a4d400a4cc008ec8008ebc008eb400c46c00b86c00a46c1b9d89359d711b9d71349f615b9b5d5b995d359d49339d491b9d49649b415b9b4134a73d61c53933b93933a53964b73551b73565c53165b93152b93151b73162a1315b9b3152b92d4fc12552b92551b72562a1255b9b256299255c99255399254e992546992518892562a12162972132971d2f971d2d971d4cb9191891116287094e666d49980500c54000c53800b73400c53000b93000a730009d3000c52c00b92c00c12400971c00c50c009cd400a6d000b8cc00a4cc009ccc006088009060009804349b71339b71659b69349b61349b4d349b49339b49329b495eb941659b41629b41349b3d51b73935b73933b73932b739629f39339b39329b3965c5355eb9354eb73565a5355ca53558a5354fa5355ca1355b9d35538f3565b93162b93153b9314eb93165af3162af315caf3101af315ca1315b9d31629b3162b92d62af2d5caf2d47af2d5ca12d629b2d5ca125629b25609925629b2157b91d4da51d578d1d57b919629f11629f0d629f095b6ac9304289517a7148286157b80500cb5c00c55c00b95c00b94000c53c00b73800a93800c53400a53400c13000bb2800c12400b6d4006084007a700090500032044ac17535b57135b56d659b5d629b5d5c9b5d469b5d62995d5c995d46995d659b41629b415c9b4162bb3d35b53d62b13d5bb93954b93965b93562b93552b93562b13560bb3152b93162b13160b1315d9b315c9b31469b3152b92d62b12d5c9b2d5d9f2960bb2552b92562b1254fb1255d9b255c9b25469b2558992562b1215897214eb91d4db9195d87095c87093052853d36713d746d01006548105129423d00c17400c56000bb3c00bd3800b93800bb3400b93400b13400b13000b12c00bb0c00b90c00b4d4005284007a6c00746c00726000725c00725800545400525400385000383c00742c009020002a0000020060a77562a761479b5d47995d60b14d0cb14d389f4d0c9f4d5db93d5ab93d52b93d349b3d5e9f395c9f395db9354fb9355da73558a7355e9f355c9f355db93158a7315c9f31539b31479b3158a72d5c9f2d539b2d479b2d539b251487210887214fb9195db90d5c9f0d5db9095c9f095a68d52928853d306d3a306d3d746139746139745d3a305d3974593a30592a28552928550028552a52511c52511c523d3a302d3a142d579a054c9a05499a050186011452010f520100c14c00b14c00bd3c00b93c00b53c00a73c00b53400a734009b1c00b4d000b6cc00746000865000525000523c007428008620009408009a0400860400b4001807ad4ea5a96bd5a54ea5a515d59d69d58d01a7894ea58965cf794ea5794da775349b7135a36d33a36d339b6d329b6d65b96935a369359b69349b69349969009369349b615cb35d5bb35d47a15d46a15d01a15d47995d46995d62bb4d5eb94d5ea54d608f4d588f4d6acb4969cb4967cb4963c54969b94967b94965b94963b94962b9495eb94958b94968a349538f4939754939054968c94568b74564b7455ab74565b94162b94164b74157b3415ca5415ba341659b41649b41629b415a9b3d6b8f3d628f3d5e8f3d5d8f3d5c8f3d5a8f3d538f3d6a8d3d5e8d3d5a8d3d6aa5395ca53954a53965b93562b93558b93564b73553b73562b3355db3355cb3355bb3355ab33547b33501b3355aa13553a13552a13551a13547a13546a13560af3158af315aa13153a13152a13151a13147a13146a1311b933158af2d53a12d52a12d47a12d57992d528f295db1255aa12553a12552a12551a12546a125589321144d2163c51d62bb1d5eb91d5ab91d59b91d5fa71d5da71d5ca71d4aa71d4ea51d50a31d609f1d589f1d4a9f1d6a8d1d688d1d678d1d638d1d5e8d1d5a8d1d598d1d518d1d508d1d3a051d6acb1967cb1968c91963c51967b91965b91963b91962b9195eb9195ab71959b7196aa5195ca5195aa31950a3194f8f196505196205194f05194a05195491114f890d49890d01890d144d0d4f8909478709460501527ce95304e14604e1517acd215ec1144ca9144ca50f4ca54a549d305e893d74713d666d3a526d4700654600654000653d74613974613568613a5c61395c613d52613a52613552613452613052615428613a5c5d3a5c59294c552930511c305167065129303d1c303d26283d3a5c293a522929302969062143062169d40d67d40d6aca0962ba095eb8095fa6095da6095ca6094aa6094ea4096b8e09538e09528e0959b6055ba40544a20559a00557a0054da0054ca00549a005478c010f2801400401008f0c00869800860c00860000911000910c0096bc00909800906000af3000ab2c00ab2000a31c00a31800a31000a2f400a2d400ad5700b76800b76400b56400b35c00b35800b94800b74400b94000b74000b54000b33400bb2800b918008ee800a63000b76b00b76700c57400b96c00b96800b96400bb4c00b94c00b74c00d71c00a71c00a51c00a51800a51000a4f800a4c0004c54004c5000a40800b94c00b74c00b74800b93c00b73800b92400b72400b91c00b718005e98005e88005e8400160c00b80800b80400b604005e2f00c57400c57000c36c00c56000c54c00c34800c53c00c13c00b13c00c33800b12400c51c009f1c00a318009f10008d00009ee0008ce00064bc0064b40068a80068a4006498006874009e3000642c00c408008c0800c404008c0000c16300c13f00c31b00cb8800c98400cb8000cb7000c96c00c94800cb3400c93400c9180098d00074d00096c80074c80074b80074a400747000742c00ca0800d39400cf9400d19000cd9000cf40007ae8007acc00d39f00d19b00d5a400d5a000d59c00d54800a12c00a12000a51c00a31c00a11c00a31800a118007cf4007ce800a4e400926c00526c00846400526000d45400423c00302c00d42400a40800320800a40400a20400a004003200002800002c6600d7a800d7a400d5a400d5a000d59c00d59400d39400cf9400d19000cd9000d58c00d38c00cb8800c78800c98400c58400cb8000d77c00d57800d17800cf7800cb7800c77800bf7800c57400c17400d37000cf7000cb7000c77000c57000bd7000bb7000d16c00c96c00c36c00b96c00cb6800bd6800b96800b76800c56400bb6400b96400b76400b56400c56000c16000bb6000b96000c15c00b95c00b75c00b35c00b15c00b35800c75000bd5000b95000c54c00c14c00bf4c00bd4c00bb4c00b94c00b74c00b14c00d14800cb4800c94800c54800c34800b94800b74800b14800a94800a74800c94400b74400b54400a54400cb4000c94000c54000b94000b74000b54000b34000af4000a74000a54000a34000d53c00c53c00c13c00bd3c00b93c00b53c00b13c00a73c00a53c00c33800b73800a93800a53800a338009f3800b33400b13400af3400a73400a53400a33400a134009f34009d3400af3000a73000a53000a33000a130009f30009d30009b3000ab2c00a72c00a52c00a12c009f2c009b2c00992c00d52800d32800c12800bb2800a72800a528009f28009d2800a72400a52400a32400a124009f24009d24009b2400992400ab2000a92000a120009b2000972000932000d51c00d11c00cf1c00c71c00c51c00c11c00bd1c00bb1c00b91c00b51c00b31c00b11c00af1c00a91c00a71c00a51c00a31c00a11c009f1c009d1c009b1c00991c00971c00951c00d11800cb1800c91800c51800b91800b71800b51800b31800af1800a51800a31800a118009f18009d18009b18009918009518009318008f18009310009110008d1000930c00910c008f0c00890c008f08008908008708008f00008d0000a4f80080f800a2f4007cf400a4e8008ee8007ce8007ae800a4e40074e4009ee00094e0008ee0008ce00080e00070d800b4d400a2d4009ed4009cd4009ad4006cd400b0d0009ed0009ad00098d00074d0006ad0009ecc009ccc009acc0072cc009cc8009ac80096c80074c8006ac80068c80066c400a4c0006ac00096bc0064bc0060bc0072b800d6b40096b40064b40062b0005cb00094a80068a80064a8005aa8007aa40074a4006aa40068a40064a40060a4005aa40054a400949c00549c009098008698006498005e98005498005298006088005e88005a88004c88005884005284004484006874005474008870007a7000747000647000527000986c00926c00886c00746c00666c00526c00386c006668003a68003668008464008064007064004e64003a6400d66000a860009060007260006460005c60004c60003a60003860003660005c5c00345c00305c00bc58006458005c58004c58003058002e5800d45400ce54005a54005254004c54004454003a5400385400325400ce5000a850005a50004450004250003850003650003050002a5000bc4c005a4c002a4c00284c002c4800264800244000bc3c00b83c00423c00383c00363c00303c00283c00203400b03000a630009e30007030003430002c3000742c00642c005a2c00322c00302c002a2c005c2800302800162800d62400d424002a2400162400d22000c620002820001e20001220001a1000d60c00d40c00d20c00ce0c005a0c00300c002a0c00280c00160c00140c00120c00100c00d40800ca0800c40800bc0800ba0800b80800a80800a60800a408009e08009c08009408008e08008c0800800800740800720800700800c40400be0400ba0400b80400b60400b20400ae0400a60400a40400a20400a004009a04009804009204000804009400009200008800008600008400008000007000006400005a00005400005200004e00004c00004400003a00003200000400 3))) (.M 0 0 2 254 (.L 101 0x6bd47100d67000d4706b3a716a2e7100d67400d45c00385c6b06751c525d6a305d00d46000525c003a0c6a4c61294c5d1d540d1d120d2a100d00d498004c60004c5c003a240054206a069926286126285d2642511d10252a38211d38212a2a2126420d004c84005454003820265e852f588529505d2a28552a52511c5221292821005eb000505c0052502f64b1282c5d2944512930511c2a21005e98004450002a2000120c005a8b005a57005a270064bc0064b40064b00068c8006ad3006cd40052600050580052a300d7a8006ed80054a40052a0005298005288005884005474005470005270003a7000386c00366800305c003458002e58003854004250003050002e50002a50002c4c002644002238002820001220001c1400d60c00d40c00420c00100c006e08000a04005400 28 107) (.M 0 0 2 251 (.L 101 0x6bd47100d67000d4706b3a716a2e7100d67400d45c00385c6b06751c525d6a305d00d46000525c003a0c6a4c61294c5d1d540d1d120d2a100d00d498004c60004c5c003a240054206a069926286126285d2642511d10252a38211d38212a2a2126420d004c84005454003820265e852f588529505d2a28552a52511c5221292821005eb000505c0052502f64b1282c5d2944512930511c2a21005e98004450002a2000120c005a8b005a57005a270064bc0064b40064b00068c8006ad3006cd40052600050580052a300d7a80070d80054a40052a0005298005288005884005474005470005270003a7000386c00366800305c003458002e58003854004250003050002e50002a50002c4c002644002238002820001220001c1400d60c00d40c00420c00100c007008000a04005400 28 107) (.LM 529 0xa220002e20518c21177821176621513a21463a2151302146002100a274008c7400a26000785c00665c008c00177cf1177ccd3e78cd3c72cd513875463875517e71467e71517261517e213358215138213f3821467e013f3801003020004a60005c940062b80066b00072cc0072c40078e40078cc007cf000a2e4007ccc00a270008c70007e703e36f15136e55130e53e36cd5136714636713f3671517c6d467c6d3f7c6d517c61513661517c213f7c215136213f36213e3621007ccc00a26c008c6c007e6c007c6c00a260007c6000a220007e20007c20083745082efd082ef93e2ecd517c6d462e6d3f2e6d3e2e6d517c613e2e613c365d173621008c5c007e5c007c5c00365c467a5d3f7a5d3e7a5d1b7a5d007a5c3d2c5d007a583d74590074583a265900744c3a26593a684d00684c3a225934644d322c4d3a224d34224d3a6845346445322c4500645800644c00684432225932224d34644534364500644400364432225932224d325e453a52453452451b5245005e4400524434364d32364d3a304d3452453252452f52452f42453a404534404529404500748000688000528000364c00304c0042441100853a268134268129268129228111266d3a524d34524d1b524d18524d29264508280111260100524c0038200036200042000028000026000028853d36593236593a524d34524d32524d34464d29464d1c3a211b3a21134601143a01083a0100688c00528c003658003a50003a20004600342c8d292c8d29268d002885292c81292281132c6d112c6d3a52593452591b52591d5451292c4d324c452f4c45292c451d54212a2821145401232c01132c01112c01005258005450004c44002c0029268d00268d292281517a71294c592a3851294c4d262c4d002c4d294c453240452f4045264045262c45002c452a3821164c01006480005e80004c80007a7000786c007260004c580038500038200028853226812f26812626812622813d36713e7a6d3c7a6d3e74613974613d505d33505d3a30593226592626592a52511d52511c5251324c4d2f4c4d2626451c5221292821145201007a6c00746000505c005250004c4c3f8d453e8d4539754551a519517ae9144ca9144ca52348a52048a51126a53d66a11126992950912646812f42812938754600752a00752900751400753f54713d3671517a6d3e746d3d746d3c746d39746d33686d3d666d3c666d3e526d3d526d3a526d34526d32526d3e74613974613a5c61395c613e52613a5261282c5d3d66593a52593252592652593450593350592950592046592930511d30511c30513a5c4d294c4d32464d2f464d2e464d26464d1b2c4d182c4d26284d2140451b2c453368213358213452212930211c3a0113280111280100a518004c5000b748005e98005e8400c36c00a318008cfc008cf8008cf40064bc0068a4008c0000c31b00c9840074d00074c80074b80074a400745800404400cd90007ae8007acc00488000468000464c00d19b00d5a000a31800a2fc00a2f8007ef4007cf4007cf00052a000509000508c00526c005260005058003a20003a00002c000028000052a300d7a800d5a000cd9000c98400c36c00b74800a54400a34000a134009b3000992400a51800a31800931000a2fc008cfc0080fc00a2f8008cf80080f8007ef800a2f4008cf4007ef4007cf4007cf0007af000a2e8007ce8007ae80078e800a2e40078e40074e40074d00078cc0072cc0068cc0074c80068c80072c40066c40064bc0072b80062b80066b00062b0005cb0007ea8007ca4007aa40074a40068a40064a4005ea40054a40068a00066a00052a0006498005e98005498005298005c9400529000509000648c005e8c005c8c00528c00508c004c8c00488c005884005280004c80004880004680004280005474005274007a70005470005270003a7000786c00746c00726c00686c00666c00646c00526c003a6c00386c003668007260005c60004a60003a6000386000366000505c00365c00305c006458004c58004658004058003658003458003058002e58004250003a5000385000305000464c00404c00364c00304c002c4c00284c004044003644002c44002844002644002238007820006620005820003620003020002e20002820001c1400d60c00100c008c08008008007e08000a04008800005400005200004c00004600004200003a00003800 8))))))) (.M 0 0 3 253 (.M 0 0 0 251 (.M 0 0 2 254 (.L 87 0x365e95006cbc006c94364abd365c95363095364c61006cb8006c983660b9362e990060b8006c5c304ab9366a5d006094006a5c30529535665d35365d005294006a6c00665c29309535306d35686133685d34305d0068600052603664b9305e95346261294c6134386129386126305d00386000365c00305c002e58002c48002440002034001a10000804004c60000e04000a04005e98005e94001c1c001c140064bc0064b8002238002647006acc0068c80068c4002c4c006ad3006cd400345800386f00386b006ed8006ad00068cc006cc80066c4006cc00060bc0062b80060a4005298005c94006870005270003a70006260004a6000366000302800140c006e08003a00 37 54) (.M 0 0 2 251 (.L 87 0x365e95006cbc006c94364abd365c95363095364c61006cb8006c983660b9362e990060b8006c5c304ab9366a5d006094006a5c30529535665d35365d005294006a6c00665c29309535306d35686133685d34305d0068600052603664b9305e95346261294c6134386129386126305d00386000365c00305c002e58002c48002440002034001a10000804004c60000e04000a04005e98005e94001c1c001c140064bc0064b8002238002647006acc0068c80068c4002c4c006ad3006cd400345800386f00386b0070d8006ad00068cc006cc80066c4006cc00060bc0062b80060a4005298005c94006870005270003a70006260004a6000366000302800140c007008003a00 37 54) (.L 101 0x3e64b9007cc8007cb83e5cc93e62b93e4ab93e5e95007cc4007cbc3e6cc53e4abd006cc4007c94365cc53e30953e4c61006cb8007c983660b93e2e990060b8007c5c304ab93e7a5d006094007a5c3e52953052953d665d3d365d005294007a6c00665c2930953d306d3d746133745d3a305d0074cc0074600052603a62cd3e74c53664b9305e953a6261294c613a386129386126305d004c6000386000365c00305c002e58002c48002440002034001a10000804005e98005e94000e04000a040064bc0064b8001c1c001c140074c80074c4002238002647007ae8007acc002c4c007cf400345800386f00386b0080f8007ce8007cd8006cc80066c4006cc00060bc0062b8007ca40060a4005298005c94007470005270003a70006260004a6000366000302800140c008008003a00 46 62))) (.M 0 0 0 253 (.M 0 0 1 254 (.LM 26 0x8008007008006e080080f8007cf4007ae80070d8006ed8006cd4006ad00074c80068c80064bc005e98004e98004c6000305c002e58002c48002440002034003028001a1000140c000804004e00 2) (.M 0 0 1 251 (.LM 26 0x8008007008006e080080f8007cf4007ae80070d8006ed8006cd4006ad00074c80068c80064bc005e98004e98004c6000305c002e58002c4c002644002238003028001c1400140c000a04004e00 2) (.LM 26 0x8008007008006e080080f8007cf4007ae80070d8006ed8006cd4006ad00074c80068c80064bc005e98004e98004c6000305c002e58002c4c002644002238003028001c1c00140c000e04004e00 2))) (.M 0 0 1 247 (.M 0 0 2 254 (.L 67 0x6f3a0d00de74003a0c6f38751d160d00de70003a2c1cddbd1d062d1d140d00dc70003a286e2e711d54292a302900546000385c2a38611c525d00386000525c1c526129505d00526000505c2a4c61294c61294c5d26305d282c5d004c60005e9800160c005e2f0064bc0068c8006ad3006cd400dc5c0050580052a300dfb8006ed80054a40052a0005498005298005474005470005270003a7000386c00366800305c003458002e58002c4c002644002238003028001c1c00de0c00140c006e08000e04005400003a00 3 111) (.M 0 0 2 251 (.L 67 0x6f3a0d00de74003a0c6f38751d160d00de70003a2c1cddbd1d062d1d140d00dc70003a286e2e711d54292a302900546000385c2a38611c525d00386000525c1c526129505d00526000505c2a4c61294c61294c5d26305d282c5d004c60005e9800160c005e2f0064bc0068c8006ad3006cd400dc5c0050580052a300dfb80070d80054a40052a0005498005298005474005470005270003a7000386c00366800305c003458002e58002c4c002644002238003028001c1c00de0c00140c007008000e04005400003a00 3 111) (.LM 488 0x7c403e30413e00413e5e013e4a012f4a01007cbc007c94007c60003040007c00005e00004a000020000030f90030bd3e2ebd3e2cbd0030953e2e953e2c953e78613e2e61186841185241184a412940411800413e7801106801104001183a013c30013e2e01005280007860003a60007c5c007c58006840004a400040000030952926812922813e6a613c6a611d54613e365d3e3659292645345e41344c41344a413440412540412924413e6a013c6a01185401344c012026011024010068bc006898005e94006880004a80007c6c006a60005460005e5c004a5c00365c00524c005248005e40004c40006a000026000024003e4abd344abd102cbd3430993e6895102c953426812526812522813e786d3568613566612a38611024612f525d25525d1b525d344a4d29464d252c4d185249184a49294649252c452526452f40412640412f2441252441356601134601124601333001006acc00689400528c005e80004c8000786c00686000666000386000525c005e58004a58003658004a4c005e48005248004a48004a44005240004600002e000024000020003574cd164abd124abd104abd2f4aa5122ca5102ca51226a51022a53462953e5295345295132c95122c95112c95102c95292c8d29268d292c812f26812626812922812622813e7a6d3c7a6d3e74613c74613374613462612a52611d52611c52612f505d29505d2552591b52593e3c5934624d2f4c4d292c4d2f4c49292c45262645262441255201185201175001282e01232c01202c01132c01122c01102c010074cc0068c4005294007a6c00746000526000505c005258003c58004c4c004c48002c003c72e93a7ad53e74d13a62cd3474c53e74bd004cbd2046bd2042bd3e74a52348a52048a5132ca5112ca52f4ca1285299132c99122c99112c99102c99132899122899112899102899293095295091292e912f4a8d292c8d00268d2f4a85254681292c81262c810022812938752a00752900751800753e746d3d746d3c746d3d666d3c666d3e526d3d526d3a526d3e74613c74613568613368613c62613a62613362613e52613a52613552613452612f4c612a4c61294c61122c61102c612f4c5d294c5d2f305d26305d25305d282c5d2f52592950591e50592f4c59294c592046591e46592f305926305925305926305131464d2f464d26464d25464d002c4d2f4649264649254649232649002c452022413e74013c74013568013368013c66012654012f4c01253001173001163001133001113001005498004c60004c00005e98005e940068bc0064bc0068a40068980068000074d00074c80074c40074bc0074a4004044007400007ae8007acc00488000468000467800464c007cf4007cf00078d40052a000509000508c00526c005260005058002c48002c40003a00003000002c000052a30080f8007cf4007cf0007af0007ce8007ae80078e80078e40074e4007cd4007ad40078d40074d4007cd00074d0006ad00078cc0074cc006acc0068cc0074c80078c40072c40068c40066c4007cbc0074bc0068bc0064bc0062b8007ca4007aa40074a4006aa40068a4005ea40054a4005ea00052a0006898005e98005498005298005098006294005e94005c9400529400529000509000628c005e8c00528c00508c004c8c004a8c00488c004a84005280004c80004a80004880004680004280007c78005078004678005474005274005470005270003a7000786c00746c00666c00526c00386c003668007860006660006260005e60004c60004a60003a60003860005e5c00505c004c5c004a5c00485c00365c00305c005e58004c58004a58004658004058003c58003658003458003058002e5800305000464c00404c00304c002c4c00284c003048002c48002848002648004044003044002c44002844002644007c40003040002c40002840002440002240002238003028001c1c00140c008008000e04007c00007800007400006a00006800006600005e00005400005200005000004c00004a00004600004000003a00 16))) (.M 0 0 1 254 (.M 0 0 2 254 (.L 889 0x66382566042509380900cc7000cc24003824001208663a716604716610251c10250210251c06250206251c3a216604211c3a0d1d140d02140d1c6c09663a090a3a09083a09033a0900cc74006c70003a28003a20003a0c00cc08003a080038080231990236756628753636710236711d54516630511d54292a30291d54212a28211d540d2a300d1b6e091b6c091c6a09186a090a6a09036a091c66091866090a66090366096662091c62091862090a62090362091c5c096628091d0009026a01026601025c0100ccc400cc70006e6c006c6c00cc6000546000cc50005450006a08006608006208005c0800280800100831a5991ca59918a59914a59902a5995230c52a0075375c6d372e6d362e6d5238612a38615238512a38515230512a38292a38211d14212a380d354a09334a09314a092e4a095230093530093330093130092e30091430090a30090930090830090330091b2e09003a28003a08003a00006eb800a470005470003a7000386c00a46000365c004a080030080014081ca1490230cd0230c5374ab93730b90230b90264955230715278610264611b6a5d026429327e09256e09186e09146e0900a4f0007ec8006e9400a070006e60006a5c004a5c006e501ca341526cf15230f11760d53f6ec95230c5376a9537689537649517609551307151287137686d37306d526c61516c61376c61376a61376861376461526c51516c51376c51376451186c09146c0914300900a4d8006ed4006ed0006ec800a260006c60006e5c006c5c00605c00a250006c50002e083ca34936a34931a34918a34914a349143145514af11730dd1430dd1430d9374cd5024cd5374cd1374cc9514ac55130c51730c1376c99516c95306a95513095516c61376c61306c61374c61364c61024c61364c5d024c5d515851266e09266c09354c09184c09144c0900a2d800a2c4006ac000a2b0006e98006c98004c0800120836a145506ad9515cd9024acd515cc5355cc1515cb1374a99364a99024a99363099376c95364a61364251020625256c0900a0d800a0d400a4c400a2b8006ab8006c94006c84004a0800060831a14931a1452ea1452ca1451c99411c9341505cd9214ad95064d5505cc5516ab95064b93662b9355eb9514ab9354ab9376c95516a95375e95365e95355e95025e953662854c3071493071361e5136623d0376092f6c09255e0900a0c8006cc4006ebc006cbc006abc00a0b000789400986000926000760c005e08329b412c9b412c6535365cc5025cc5375cbd365cbd025cbd364abd354abd376cb9365c993630993c6a95366a95306895365c953636715130714c3071365c6d516a614c6461365c614c5261354c61494a61354c5d3b380d2e6c09354c0100a0c8009ac80098c80068c0006cb80098a4006a98009294006a940058940076700078600060603299413299352599254c4ac9345cc13660b94c4aa53630993530995166953566953c64953664953564953464953364953164952c6495316485324a853b4c713b30713c6a61366a613b4c61304c6135305d3b160d0060b8007698006098009894006694006494006a70005c6c006a6000762c006a28006a0c006a00364abd354abd304ab93b6899304a993030993c68953668953568953368953268954c5c953636713536715130715030713b3071353071333071366a6d2e686d5068613b68615166613566613c64613664613564613464613364613164614c5c61344c61304a6135665d33305d3230513b682d3566293564293364293164293b680d35660d35640d33640d31640d34160d3566013330010098b8006898006894006094005c70006c6c006a6c00686c00666000646000386000665c00385000682c00662800642800382800382000660c00640c00380c005c005068b94c68b94d5cb13630993530993430993652953552953452953052954930953658852e68713130712e307136306d35306d34306d3c68613668613568613368613268614952612a52611c526133685d34305d3658512a52511c525134062d3568293368293268291c52292930291c522129282135680d33680d32680d1c520d29300d2e68012e5201185201009ab80068b8006cb00064b0005ca400529400686000526000525000682800680c005c08359b41349b41319b411c93412c5d351c93312501251801252e64dd2c5cd95204d95104d95004d9376cd5376cd13c66d1516acd376cc94d68c94c68c93c5cc9335cc95068c54d68c54d5cc5356cc1346cc12e6cc13664bd3564bd5068b94d68b94c68b94d64b93764b93664b93564b93464b92964b91c64b90264b93c62b93462b93362b93678b1325cb11430a93268a52e30a51430a54c00a5366499356499346499305e992e5e993b54992e30993c62953462953362954c5e95325e95305e954930952930952630953678853268713168713b54713130712e307135666d34526d34306d2e306d5068613b68613c6261346261336261355261345261305261494c61324c612a4c61294c6134625d31305d26305d25305d2930512630511c3051361e5136783d34642d3b542d2a4c2d3462293362293552293452292930291c2a25182a252930213b680d34620d33620d35520d34520d32160d3b7e09356c09336c09326c09316c092e64094c92012654012e3001253001005498004c60004c2c004c00009298006e98005e98005e9400542c002a2400160c00120c005a57005e2f005a270064bc0064b80064b400649800642c006acc0078c8006ac80068c80068c4006ad30078d80078d4006cd4006cd0006ccc006cc8006cc400628400927000526c006c6000526000623c00520c007e0800300000cd4800a54400a54000a34000a13400a130009b3000a124009924009310007ef800a4f000a2f0007cf0007eec0078e4007edc00a4d800a2d800a0d80078d8006ed800a2d400a0d4009ad40078d4006ed4006cd400a0d0009ad00098d00078d00076d0006ed0006cd0006ad00078cc006ccc006acc0068cc009ac80098c80078c8006ec8006cc8006ac80068c80066c8009ac40078c40072c4006cc40068c40066c40064c4006cc0006ac00068c00098bc006cbc006abc0064bc0060bc0098b80078b80066b80064b80062b80060b8005eb80064b40078b0005cb00076a80098a40092a4006ca4006aa40068a40064a40060a4005ca40054a4009298006c98006a98006898006498006098005e98005c98005498005298009294007894006694006494006294005e94005c94005894005294004c94007884006284005884004a8400547400a070009870009270007670006c70006a70006870006670006470006270005c70005470005270004c70003a7000686c00666c005c6c00526c003a6c00386c007860006660006460006260005c60004c60004a6000386000366000625c004c5c004a5c00365c00305c002e5800385400305400cc50005850004250003850003050002c4800244000783c00623c00283c00203400682c00642c004c2c00662800642800622800302800cc24003824003024002a2400cc20003020002820001420001220001a1000660c00640c00620c00300c00160c00140c00120c00100c00cc0800a40800a20800a008007e08006e08006c08006a08006608006408006208000804009800009200008800006a00006800006600005c00005400005200004c00004a00003a00000400 9 102) (.M 0 0 2 251 (.LM 130 0x3a0c1dde0d1d160d00de74003a2c6f38751d062d1d140d00de70003a281cddbd1d54292a302900dc700054606e2e712a3861005470003a7000386c00385c00365c1c6a5d1b6a5d006a5c1760d500605c1730c1306c61364c61006ac0006c98355cc1363099364a61006ab8006c94354ab9365e95355e95006cbc006abc364abd354abd365c95006cb8006a943660b93566950060b8006694304ab933689535665d006894006094006a6c00386000665c35529534529530529535306d3568611c526133685d34305d0052940068600052603664b93564b9346295305e952930953462613452612a4c61294c61004c60005e98005e9400160c005e2f0064bc0064b8006acc0068c80068c4006ad3006cd400526000dc5c00dfb80070d8006ad00068cc006cc8006ac80066c4006cc00060bc0062b8006aa40068a40060a40054a4005498005298006294005c94005474006a70005270006260004a6000366000305c002e58002c48002440002034003028001a1000de0c00140c007008000804005400003a00 3) (.LM 89 0x7cb83e64b93e4ab93e5e95007cc8007cbc3e5cc93e4abd3e62b9007cc4007c943e6cc53e7895006cc4007894365cc53c6a95006cb8006a943660b93566950060b8006694304ab9336895006acc0068940060943574cd3462953e52953552953452953052950074cc0068c40052943a7ad53a62cd3e74c53474c53664b9305e95293095294c61004c60005e98005e940064bc0064b80074c80074c4007ae8007cf4007cf00080f8007ce80078e4007cd8007ad40078d40074d00068cc006cc80072c40066c4006cc00060bc0062b8007ca4006aa40068a40060a40054a4005298006294005c94004a6000305c002e58002c48002440002034003028001a1000140c008008000804005400 46))) (.M 0 0 2 254 (.L 67 0x6f3a0d00de74003a0c6f38751d160d00de70003a2c1cddbd1d062d1d140d00dc70003a286e2e711d54292a302900546000385c2a38611c525d00386000525c1c526129505d00526000505c2a4c61294c61294c5d26305d282c5d004c60005e9800160c005e2f0064bc0068c8006ad3006cd400dc5c0050580052a300dfb8006ed80054a40052a0005498005298005474005470005270003a7000386c00366800305c003458002e58002c4c002644002238003028001c1400de0c00140c006e08000a04005400003a00 3 111) (.M 0 0 2 251 (.L 67 0x6f3a0d00de74003a0c6f38751d160d00de70003a2c1cddbd1d062d1d140d00dc70003a286e2e711d54292a302900546000385c2a38611c525d00386000525c1c526129505d00526000505c2a4c61294c61294c5d26305d282c5d004c60005e9800160c005e2f0064bc0068c8006ad3006cd400dc5c0050580052a300dfb80070d80054a40052a0005498005298005474005470005270003a7000386c00366800305c003458002e58002c4c002644002238003028001c1400de0c00140c007008000a04005400003a00 3 111) (.LM 488 0x7c403e30413e00413e5e013e4a012f4a01007cbc007c94007c60003040007c00005e00004a000020000030f90030bd3e2ebd3e2cbd0030953e2e953e2c953e78613e2e61186841185241184a412940411800413e7801106801104001183a013c30013e2e01005280007860003a60007c5c007c58006840004a400040000030952926812922813e6a613c6a611d54613e365d3e3659292645345e41344c41344a413440412540412924413e6a013c6a01185401344c012026011024010068bc006898005e94006880004a80007c6c006a60005460005e5c004a5c00365c00524c005248005e40004c40006a000026000024003e4abd344abd102cbd3430993e6895102c953426812526812522813e786d3568613566612a38611024612f525d25525d1b525d344a4d29464d252c4d185249184a49294649252c452526452f40412640412f2441252441356601134601124601333001006acc00689400528c005e80004c8000786c00686000666000386000525c005e58004a58003658004a4c005e48005248004a48004a44005240004600002e000024000020003574cd164abd124abd104abd2f4aa5122ca5102ca51226a51022a53462953e5295345295132c95122c95112c95102c95292c8d29268d292c812f26812626812922812622813e7a6d3c7a6d3e74613c74613374613462612a52611d52611c52612f505d29505d2552591b52593e3c5934624d2f4c4d292c4d2f4c49292c45262645262441255201185201175001282e01232c01202c01132c01122c01102c010074cc0068c4005294007a6c00746000526000505c005258003c58004c4c004c48002c003c72e93a7ad53e74d13a62cd3474c53e74bd004cbd2046bd2042bd3e74a52348a52048a5132ca5112ca52f4ca1285299132c99122c99112c99102c99132899122899112899102899293095295091292e912f4a8d292c8d00268d2f4a85254681292c81262c810022812938752a00752900751800753e746d3d746d3c746d3d666d3c666d3e526d3d526d3a526d3e74613c74613568613368613c62613a62613362613e52613a52613552613452612f4c612a4c61294c61122c61102c612f4c5d294c5d2f305d26305d25305d282c5d2f52592950591e50592f4c59294c592046591e46592f305926305925305926305131464d2f464d26464d25464d002c4d2f4649264649254649232649002c452022413e74013c74013568013368013c66012654012f4c01253001173001163001133001113001005498004c60004c00005e98005e940068bc0064bc0068a40068980068000074d00074c80074c40074bc0074a4004044007400007ae8007acc00488000468000467800464c007cf4007cf00078d40052a000509000508c00526c005260005058002c48002c40003a00003000002c000052a30080f8007cf4007cf0007af0007ce8007ae80078e80078e40074e4007cd4007ad40078d40074d4007cd00074d0006ad00078cc0074cc006acc0068cc0074c80078c40072c40068c40066c4007cbc0074bc0068bc0064bc0062b8007ca4007aa40074a4006aa40068a4005ea40054a4005ea00052a0006898005e98005498005298005098006294005e94005c9400529400529000509000628c005e8c00528c00508c004c8c004a8c00488c004a84005280004c80004a80004880004680004280007c78005078004678005474005274005470005270003a7000786c00746c00666c00526c00386c003668007860006660006260005e60004c60004a60003a60003860005e5c00505c004c5c004a5c00485c00365c00305c005e58004c58004a58004658004058003c58003658003458003058002e5800305000464c00404c00304c002c4c00284c003048002c48002848002648004044003044002c44002844002644007c40003040002c40002840002440002240002238003028001c1400140c008008000a04007c00007800007400006a00006800006600005e00005400005200005000004c00004a00004600004000003a00 16))))))) (.M 0 0 0 251 (.LM 82 0x74483a64493a2c490074580064483a3459325a49007468005a483a2c693a2e592d5e4900745c005e483a365d2f444900746c0044483a2e6d3a305d224c49007460004c483a5e613a3861322c492f2c49262c49262a49004c54005e98005e8800386000365c00305c003458002e58002c48002440002034001a100008040064bc0064b4000e04000a040074c80074bc001c1c001c14007ae8002238002647007cf4002c4c0080f8003458008008007008006e0800386f00386b0070d8006ed8006cd4006ad00068c80064b4005eb4005a88004c88007470003a70005e60006458005e58004c58004454002a48002a2400120c003a00 18) (.M 0 0 0 253 (.M 0 0 1 254 (.L 669 0x3e605d304a5d006094007c5c3030953e7a5d3e6a5d35485d006a90006060007a5c256cc13522913520913056613d525d29485d35225d3d1a5d351a5d291a5d357a453d40453d2645357a41357a35297a35296835294835290c35297419294819242e19006c94005290007a80005660007a4c007a44006a44007a40007a34006834004834007418004818002e181024f50d24f5256ad93056952922913d24813d22812b08613d744d3d524d29464d3d68493d52493d74453574453a2645242241242e353424352924353a4c19242e19171e19171a19006a9400569400528c00744c006848005248004844004840002e34004c18001e180030103548952b089529248d2b08613a644d3a244d347449297449242e45242e41174a350f4a192608190f0819184c110f4c11251a11006a9000644c007448002e44002e40004a34004a18004c102468d50d68a52b20952b086132584d3a6449297445174a45174a41174a352530352520353a3019263019253019181a19252011261a11181a110064b000689000584c006448007444004a44004a40006834004c34003034325eb13446912b20612c5e4d2c2e4d3a224d32224d2c224d325a493a20493220493a5e45325e452c5e452540453a30452530453a2045322045327441187441253e41253041347435297435267435187435265e35185e35263c353a4c19263c193a0819267411187411265e11185e11005eb000688c004a80004a7c004c78005e4c002e4c005a48005e44003044007440006440003040007434005e34007410005e100d20e90420e92f42b12b24952b2095345a8d25248125208125247d25207d262079261a792b20610d206104206111265d10245d0d245d174a4d2f424d3a304d32304d2f304d2d5e49174a493a20493220492d20493a4c45324c452f4c45184c452f42452c42452526452126453a5e41325e412d5e413a4c41324c41184c412524412524352f20352620352524112f2011262011005a8c005e84004a4c00424c00304c005e48004a48004c44004244005e40004c400d20bd0420bd1126952b24951024950d2495042495041a952d408d2f4c852d5e8125268125247d3a4c4d324c4d2f4c4d2c4c4d214c4d184c4d25284d2f44493a30493230492f30492d30492528493a4c452f4c45214c45184c453a40453240452f40452c40452640452140452626453a4c41324c412f4c412f44412d4441323e412f3e41263e41222441174a3d251e35005898004c84007480006480005e80004c8000647c005e7c004c7c004a50004c4c004448003048004044004440004040004a3c2c289929268d1024892628853a24813224812f248126248132247d2f247d26247d26207d262479261a792b24611024610d2461042461254c513a464d32464d2f464d2c464d26464d25464d21464d3a4c49324c492f4c492d4c49224c49184c49202045262441202441254c3d262435262411005e7c004c5000464c004c48004048004c3c3a7ad5325ab13d74a53d68a51328a51128a53a5e992d44991f40991e40990f28991126991024990d24990424992b40951f40953a5e8d324c8d2f4c8d2c428d2d408d2d2a8d234a852f44852646812546812f44812d44812626812f447d26247d2624793a5e61305e613a4c61324c61304c612f4c61254c612b2c613a2a612d2a612b20612c4a5d2b46592b2059234c55184c55294c51254c51263051262a51262a4d23244d3a5e49324c492f4c492d4c49224c493246492f46492646492546492046491e3e492d2a49262a49222a492426451826451726451426452d3e412b3e41223e412b3c411f3c41182441172441162441254c3d26303d1824351724353a0819182411121a110f1a11003010004c60004c54005ea4005e98005e880064bc0068b40064b40068a40064980074d00074c80074bc0074a4007498007ae8007ad0001a18002010001a10007cf4007cd4005678004078003e78004040003e40003c40003c34003c18003e7b0080f8004c94004a9000568c00528c004c8c004a8c00488c00468000467c004c60004a5c00484c004648008008007008006e08004c97004c93004c8f0080f8007cf4007ae80070d8006ed8007cd4007ad40074d4006cd4007ad00074d0006ad00074c80068c8007cc0006cc00074bc0064bc0060bc0068b40064b4005eb4005eb0005ab00060ac007aa40074a40068a4005ea4007498006498006098005e98005a98005898005298004e98005894005694004c94005290004a9000648c005e8c005a8c00588c00568c00528c004c8c004a8c00488c005e88005a88004c88005884004c84004a84004684004484005a80005880005680004c80004a80004680004480004280005a7c00567c004c7c004a7c00467c00447c00407c005678004c78004078003e78006460005e60005a60005660004c60004a6000585c004a5c00485c00305c005658004658003058002e58007454005a54004c54004454003054005850004a50004250003050002a5000584c00464c00424c00404c00304c002e4c002a4c00284c007a48007448005a48005648004448004048003e48003c48003048002e48002c48002a48002848002648004044003044002e44002844002644007a40007440005640003e40003c40003040002e40002c40002440002240004a3c00303c002e3c00283c007a34007434003c34003034002e34002434002034001e34002a24007418003c18001e18001a18007410005610002010001a10000c1000120c008008007008006e08000c04000804004e00 23 62) (.M 0 0 1 251 (.LM 536 0x6a60005a60354a61352e612d2861357c5d006a94007c5c006a5c005a50142eb5352e953e7a5d357a5d2d7a5d3e6a5d2d685d2d525d35485d006a90007a5c00685c00525c351c91351a91351c5d3d1a5d351a5d341a5d291a5d357a39357a35347a35297a35241c35007a38006a38004838007a340068340052340048340d1cf50d1cd10d1ca53d525d34485d29485d3d74393574393d68393d5239344839294839242e393a2c39342639292639344835294835242e35006a9400689000529000745800684c00524c002e38002e343548953426912926913a265934744d29744d174a39174a35006a9000744c004a38004a340d68a5355a913a26593a644d322c4d174a39253039252239174a35253035252035181c35006890005a9000645800684c00644c004a44004a40006838003038006834102c950d2c953446913426912d26913a2259322259345a4d325a4d3a224d32224d254045253045252c45254041253041347439297439185e392f2c39252c39341a39347435297435187435185e3500688c004a80005e58004a58005a4c007444006444003044003040007438005e38007434005e340e22e90d20e92d2691345a8d2526812522810e22610d20610e265d0d245d2f26592526593a22593222592f22592d5e4d174a4d3a224d32224d2d224d174a493a5e45325e452d5e453a4c45324c45184c452526453a5e413a4c41184c412524412526392f22392524352f2035005a8c005e4c004a4c004a48005e44004c44005e40004c40005e340e22bd0d20bd0e22a5102c991126951024952d408d2d5e81174a51294c4d2f444d3a304d32304d2f304d2d304d262c4d25284d2528493a4c45324c452f4c45294c452f44452d44453a40453240452f4045264045262c452f4c412f44412f4041264041251e39251e35007480006480005e80004c80004c58004a5000444c00304c004444004440004a3c1126891024893a26813226812f26812626812622811126610e26611024610d24613a26593226592f2659262659254c513a4c4d324c4d2f4c4d2d4c4d224c4d184c4d224c49184c49262645262441254c3d004c50004c4c00484c004c48004c3c3a7ad53d74d13564b53d74a53d68a52d44a51126a50e26a53a5e992d44990f28991126991024992d42912d2a912d408d2d2a8d2d44852646812546812f44812d44813564613a5e61355e613a4c61354c61324c612f4c61254c61122c61102c610d2c613a2a612d2a612d2861122c5d0d2c5d2d285d3a5e59324c592f4c59263059252e593a26593226592f2659244c55234c55184c55254c512630512d2a51262a513a5e4d324c4d2f4c4d2d4c4d294c4d224c4d32464d2f464d26464d25464d24464d242c4d182c4d172c4d2d2a4d262a4d222a4d264649254649262a49222a492326492d4045224045182c45224041202241254c3d26303d242c39182c39172c39004c60004c54005ea4005e98005e880064bc0068b40064b40068a40064980074d00074c80074bc0074a4007498007458007ae8007ad0007cf4007cd4004044003c40003c34003e7b0080f8004c94004c90004a90004c8c004a8c00488c00468000467c004c60004a5c004c58004a5800485800464c002c48002c40002c34008008007008006e08004c97004c93004c8f0080f8007cf4007ae80070d8006ed8007cd4007ad40074d4006cd4007ad00074d0006ad00074c8006ac80068c80074bc006abc0064bc007ab40068b40064b4005eb4007aa40074a40068a4005ea4005aa4007498006a98006498005e98005a98005298004e98004c94005a90005290004c90004a9000648c005e8c005a8c004c8c004a8c00488c005e88005a88005288004c88005a84004884004484005a80004c80004a8000468000448000467c006460005e60005a60004c60004a60005a5c004a5c00485c00305c006458005e58004c58004a58004858003058002e58007454005a54004c54004454003054005a50004a50003050002e50002a50005a4c00464c00444c00404c00304c002e4c002c4c002a4c00284c004448003048002e48002c48002a48002848002648004044003044002c44002644007440003c40003040002c40002440002240004a3c00303c00283c003038002e38002c38002638002238001e38007a34007434003c34003034002e34002c34002434002034001e34001c34002a24001c1400120c008008007008006e08000a04004e00 24) (.LM 440 0x72380e26e539664d33624d312c4d3950392848390072a000505c00625800664c004838391ca1281c5d31265933364d392e39242e3900624c00364c002e383122591b744d33584d31584d31224d391c4d174a390066b00062b000744c006244007238004a383364b13164b13122593a644d322c4d31224d315c45314a45174a393930392530392522390064b000509400645800644c00584c005c44004a44003038335eb1325eb1315eb1282c953222592c5e4d325a4d312e4d2c2e4d2f2c4d3a224d32224d2c224d2c1c4d2c5e45314a452e4a452e42452540453130452e30452530452f2c45252c452c1c452c5e39185e392f2c39252c39005eb0005c84004a80005e58004a58005a4c002e4c007444006444003044005e382f42b12e5e852526812522810e22610e265d3126592f26592526593222592f22592d5e4d314a4d174a4d3a224d32224d2d224d3a5e45325e452d5e453a4c45324c45184c452c42452526452526392f2239005e84005e4c004a4c005e44004c440042440e22bd1126952f4c852e4c852c4c4d2f444d3a304d39304d32304d2f304d2d304d262c4d25284d3a4c45324c452f4c45214c452f44452d44453a40453240452f4045264045262c45251e39005898004c84007480006480005e80004c80004c58004a5000444c00304c004444004a3c2c28991126892628853a26813226812f26812626812622811126610e2661282c5d3226592f2659262659254c513a4c4d324c4d2f4c4d2d4c4d224c4d184c4d262645254c3d00746c00726000725c005058004c50004c4c004c3c0050383364bd3164bd325ab13a5e992e5e992d44990f28991126992f44852646812546812f44813a306d3974613164613a5e61395e612e5e613a4c61324c612f4c61254c613a2a612d2a6139745d3a5e5d2f4c5d394a5d314a5d2c4a5d26305d324c592f4c59314a59284859263059252e593226593126592f2659184c55254c51263051262a513a5e4d324c4d2f4c4d2d4c4d224c4d314a4d2c4a4d32464d31464d2f464d26464d25464d1b2c4d182c4d172c4d2d2a4d262a4d222a4d2d40452c4045224045214045182c45254c3d26303d284839283c39242c39182c39172c39004c60004c54005e98005e880064bc0064b40064980074c80074bc007498007ae8007cf4004044003c38003e7b0080f8005094004c94004c8c004a8c00468000467c004c60004c5c004a5c004c58004a5800485800464c008008007008006e08004c97004c93004c8f0080f8007cf4007ae80074e40070d8006ed8006cd4006ad00072cc0074c80068c80066c80066c40064c40074bc0072bc0066bc0064bc0062bc0062b8005eb80064b4005eb40066b00062b0005eb0005ab00072a0007498006498005e98005c98005a98005898004e98007294006294005c94005894005094004c9400509000648c00628c005e8c004c8c004a8c005e88005a88004c88005c84005884004c84004484005a80005880004c80004a8000468000448000428000467c00507800746c00666c003668007260006460006260005e60005c60005a60004c60004a6000366000625c005e5c00585c00505c004c5c004a5c00485c00305c006458006258005e58004c58004a58004858003658003458003058002e58007454005a54004c54004454003054005850004a50004250003050002a50005a4c00584c00464c00444c00404c00364c00304c002e4c002c4c002a4c00284c004044003044002c44002644004a3c00303c00283c003c38003038002e38002c38002638002238001e38002a24001c1c00120c008008007008006e08000e04004e00 14))) (.M 0 0 1 254 (.L 98 0x406c49008048006c48406049364649304649006c8c00608c367c8d307c8d007c8c3e248d367c49007c483e6a49006a483e6a8d354649006a8c357a8d007a8c3d528d3d248d357a4900528c007a4829748d3d684900748c0068483a248d3474490074483a6449006448325a49005a482d5e49005e482f4449004448224c49004c48406cc13d68a53a5e8d3246492f4649264649262a49004c54005e98005e880064bc0064b40074d00074c80074bc007ae8007ad0007cf4007cd40046480080f80080d800508c008008007008006e080052a3007cd80070d8006ed8007ad4006cd4006ad00068c8007cc0006cc00064b4005eb40074a40068a40054a400648c005e8c004c8c005a88004c88004454002a48002440002034002a24001a1000120c000804005400 18 64) (.M 0 0 1 251 (.L 111 0x406c49008048006c48406049364649304649006c8c00608c36268d30268d367c4d307c4d367c49007c4c007c483e6a4d3e6a49006a4c006a4835464d354649006a8c35268d357a4d357a49007a4c007a483d684d3d684934264900684c345a4d34464d00688c005a4c342c8d3452592d224d2d5e45005258005e44294c592f44452f4045005e80004c580044441126892f26812626592f4c4d224c4d004c4c406cc129505926464d262a4d232649004c54005e98005e880064bc0068b40074d00074c8007ae8007ad0004044007cf4007cd400468000464c0080f80080d800508c005058008008007008006e080052a3007cd80070d8006ed8007ad4006cd4006ad00068c8007cc0006cc00064b4005eb40068a40054a40052a0005298004c8c005a88004c8800465800445400404c002c4c002a4c002648002644002238002a24001c1400120c000a04005400 18 64) (.L 111 0x406c49008048006c48406049364649304649006c8c00608c36268d30268d367c4d307c4d367c49007c4c007c483e6a4d3e6a49006a4c006a4835464d354649006a8c35268d357a4d357a49007a4c007a483d684d3d684934264900684c345a4d34464d00688c005a4c342c8d3452592d224d2d5e45005258005e44294c592f44452f4045005e80004c580044441126892f26812626592f4c4d224c4d004c4c406cc129505926464d262a4d232649004c54005e98005e880064bc0068b40074d00074c8007ae8007ad0004044007cf4007cd400468000464c0080f80080d800508c005058008008007008006e080052a3007cd80070d8006ed8007ad4006cd4006ad00068c8007cc0006cc00064b4005eb40068a40054a40052a0005298004c8c005a88004c8800465800445400404c002c4c002a4c002648002644002238002a24001c1c00120c000e04005400 18 64)))))))))))
private lemma ok_G22_L1_R1 : ckA 11 0 1 5 9 113 Q_G22_L1_R1 T_G22_L1_R1 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e ha hq hc he4 hen hem full x y x' y' hxy hxy'
  subst hc; subst he4
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 4, a + 4 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 4 - 1, a + 4 - 1 + 1, a + 4 + 4 - 1, a + 4 + 4 - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 4, a + 4 + 4}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  subst ha
  have hr : 1 + 4 + 4 = n - 3 := by omega
  · have Y := lay_of (n := n) (Z := 11) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, n - 2])
      rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
    exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 5) (E := 9) (by omega) (by omega)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G22_L1_R1
