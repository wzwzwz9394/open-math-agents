import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
The opposite pairs (a, a + 4) and (a + 3, a + 7) cannot coexist when e = a + 8,
e < n - 1 and only the class (true, a, a + 4, e) is empty, for the end positions of this leaf. Contracted
layouts, each refuted by a kernel-checked propagation certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3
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

def Q_G22_L2_R1 : ℕ := 0xb951a9518a5189517a517951a65196514a614961b7318731b631a6319631763157314731b6219621862176215721472173211a6117310a6107318a907a90ba60b960a9608a608960a7608760ba50b950a9508a5089507a507950a650965076504a6049604a504950b730a73097308730b630a630863076303a5039505730b720a72097208720b6209620862076202a50295057205620472046207320632053204320196017301630172016200a6009600a50095007300630072006200952095306220623
def T_G22_L2_R1 : Tr := (.M 0 0 0 254 (.LM 20 0xe04000c04000a04000804001e1f001c1b001a1700181300283c002638002834002630002c50002a4c00305b002e5700366000365c003c6f003c00 1) (.M 0 0 2 254 (.LM 20 0x160c00140c00120c00100c00622f00602b005e27005c230068c40066c00068bc0066b8006cd0006acc0070db006ed70072e00072dc0074e4007408 3) (.M 0 0 3 247 (.LM 15 0x84080082080076080085000083000080fc007ef40076e40072e00070d8007ad0006cd00068c40016c600160c 2) (.M 0 0 1 247 (.M 0 0 3 253 (.LM 42 0x84080082080076080085000083000080fc007ef40076e40072e00070d8007ad0006cd00068c40062a00052a0005200008a00008f1700931c00a12400a34300a54400440000ad4800448400428000407c005074003a70003e6c00386c003660003058002c50003a4000283c00af5b001442000e3e00140c00ae04000e04 2) (.M 0 0 2 251 (.L 48 0x315c913150910062b80050903168b9283291283a650050740068b80052a0005c9000486400520000106600100c008a00008f1700931c0062a000120c005e2700a1240068c40068bc00a34300a544006cd00044000070db00ad480072e000448400428000407c003a70003e6c00386c003660003058002c5000283c00af5b000e3e0076e4003a6400760800ae04000e04 36 49) (.M 0 0 3 254 (.M 0 0 2 253 (.LM 116 0x6e98373099377c61007c60006e60377a613e6a613d3661007a6c006a603d306d357a61007a603d6661006660335c61005c602e2c612e62590066b80062583362b9377861314859314659007ad40062b800628c0078600048583d7edd3d7ed53f6ed53148b931509116309131308d3150612450613c4e61007edc0078dc005090005060004e603f80dd3c80dd3368c5283291283a65334c61284c61274c61273661283261004658004c8c005074004e6c004c6000509f00509b0052a00050640052000062a0006290008a00008f1700931c0068c400a124007ad0007acc00a34300a544007ef4007cd400440000ad480080fc0080f80080dc006ed4006acc0066b8005c9000448400428000407c003a70003e6c00386c004864003660003058002c5000283c00af5b001066000e3e0083000080f0007cdc0068cc00789c006698005098004e98003a6400466000326000100c00820800ae04000e04 38) (.LM 372 0x6e98373099377c61006e98007c60006e60373099377a613778613e6a613e56613e40613d36610078dc007a6c006a600056600040603c80dd3d7edd3c7edd3d306d357a612b7a61207a610080dc007edc007cd4007cac007a60406add3f6add407ed53e7ed5407ad53f7ad53e7ad53e7ead3f7aad3e7aad3d306d3d66610080d4007ed4007ad4007eac007aac006a600066603d66dd4066d53f66d53d66d5407acd3f7acd3f7aad3d60ad3d2c6d2b6061355c61335c613036613d2c610060ac0066c00080cc007ecc007acc007ac000606c005c60007a58405ccd3f5ccd3d5ccd3d48c130306d3d2c6d3360612e60613d2c612e2c613d62592e62593d50590080b8007eb8007ab8006ab80066b8007a90007c800060600062580050584062b93f62b93d62b93562b93362b93d50ad3d62a13d6291315c913e7e813f7a813e7a813d306d3d62613148613048613d3a613d2c613d62593150593148592e48593146592846592836590062ac0080c4007ec4007ac40062b800629000609000628c00508c007e80007a8000506c007860004860003a600048583148b91848b931509130509116309131308d28308d282c8d3f3a813d3a813f7a753d3a6d28306d3150612e50612450611d50613c4e612b3261283059005ca0005090007a74005664005060004e60407ac53f7ac53568c53368c53560c53f6aad3e6aad3150ad3062a12e32a11630a1305c91283291284c8d31488d3f6a813e6a813f7a753d60753f50753d5075283a6d2b5065283a653d6061334c61314c61304c61284c61274c612736612036611d36612e32612832612432612e4659244659004658005098004e98004c8c00507400506c004e6c004c6000509f00509b0056a00052a00050640052000062a0006290008a00008f1700931c0068c400a124007ad0007acc007ac4007ac0007aa0007a6c00a34300a544007ef4007ef0007ed4008a0000520000440000ad480080fc0080dc0078dc007cd4006ed4006acc006ac0006ab80066b80060b8005c9000448400428000407c003a7000406c003e6c003a6c00386c005c64004864004c60003660004658003658003058002c5000283c00af5b0010ba001092001066000e3e00ad4800a54400a12400931c0085000080fc007ef80080f4007ef4007cf40080f0007ef0007edc007cdc007adc0078dc007cd4007ad4006ed4007ad0006ad0006ecc006acc0068cc0080c4007ec4007ac4006ac40068c40066c4006ac00066c00062c0006ab80066b80062b80060b8007cac007aac006aac0062ac0060ac007ea0007aa00062a00060a0005ca00056a00052a000789c006698006298006098005098004e98006090005c90005090005c8c00508c004c8c00488c004484007c80007a80006a8000428000407c006074005074004074003a7000606c00506c004e6c00406c003e6c003a6c00386c005c64005664004864003a64005c60004c60004860004660004060003a60003660003260004658003658003058002c5000283c00100c00840800ae04000e04008a00005200004400 38)) (.M 0 0 2 253 (.L 531 0x407c713e6e71006e700080f80080dc4040f94022dd0080dc00870000890c00808000887000886c00866000804418370d1137014038814480714470713e407144806d43806d40386d44306d448061438061437061008070007070004070008060007060407e71387e71207e71407071384e7144706d43706d40706d40306d407061384c6140704500709c007098007e7000706c0070441136e138309d382e9d3830993f3671383671387e6d387e61387e5d007098007e6c00706c007e60007060007e5c3830993f58712c4e713f7a6d387a6d3f306d3f7a61387a613f6c613f58613f40613d36613f6c5d3f585d3f405d36305d2c305d20305d00589c007a6c006c60005860004060006c5c2c309d3d306d367a612c7a61207a61367a5d2c7a5d00709c007a60007a5c385e9d3d306d3d68613436613d685d005e9c00686c006c6000686000685c2f309d3d2c6d342c6d365e61345e613d2c61342c61345e5d3d2c5d342c5d005e60005e5c007a580068582f309d3d2c6d342c6d2f62613d2c61342c612f2c612f625d2f2c5d3d2a5d342a5d2f2a5d3d62593462592f62593d50593450593d62553462552f62553d505534505500626000625c0062580050580062540050541536a12c5061314a613d3a61343a61313a612f3a61283661314a5d3d3a5d343a5d313a5d2f3a5d3d5059345059315059314a592f4a593d4659344659314659284659283659315055314a552f4a55344655314655284655007a8c00688c00628c00508c007c8000506c004a60003a60004a5c003a5c004a58004a54163095152e953d308d34308d31308d28308d282c8d407e813e7e81407a813f7a813e7a813d306d34306d28306d3d50613450613150612f50612550611d50613d505d34505d31505d2f505d25505d1d505d27305d283059282e550080dc007e80007a80005060004e6000505c4480e14380e13d7ee14070dd3868bd3f7ab13f6cb13d62a12f4aa11630a1152ea12f489d2f349d2f4a91284c8d314a8d3f6c813f3a813d3a813f7a753f62753d62753d50753450753150751736753f34753d34752f34753d626d34506d31506d283a6d3d306d34306d31306d44286d43286d2750691d50693d62613450613150612f50612c5061255061344c61314c61284c61274c612736612036611d36612f346128346125346143286134505d31505d2f505d25505d344c5d314c5d284c5d274c5d2f345d28345d25345d26305d3f265d3d265d2f46592546592f4655254655232c553f804d3d804d00465800509c005098004e98004c8c00507400506c004e6c004c6000509f00509b0052a00050680052000062b00062a0006294008a00008f1700931c0068c4006cbc0068bc006cb00068a000a124007ad8007ad0007ac4007ab0007aa0007a6c00a34300a544007ef4007ed800365c003654003644008a0000520000440000ad480080fc0080f80080f40080e0007ed80070d8007ad00070d0006cd0007ec4007ac4006cbc0068bc0062bc005e9400448400808000428000407c004070003a7000406c003e6c003a6c00386c005e68004a68004c60003660004658003658003058002e58008850008650003650003050002c5000804c00804400283c00af5b0012be00129600126a000e3e00ad4800a54400a12400931c00890c0089000087000083000080fc0080f8007ef80080f4007ef4007cf40080e0007ee0007ae0007cdc0070dc007ed8007ad80070d8007ad00070d0006cd0007ec4007ac40068c4006cbc0068bc0062bc007eb0007ab0006cb00062b0007aa00068a00062a0005ea00058a00052a0005e9c00589c00509c006898006298005098004e98006294005e94005094005e90004e90004a90005e8c00508c004c8c004a8c004484007c80007a80006c8000428000407c006874006274005e74005074004074008870004e70004070003a7000886c00866c00686c00626c00506c004e6c00406c003e6c003a6c00386c007e68007a68005e68005068004a68003a68008860008660005e60004c60004a60004660004060003a60003660003460007e5c007a5c005e5c004a5c003a5c00365c00345c00305c004658003658003058002e58007a54003654002e54002c54008850008650003650003050002c5000804c007e4c007a4c002e4c008044007044006e4400364400283c00120c00820800ae04000e04008a00005200004400 28 64) (.L 460 0x394c610072980072601836e539369939806d40386d008070407e71407071384e7140706d40306d407061384c6100709c007098007e7000706c38309d382e9d3830993f3671383671387e6d387e61387e5d007098007e6c00706c007e60007060007e5c3830993f58712c4e713f7a6d387a6d3f306d3f7a61387a613f6c613f58613f40613d36613f6c5d3f585d3f405d36305d2c305d20305d00589c007a6c006c60005860004060006c5c2c309d3d306d367a612c7a61207a61367a5d2c7a5d00709c007a60007a5c385e9d3d306d3d68613436613d685d005e9c00686c006c6000686000685c2f309d3d2c6d342c6d365e61345e613d2c61342c61345e5d3d2c5d342c5d005e60005e5c007a580068582f309d3d2c6d342c6d2f62613d2c61342c612f2c612f625d2f2c5d3d2a5d342a5d2f2a5d3d62593462592f62593d50593450593d62553462552f62553d505534505500726000626000625c0062580050580062540050541536a13978612c5061314a613d3a61343a61313a612f3a61283661314a5d3d3a5d343a5d313a5d2f3a5d3d5059345059315059314a592f4a593d4659344659314659284659283659315055314a552f4a55344655314655284655007a8c00688c00628c00508c00506c007860004a60003a60004a5c003a5c004a58004a54163095152e953d308d34308d31308d28308d282c8d3f7a813d306d34306d28306d3d50613450613150612f50612550611d50613c4e613d505d34505d31505d2f505d25505d1d505d27305d283059282e550078e4007e80007a80005060004e6000505c3c84e53d7ee13868bd3f7ab13f6cb13d62a12f4aa11630a1152ea12f489d2f349d2f4a91284c8d314a8d3f6c813f3a813d3a813f7a753f62753d62753d50753450753150751736753f34753d34752f34753d626d34506d31506d283a6d3d306d34306d31306d2750691d50693d62613450613150612f50612c5061255061344c61314c61284c61274c612736612036611d36612f34612834612534613d625d34505d31505d2f505d25505d344c5d314c5d284c5d274c5d2f345d28345d25345d26305d2f46592546592f4655254655232c5500465800509c005098004e98004c8c00507400506c004e6c004c6000509f00509b0052a00050680052000062b00062a0006294008a00008f1700931c0068c4006cbc0068bc006cb00068a000a124007ad8007ad0007ac4007ab0007aa0007a6c00a34300a544007ef4007ed800365c003654008a0000520000440000ad480080fc0084e40078e40080e00072e0007ed80070d8007ad00070d0006cd0007ec4007ac4006cbc0068bc0062bc005e9400448400428000407c003a7000406c003e6c003a6c00386c005e68004a68004c60003660004658003658003058002e58002c5000283c00af5b0012be00129600126a000e3e00ad4800a54400a12400931c0085000080fc007ef40084f00080e40078e40080e0007ee0007ae00072e0007ed8007ad80070d8007ad00070d0006cd0007ec4007ac40068c4006cbc0068bc0062bc007eb0007ab0006cb00062b0007aa00068a00062a0005ea00058a00052a000789c005e9c00589c00509c006898006298005098004e98006294005e94005094005e90004e90004a90005e8c00508c004c8c004a8c004484007a80006c8000428000407c006874006274005e74005074004074004e70003a7000686c00626c00506c004e6c004c6c00406c003e6c003a6c00386c007e68007a68005e68005068004a68003a68005e60004c60004a60004660004060003a60003660003460007e5c007a5c005e5c004a5c003a5c00365c00345c00305c004658003658003058002e58007a54003654002e54002c54002c5000283c00120c00840800ae04000e04008a00005200004400 24 57))))) (.M 0 0 3 254 (.M 0 0 0 247 (.M 0 0 2 247 (.L 165 0x3f6a55007e54006a541566d5337a553f3855007acc007e70007a543d5ccd3f32713d6055007ab80066b8007e640060540038543d62b93362b93f6265315c651c56553048552b2c550062b80060900056580048543148b93150913050912b3a59245055353a55303a55005090003a58003a54283291283a651d50591d50550050740038640050580050541630ad2856751c56652b326128465928465500508c006a74005674005664282c8d3538752b38753f54713554712b54712b58652830590054700058640050603f7ac53368c51950b13f6aa93556a93062a12b58a1152ea12a36712c3a65284c6128326128325d232c55005874005670003a7000546c00386c004c60003660004658003058002c50002834000a36000a04009e04009f20009d2000506400a93c00a7380062a000b35000b14c0068c400b76400b560007ad0007ac4007ac000bb6c00b968007ef4007ed4004c8c00aa0400bf7700bd7300a55600a55200c17c00c17800a54400a340009d34009b3000992c00972800a12400952400931c0080fc006acc0066b80060b80058ac0056a8005498005c90004864008d22008b1e0058af0058ab00106600c3800085000068cc0062c0005ab0006aac0058a0005098006074005c64003a6400326000325c002e54002c5400c20c00100c008c08008408008a00005a00 21 63) (.M 0 0 2 253 (.M 0 0 1 254 (.LM 101 0x7c5c3e6a5d3e3e5d006a5c003e5c357a5d1f7a5d007a5c3d665d00665c335c5d005c5c2e605d00605c30485d00485c24625d006290316891345c910068b8007c7c007a7c347ab93e387d3d387d3e7a710060900066c00066b8007ad0007acc007ab8007a703d66d13d6acd3d6ab93d5671007ad4007aac3d7ed53f6ed53d7ead3f6ead31505d007edc00505c3f80dd376aad3e6a7d3d6071334c5d304c5d284c5d28325d0050640062a00068c4007ad0007ac0007ef4007cd4004c5c0080fc0080f80080dc006ed4006acc006ab80066b80060b800549800567000386c00365c002e54002a4c0026300058af0058ab0010ba001092001066000832008300007cf40068cc005ab0006aac006698006098005098005c90006a7c006070003e7000325c00100c008208000804005a00 23) (.LM 103 0x6658336059333059006660006058337a61304859007a600048583d3661245059303a59005090007a6c003a582832913d7e6d283a651d50590060900066c0007acc005074007e6c0050583d6acd2856753f386d284659007ad400508c005674007e703d7ed53f6ed5282c8d2b38753f6e713f54712b5471283059007edc0054700050603f80dd3f6aa92b58a13756712a3671284c612832610050640062a00068c4005670003a7000546c00386c004c60003660004658003058002c50002834000a36007ad0000a04007ef4007ed4004c8c00aa0400a55600a54400a34000a12400931c0080fc0080dc006ed4006acc0066b80058ac0056a8005498004864008b1e0058af0058ab0010ba001066008300005ab0006eac006aa80058a0005098006074003a6400326000100c008208008a00005a00 22)) (.M 0 0 1 254 (.L 121 0x363055006c60006c54363e61366255006c7c003e60006254154cc515549936367d1f546d36386d1f5461003054003660006cc4005498006c7000546c0054600054543648c51836a9152ea92a36993656712a386d2a385d006cac006c90005470363aad3632912a56712b3a71365065365061006ca0005674363aa12b507500507400506436589128327528486528466100629800589000509000508c314699286291315c912c329128628d315c8d315c550062b8006c740058643168b92b58a12e488d3660753658753660712c4a652c3a652e46550062a0006290004a64005e970068c40068bc0068b8004654006cd0006cc0004c8c0070db0072e00060b80058ac0056a8005498005c90005874005670003a7000386c00486400385c00365c002e54002a4c0026300058af0058ab0010660008320076e4006cb0005ab00058a0005894005c8c00488c00547c006074006070004c6c003a6400466000366000100c007608000804005a00 21 54) (.LM 51 0x5074285675283275284865005090005674286291315c912b38752b54710062b80054703168b92b58a12a36710062a0003a7000546c00386c003660003058002c50002834000a360068c40068b8000a04006cd000aa0400a5560070db00a54400a34000a12400931c0072e00058ac0056a8005c90004864008b1e0058af0010660076e4005ab00058a0003a6400100c007608008a00005a00 29)))) (.M 0 0 1 251 (.M 0 0 2 253 (.LM 107 0x6e98373099377c61007c60006e60377a613e6a613d3661007a6c006a603d306d357a61007a603d6661006660335c61005c602e2c612e62590066b80062583362b9377861314859314659007ad40062b800628c0078600048583d7edd3d7ed53f6ed53148b931509116309131308d3150612450613c4e61007edc0078dc005090005060004e603f80dd3c80dd3368c5283291283a65334c61284c61274c612736612832610050740050640062a00062900068c4004658007ad0007acc004c8c004e6c004c6000509f00509b007ef4007cd40052a00052000044000080fc0080f80080dc006ed4006acc0066b8005c9000448400428000407c003a70003e6c00386c004864003660003058002c50002834001066000a360083000080f0007cdc0068cc00789c006698005098004e98003a6400466000326000100c008208000a04 38) (.M 0 0 2 251 (.L 36 0x315c913150910062b80050903168b9283291283a650050740062a00068c40068b8006cd00052a00052000044000070db0072e0005c9000448400428000407c003a70003e6c00386c004864003660003058002c50002834001066000a360076e4003a6400100c007608000a04 36 49) (.LM 357 0x6e98373099377c61006e98007c60006e60373099377a613778613e6a613e56613e40613d36610078dc007a6c006a600056600040603c80dd3d7edd3c7edd3d306d357a612b7a61207a610080dc007edc007cd4007cac007a60406add3f6add407ed53e7ed5407ad53f7ad53e7ad53e7ead3f7aad3e7aad3d306d3d66610080d4007ed4007ad4007eac007aac006a600066603d66dd4066d53f66d53d66d5407acd3f7acd3f7aad3d60ad3d2c6d2b6061355c61335c613036613d2c610060ac0066c00080cc007ecc007acc007ac000606c005c60007a58405ccd3f5ccd3d5ccd3d48c130306d3d2c6d3360612e60613d2c612e2c613d62592e62593d50590080b8007eb8007ab8006ab80066b8007a90007c800060600062580050584062b93f62b93d62b93562b93362b93d50ad3d62a13d6291315c913e7e813f7a813e7a813d306d3d62613148613048613d3a613d2c613d62593150593148592e48593146592846592836590062ac0080c4007ec4007ac40062b800629000609000628c00508c007e80007a8000506c007860004860003a600048583148b91848b931509130509116309131308d28308d282c8d3f3a813d3a813f7a753d3a6d28306d3150612e50612450611d50613c4e612b3261283059005ca0005090007a74005664005060004e60407ac53f7ac53568c53368c53560c53f6aad3e6aad3150ad3062a12e32a11630a1305c91283291284c8d31488d3f6a813e6a813f7a753d60753f50753d5075283a6d2b5065283a653d6061334c61314c61304c61284c61274c612736612036611d36612e32612832612432612e46592446590050740050640062a00062900068c4004658007ad0007acc007ac4007ac0007aa0005098004e98004c8c005074007a6c00506c004e6c004c6000509f00509b007ef4007ef0007ed40056a00052a00052000044000080fc0080dc0078dc007cd4006ed4006acc006ac0006ab80066b80060b8005c9000448400428000407c003a7000406c003e6c003a6c00386c005c64004864004c60003660004658003658003058002c500028340010ba001092001066000a360085000080fc007ef80080f4007ef4007cf40080f0007ef0007edc007cdc007adc0078dc007cd4007ad4006ed4007ad0006ad0006ecc006acc0068cc0080c4007ec4007ac4006ac40068c40066c4006ac00066c00062c0006ab80066b80062b80060b8007cac007aac006aac0062ac0060ac007ea0007aa00062a00060a0005ca00056a00052a000789c006698006298006098005098004e98006090005c90005090005c8c00508c004c8c00488c004484007c80007a80006a8000428000407c006074005074004074003a7000606c00506c004e6c00406c003e6c003a6c00386c005c64005664004864003a64005c60004c60004860004660004060003a60003660003260004658003658003058002c5000283400100c008408000a04005200004400 38))) (.M 0 0 1 254 (.M 0 0 2 251 (.LM 381 0x4a38255e39254639232c39004658005e38232a592f5c392e2c392f2a39232a39005c58005e540046542e2a592f6c552e6c55236c55005c58006c542e36592e6055363055303055006cb8005c6c006c60006060365eb93648b9365e91365e8d2e706d2e606d303e6d363e61303e61303261006cbc006090006c7c00607c00706c0060640060600060543648bd306c9136488d36387d30387d36367d30367d38386d36386d30386d2e386d306865306861363261343261306855363255343255006c90007070006c70006070005c70006c6400686436589136509136329136508d36308d36307d306c712e6c71386a71384071364071363271386a6d35386d366865365065343a65365061365055006ca0005890007080006c80006874006a70006a6c002c38363aa12c3291383a81363a81363881363a7d36367d386c75346c75356c71363a71356c6d363a6d252839162839006c740058640028382c329128329136428136427d303a7d3842753642751f4075343275354071203e713450652c50653642652c4265283a652f30552e3055283055233055193055282e55253051141839002830003054003050002c50002c3800305b00386400366000428000427c00407c004274004070003e70003e6c004264003e6000428300427f0044840044000052000052a000507400506400506000505c3660b928327528486528486128466128485d28465d006cc000509000508c3668c1286291315c9128628d315c8d34265534784d0078d00068c00062b8386ed53c66d13c5cd1345cc13668bd3868b93668b93168b93668a1152ea1143095305c9131488d2f488d2e488d28308d25308d386a813660753432753660712e327136606d2e306d345c65305c652c4a65213a65345c612f4a612f32612e326128326125326124326128325d24325d182e550050640062a0006290005e90004a64005e970068c40068bc0068b80068a00070d40078d00070d0006cd0006cc00070db0072e00072dc0070dc006ed40078cc006acc0066b80060b8005e90005c90004274004070003a70003e6c00386c005e64005c64004a64004864003e6000326000365c00325c00305c002e54002a4c002a38002630001c300010ba0010920010660008320076e40072e00072dc0070dc0070d80070d4006ed4006cd40078d00070d0006cd00078cc006acc0068cc0068c40068c0006cbc0068bc0078b80066b80062b80060b8005eb8006cb0006ca00068a00062a00058a00052a0005e94005894006090005e90005c90005890005090005e8c005c8c00508c004a8c00488c007084006c84005884004484006c80006a80004280006c7c00607c00427c00407c006874006074005074004274004074003e74006070005c70004070003e70003a7000606c005c6c003e6c003a6c00386c006064005e64005c64004a64004864004264003a64003864005e60005c60004a60004860004660003e6000366000326000485c00465c00365c00325c00305c004658003658003054002e54002c54003050002c5000784c002a4c002a38002838002630001c3000100c007608000804005200004400 14) (.M 0 0 2 253 (.M 0 0 0 253 (.LM 355 0x6e98373099372e99377e61377c5d006e98007e60006e60007c5c3730993f7a61377a613f56612b4c613e6a5d3e565d005698007a60006a5c00565c2b2e993d66613d2e61357a5d2b7a5d006660007a5c335c613d665d005c6000665c3360612e60613d2c612e2c61335c5d3d2a5d3d62592e62592e6059303a593030593d2a59006060005c5c006258003a58007a543778613048613d3a6133605d2e605d3d2a5d2e2a5d3d50593150591d50593148593048592e48592e32592430593d62552e62553d50550060ac0066c0007acc0066b8007860004860003a6000605c0050580048580032580062540050543d6acd3362b93f7aad3d62a13d62613150612e50612450611d50613c4e613d2c613d625d31485d30485d3d3a5d3d62593150592450591d50591950593146592e46592846592446592830593150553148552e4855314655284655242e550062ac007ad4007ac40062b8007eac007aac00629000609000628c00508c005060004e6000485c003a5c0046580048540046543d7edd3d7ed53f6ed53148b91748b93d7ead3f6ead2e48a12b3099315091305091152e91312e8d282e8d3d4c61334c61314c61304c61284c61274c612b326131505d2e505d24505d1d505d232a59282e55232e55007edc007adc0078dc005ca0005090007a74005664005064004c6000505c00465c3f80dd3d80dd3c80dd3c7cdd3368c53f6aad3e6aad376aad3150ad3062a12e32a11630a1152ea13d6099315099305c91283291284c8d31488d2e488d28308d3062753d60753d50753150752b5065283a652e3261283261243261262e61334c5d314c5d304c5d284c5d234c5d2e325d28325d24325d3d265d1d30591930592e46552446553d26553d804d0050740050640062a00062900068c4007ad0007acc007ac4007ac0007aa0007ef4007cf0007ed4007cd40046540080fc0080f80080f40080dc0078dc007cd4006ed4006acc0066b80060b8005698005098004e98005c90004c8c005074003a7000386c005c64004864004e60003a60003260004c5c003a5c00365c00325c00305c002e5400804c002a4c00263000509f00509b0010ba0010920010660008320083000080fc0080f80080f4007ef40080f0007cf0007edc007cdc007adc0078dc007cd4007ad4006ed4007ad0006acc0068cc007ac40068c40066c40066c00062c00066b80062b80060b8007aac006eac006aac0062ac0060ac007aa00062a00060a0005ca00056a00052a000789c006698006298006098005698005098004e98006090005c90005090005c8c00508c004c8c00488c006274006074005074003a7000386c005c64005664004864003a64005c60004c60004860004660003a60003260007c5c007a5c005c5c00485c00465c003a5c00365c00325c00305c004658003a58003258003058007a54002e54002c5400804c007a4c002e4c002a4c00263000100c008208000804005200 38) (.LM 92 0x5c5c2e665d2e605d00665c00605c337a5d30485d007a5c00485c24625d3d365d006290007a6c316891345c913d3e6d0068b8007a7c347ab93d367d3d386d0060900066c00066b8007ad0007acc007ab8007a703d66d13d6acd3d6ab93d4071007ad4007a803d7ed53f6ed53d38813d3a7131505d007edc007a7400505c3f80dd3d60753d427533365d30365d28365d28325d0050640062a00068c4007ad0007ac0007ef400365c0080fc0080dc006ed4006acc006ab80066b80060b8004274004070003a70003e6c00386c00365c002e54002a4c00263000428300427f0010ba0010920010660008320083000068cc005c90007a8400448400607400666c00606c00506c00325c00100c008208000804004400 23)) (.M 0 0 0 253 (.LM 385 0x6e98373099372e99377e61377c5d006e98007e60006e60007c5c3730993f7a61377a613778613f56612b4c613e6a5d3e565d0078dc005698007a60006a5c00565c3c80dd3d7edd3c7edd2b2e993d66613d2e61357a5d2b7a5d0080dc007edc007cd4007cac006660007a5c406add3f6add407ed53e7ed5407ad53f7ad53e7ad53e7ead3f7aad3e7aad335c613d665d0080d4007ed4007ad4007eac007aac005c6000665c3d66dd4066d53f66d53d66d5407acd3f7acd3f7aad3d60ad3360612e60613d2c612e2c61335c5d3d2a5d3d62592e62592e6059303a593030593d2a590060ac0066c00080cc007ecc007acc007ac0006060005c5c006258003a58007a54405ccd3f5ccd3d5ccd3d48c13048613d3a6133605d2e605d3d2a5d2e2a5d3d50593150591d50593148593048592e48592e32592430593d62552e62553d50550080b8007eb8007ab80066b8007a90007860004860003a6000605c0050580048580032580062540050544062b93f62b93d62b93362b93d50ad3d62a13d6291315c913d62613150612e50612450611d50613c4e613d2c613d625d31485d30485d3d3a5d3d2a5d3d62593150592450591d50591950593146592e46592846592446592830593d62553150553148552e4855314655284655242e550062ac0080c4007ec4007ac40062b800629000609000628c00508c005060004e6000485c003a5c0046580048540046543148b91748b92e48a12b3099315091305091152e91312e8d282e8d3d4c61334c61314c61304c61284c61274c612b326131505d2e505d24505d1d505d232a59282e55232e55005ca0005090007a74005664005064004c6000505c00465c407ac53f7ac53368c53f6aad3e6aad3150ad3062a12e32a11630a1152ea13d6099315099305c91283291284c8d31488d2e488d28308d3062753d60753d50753150752b5065283a652e3261283261243261262e61334c5d314c5d304c5d284c5d234c5d2e325d28325d24325d1d30591930592e46552446550050740050640062a00062900068c4007ad0007acc007ac4007ac0007aa0007ef4007ef0007ed40046540080fc0080dc0078dc007cd4006ed4006acc0066b80060b8005698005098004e98005c90004c8c005074003a7000386c005c64004864004e60003a60003260004c5c003a5c00365c00325c00305c002e54002a4c00263000509f00509b0010ba0010920010660008320085000080fc007ef80080f4007ef4007cf40080f0007ef0007edc007cdc007adc0078dc007cd4007ad4006ed4007ad0006ecc006acc0068cc0080c4007ec4007ac40068c40066c40066c00062c00066b80062b80060b8007cac007aac006aac0062ac0060ac007aa00062a00060a0005ca00056a00052a000789c006698006298006098005698005098004e98006090005c90005090005c8c00508c004c8c00488c006274006074005074003a7000386c005c64005664004864003a64005c60004c60004860004660003a60003260007c5c007a5c005c5c00485c00465c003a5c00365c00325c00305c004658003a58003258003058007a54002e54002c54002a4c00263000100c008408000804005200 38) (.L 94 0x3d1e31007a3c007a303d643d3d643132283100645000643c321c51321c3d0064383d1c3d327a39007a383d2c39007a583d6459322c39006458322a590064543d2a59327a55323055006460007a54322e613d3055007a6000645c3d2e61327a5d007a5c3d365d007a6c3d3e6d007a7c3d367d3d386d007a703d4071007a803d38813d3a71007a74002838001e303d66c93d60753d427532365d1418390f2831002830007acc007ac0003054002c50002c3800305b007ef400366000365c0080fc0066b80060b8004274004070003a70003e6c00386c00365c00305c002e54002a4c002630001c3000428300427f0010ba0008320085000066c8007a8400448400607400646c002c5400283c001e3800100c008408000804004400 12 61)))) (.M 0 0 2 251 (.LM 382 0x4a38255e39254639232c39004658005e38232a592f5c392e2c392f2a39232a39005c58005e540046542e2a592f6c552e6c55236c55005c58006c542e36592e6055363055303055006cb8005c6c006c60006060365eb93648b9365e91365e8d2e706d2e606d303e6d363e61303e61303261006cbc006090006c7c00607c00706c0060640060600060543648bd306c9136488d36387d30387d36367d30367d38386d36386d30386d2e386d306865306861363261343261306855363255343255006c90007070006c70006070005c70006c6400686436589136509136329136508d36308d36307d306c712e6c71386a71384071364071363271386a6d35386d366865365065343a65365061365055006ca0005890007080006c80006874006a70006a6c363aa12c3291383a81363a81363881363a7d36367d386c75346c75356c71363a71356c6d363a6d006c74005864002c380e28952c329128329136428136427d303a7d3842753642751f4075343275354071203e713450652c50653642652c4265283a652f30552e3055283055233055193055282e55253051252839162839162639002838003054003050002c50002c4c00305b00386400366000428000427c00407c004274004070003e70003e6c004264003e6000428300427f0044840044000052000052a000507400506400506000505c3660b928327528486528486128466128485d28465d006cc000509000508c3668c1286291315c9128628d315c8d34265534784d0078d00068c00062b8386ed53c66d13c5cd1345cc13668bd3868b93668b93168b93668a1152ea1143095305c9131488d2f488d2e488d28308d25308d386a813660753432753660712e327136606d2e306d345c65305c652c4a65213a65345c612f4a612f32612e326128326125326124326128325d24325d182e551526390050640062a0006290005e90004a64005e970068c40068bc0068b80068a00070d40078d00070d0006cd0006cc00070db0072e00072dc0070dc006ed40078cc006acc0066b80060b8005e90005c90004274004070003a70003e6c00386c005e64005c64004a64004864003e6000326000365c00325c00305c002e5400784c002a4c0028380026380010ba001092001066000c3a0076e40072e00072dc0070dc0070d80070d4006ed4006cd40078d00070d0006cd00078cc006acc0068cc0068c40068c0006cbc0068bc0078b80066b80062b80060b8005eb8006cb0006ca00068a00062a00058a00052a0005e94005894006090005e90005c90005890005090005e8c005c8c00508c004a8c00488c007084006c84005884004484006c80006a80004280006c7c00607c00427c00407c006874006074005074004274004074003e74006070005c70004070003e70003a7000606c005c6c003e6c003a6c00386c006064005e64005c64004a64004864004264003a64003864005e60005c60004a60004860004660003e6000366000326000485c00465c00365c00325c00305c004658003658003054002e54002c54003050002c5000784c002c4c002a4c002a3800283800263800100c007608000c04005200004400 14) (.M 0 0 2 253 (.M 0 0 0 253 (.LM 360 0x6e98373099372e99377e61377c5d006e98007e60006e60007c5c3730993f7a61377a613f56612b4c613e6a5d3e565d005698007a60006a5c00565c2b2e993d66613d2e61357a5d2b7a5d006660007a5c335c613d665d005c6000665c3360612e60613d2c612e2c61335c5d3d2a5d3d62592e62592e6059303a593030593d2a59006060005c5c006258003a58007a543778613048613d3a6133605d2e605d3d2a5d2e2a5d3d50593150591d50593148593048592e48592e32592430593d62552e62553d50550060ac0066c0007acc0066b8007860004860003a6000605c0050580048580032580062540050543d6acd3362b93f7aad3d62a13d62613150612e50612450611d50613c4e613d2c613d625d31485d30485d3d3a5d3d62593150592450591d50591950593146592e46592846592446592830593150553148552e4855314655284655242e550062ac007ad4007ac40062b8007eac007aac00629000609000628c00508c005060004e6000485c003a5c0046580048540046543d7edd3d7ed53f6ed53148b91748b93d7ead3f6ead2e48a12b3099315091305091152e91312e8d282e8d3d4c61334c61314c61304c61284c61274c612b326131505d2e505d24505d1d505d232a59282e55232e55007edc007adc0078dc005ca0005090007a74005664005064004c6000505c00465c3f80dd3d80dd3c80dd3c7cdd3368c53f6aad3e6aad376aad3150ad3062a12e32a11630a1152ea13d6099315099305c91283291284c8d31488d2e488d28308d3062753d60753d50753150752b5065283a652e3261283261243261262e61334c5d314c5d304c5d284c5d234c5d2e325d28325d24325d3e265d3d265d1d30591930592e46552446553d26553d804d0050740050640062a00062900068c4007ad0007acc007ac4007ac0007aa0007ef4007cf0007ed4007cd40046540080fc0080f80080f40080dc0078dc007cd4006ed4006acc0066b80060b8005698005098004e98005c90004c8c005074003a7000386c005c64004864004e60003a60003260004c5c003a5c00365c00325c00305c002e5400804c007c4c007a4c002e4c002a4c00263800509f00509b0010ba001092001066000c3a0083000080fc0080f80080f4007ef40080f0007cf0007edc007cdc007adc0078dc007cd4007ad4006ed4007ad0006acc0068cc007ac40068c40066c40066c00062c00066b80062b80060b8007aac006eac006aac0062ac0060ac007aa00062a00060a0005ca00056a00052a000789c006698006298006098005698005098004e98006090005c90005090005c8c00508c004c8c00488c006274006074005074003a7000386c005c64005664004864003a64005c60004c60004860004660003a60003260007c5c007a5c005c5c00485c00465c003a5c00365c00325c00305c004658003a58003258003058007a54002e54002c5400804c007c4c007a4c002e4c002a4c00263800100c008208000c04005200 38) (.LM 92 0x5c5c2e665d2e605d00665c00605c337a5d30485d007a5c00485c24625d3d365d006290007a6c316891345c913d3e6d0068b8007a7c347ab93d367d3d386d0060900066c00066b8007ad0007acc007ab8007a703d66d13d6acd3d6ab93d4071007ad4007a803d7ed53f6ed53d38813d3a7131505d007edc007a7400505c3f80dd3d60753d427533365d30365d28365d28325d0050640062a00068c4007ad0007ac0007ef400365c0080fc0080dc006ed4006acc006ab80066b80060b8004274004070003a70003e6c00386c00365c002e54002a4c00263800428300427f0010ba001092001066000c3a0083000068cc005c90007a8400448400607400666c00606c00506c00325c00100c008208000c04004400 23)) (.M 0 0 0 253 (.LM 394 0x6e98373099372e99377e61377c5d006e98007e60006e60007c5c3730993f7a61377a613778613f56612b4c613e6a5d3e565d0078dc005698007a60006a5c00565c3c80dd3d7edd3c7edd2b2e993d66613d2e61357a5d2b7a5d0080dc007edc007cd4007cac006660007a5c406add3f6add407ed53e7ed5407ad53f7ad53e7ad53e7ead3f7aad3e7aad335c613d665d0080d4007ed4007ad4007eac007aac005c6000665c3d66dd4066d53f66d53d66d5407acd3f7acd3f7aad3d60ad3360612e60613d2c612e2c61335c5d3d2a5d3d62592e62592e6059303a593030593d2a590060ac0066c00080cc007ecc007acc007ac0006060005c5c006258003a58007a54405ccd3f5ccd3d5ccd3d48c13048613d3a6133605d2e605d3d2a5d2e2a5d3d50593150591d50593148593048592e48592e32592430593d62552e62553d50550080b8007eb8007ab80066b8007a90007860004860003a6000605c0050580048580032580062540050544062b93f62b93d62b93362b93d50ad3d62a13d6291315c913d62613150612e50612450611d50613c4e613d2c613d625d31485d30485d3d3a5d3d2a5d3d62593150592450591d50591950593146592e46592846592446592830593d62553150553148552e4855314655284655242e550062ac0080c4007ec4007ac40062b800629000609000628c00508c005060004e6000485c003a5c0046580048540046543148b91748b92e48a12b3099315091305091152e91312e8d282e8d3d4c61334c61314c61304c61284c61274c612b326131505d2e505d24505d1d505d232a59282e55232e55005ca0005090007a74005664005064004c6000505c00465c407ac53f7ac53368c53f6aad3e6aad3150ad3062a12e32a11630a1152ea13d6099315099305c91283291284c8d31488d2e488d28308d3062753d60753d50753150752b5065283a652e3261283261243261262e61334c5d314c5d304c5d284c5d234c5d2e325d28325d24325d3e265d3d265d1d30591930592e46552446553d26550050740050640062a00062900068c4007ad0007acc007ac4007ac0007aa0007ef4007ef0007ed40046540080fc0080dc0078dc007cd4006ed4006acc0066b80060b8005698005098004e98005c90004c8c005074003a7000386c005c64004864004e60003a60003260004c5c003a5c00365c00325c00305c002e54007c4c007a4c002e4c002a4c00263800509f00509b0010ba001092001066000c3a0085000080fc007ef80080f4007ef4007cf40080f0007ef0007edc007cdc007adc0078dc007cd4007ad4006ed4007ad0006ecc006acc0068cc0080c4007ec4007ac40068c40066c40066c00062c00066b80062b80060b8007cac007aac006aac0062ac0060ac007aa00062a00060a0005ca00056a00052a000789c006698006298006098005698005098004e98006090005c90005090005c8c00508c004c8c00488c006274006074005074003a7000386c005c64005664004864003a64005c60004c60004860004660003a60003260007c5c007a5c005c5c00485c00465c003a5c00365c00325c00305c004658003a58003258003058007a54002e54002c54007c4c007a4c002e4c002a4c00263800100c008408000c04005200 38) (.L 417 0x176049175c4900605c005c5c005c4830305d2e2a5d2e68552e36552e60492e2649006060006854003654005c4c006048005c48302a612e2a5d3462553062551b62553446552e46552e6c4d2e6c49306249312a49362649006254004654006c4c002e48002a4834488d122a5d344a55124a55314655232c55312655366a4d30664925644900689400649400689000688c004658006a4c00624c00664800644834269532269534269134268d30365d232659231c5935664d314a4d244a4d234a4d332649322649234a3925263900606c005c6c00664c00644c004a4c30306d2e306d305c61367a4d357a4d337a4d327a4d257a4d247a4d237a4d257a39237a39005c60007a4c007a48007a382e2c61346c552e6c553d2c4d3d2c493326493226493d2c39007a58005c58006c5400684c00664c00644c3d64592e4859366a5534644d332c4d322c4d341c4d331c4d321c4d332c493d6439346439332c39322c39006658006458004858006a542e6c5d247a59332a59322a59356655006060006c5c007a58006658006654006454006054322a953d488d302a61366a5d3d2a59332a59337a55327a55307a55346655346455333255333055323055006494007a90006664006660006460006a5c007a54006c54006a54322e953d4a913d4a8d333065332e65332e61322e61356c5d35665d356c553d4a553d3055362e55007a94007a60006660006c5c006a5c00665c00645c3d2e953d2e61332e61367a5d357a5d337a5d327a5d007a5c3d365d007a6c3d3e6d007a7c3d387d3d367d3d386d3d385d007a703d4071252e55252e4d252a4d007a80004a5c004a54004a4c152e95132e953d3a813d38813d3a7d3d367d3d3a713d3a6d25505d3d3a5d007a7400505c002c383d66c9326895324895325c9131488d2e488d3d42813d427d3d60753d42751f40753d6071203e713d606d2e306d335c652e326133365d32365d30365d28365d1d365d28325d2e2a5d252a5d3d265d2e32552532552e30552530552330551930551b2e55192e55182e553d26553d26491626491628391626390050640062a00062940062900068c4006cb80068b8006894002838007ad8007ad0007acc007ac0007a84006458003058003054002c50002c4c00305b007ef400386400646000366000385c00365c003654002e480080fc006acc0066b80064b80060b8005c9000428000427c00407c004274004070003e70003a70003e6c003a6c00386c005c64004a6400326000385c00365c00325c00305c002e54007a4c002e4c002a4c007a3800283800263800428300427f0010ba001092001066000c3a0085000080fc007ef4007ad8007ad4006cd4007ad0006cd0006acc0068cc0068c80066c80068c40066c00062c00066b80064b80060b80062a0007a94006894006494006294005094006490005c90004a90005c8c004a8c00488c007a84004484007a80004280007a7c00427c00407c006074004274004074003e74006070004070003e70003a7000666c00646c00626c00606c005c6c00506c003e6c003a6c00386c006664005c64004a64003864006460005c60004a60004660003660003260007a5c005c5c004a5c00385c00365c00325c00305c006458004658003058007a54003654003254003054002e54002c54002c50007a4c002e4c002c4c002a4c007a48006c48006648006448002e48002a48002648007a3800283800263800100c008408000c04004400 18 23))))))) (.M 0 0 3 253 (.M 0 0 2 253 (.L 17 0x3f7ad53f6ed5007edc007ad43f80dd3d66d5007acc007ef40080fc0080dc006ed4006acc0066c00014c200830000140c008208 53 63) (.M 0 0 2 251 (.M 0 0 1 251 (.L 42 0x2b54712b3a710056740054702b58752c50752a36710058ac0056a800546c0058af0058ab005ab0005074005a000052000050a60062a00068c4006cd00044000070db0072e000448400428000407c005074003a70003e6c00386c003660003058002c50003a40002834001442000a360076e40058a000140c007608000a04 28 43) (.M 0 0 1 254 (.M 0 0 0 251 (.L 97 0x361e31006c3c006c3036603d36603130283100605000603c301c51361c3d301c3d366239006238006038306239316039302c39312a39006058006254302a59316855006854006054303055342e55302e5500606000685c00605c302e61346c5d306c5d006c5c36365d006c6c363e6d006c7c36367d36386d006c70364071006c80363881363a71006c74002838001e303668c13666c13666753642751418390f28310028300068c40068c0003054002c50002c3800305b006cd0006ccc00366000365c0070db0072e00066c0004274004070003a70003e6c00386c00365c00305c002e54002a4c002a38002630001c3000428300427f0014c20008320076e4006cc40062c0006c84004484006674002c5400283c001e3800140c007608000804004400 12 54) (.L 429 0x361e31006c3c006c3036603d36283d366031302831301e31006c50006050006c3c00603c361c51301c5130283d361c3d301c3d366239362c39006c5800605000603c006238006038366059301c51301c3d306239366039316039302c39312a39006058006254362a59302a59316855006c58006c54006854006054362a59366855316055364655344655304655363055343055303055342e55302e55006c8c00688c00608c006c6000686000606000685c00605c344c8d362e8d342e8d302e8d362e61342e61302e61346c5d306c5d006898006c5c006058346c9934366136365d34365d30365d303059232e55006c98006c8c00608c006c6c00686c00606c006c6000606000465c004654002c38365499306c8d30668d36548d152e8d36706d34706d30706d306c6d363e6d306c61306661363e6136705d34705d30705d304c5d234c5d162839006ca800668c006c7c00706c003e6c006660003e6000705c004c5c002838001e303638a93636a9346c99175499364e9933548d36387d36367d346c6d1f546d38386d36386d30386d3354611f5461346c5d38385d36385d30385d1418390f283100283c002830003054002c50002c3800305b00366000365c0066a8006c9c00549800548c007070006c7000607000546c00546000545c3338a91836a936569d2a36992a368d36387d18367d336c71306c71386a71336a713856713656711f5471365071353a71386a6d1f546d36506d353a6d35386d2a386d386a5d36505d353a5d36385d35385d34385d30385d2a385d1d385d00385c0070ac006cac006ca000569c006a74006a70005670005470006a6c383aad363aad363aa9363aa12b389d363a7d36387d386c75356c752a56751f5675356c71346c712a5671363a712b3a71356c6d346c6d363a6d34505d006cc0006c7400567400547400505c386ed53668c53868c13668c13666c1386aad3658ad3658a93356a93668a11732a136669d2b549d36669936587d36387d3666753566753858753658752b58752a58752c5075366671355671333a71303a71283a7136666d34506d234c6d343a6d333a6d303a6d283a6d283a6536665d334c5d304c5d284c5d182e55004654004c8c004c5c0058ac0058a80056a800549c00549800548c00587c00567c00587400567000546c0054600058af0058ab005ab0005074005a000052000050a60062a00068c40068c00068a000685c0070d80070d40070d0006cd0006ccc0070db0072e00072dc0070dc006ed4006acc0068c00066c0006874006674006074005074003a70003e6c003a6c00386c003e60003a5c00385c00365c00325c00305c002e54002a4c003a40002a38002630001c300014c20014420008320076e40072e00072dc0070dc0070d80070d4006ed4006cd40070d0006cd0006ccc006acc006cc40068c40068c00066c00062c00070b0006cb0005ab0006cac006aac0066ac0058ac006ca80066a80058a80056a8006ca00068a00062a00058a000669c00569c00549c006898006698006098005498005098004e9800548c004c8c006c7c00587c00567c00547c006a74006874006674006074005674005474005074003e74006870006670006070005470005070004e70003e70003a7000686c00666c00606c00506c004c6c00466c003e6c003a6c00386c003a64003e6000366000465c003a5c00385c00365c00325c00305c003058003054002e54002c54002c50002a4c003a4000283c002a38002838001e38002630001e30001c3000140c007608000804005a00005200 12 54)) (.LM 871 0x8ac44528c5451cc5452c51451c51450051455239292e39292239008a58005244008a38005238002e380028004528c5451c59450459455a51296845296839455039295039453a39293a394538392938394536392936391736391b2639167609146801002c4c00223800225200224e007658006850006250005a5000364c006844006044006838005038003a38003838003638002c083b6c592d4451341c51311c511b624d3462453426453126453026453462392862391d62391c62391b6239162a09006c5800625000445000684c00624c00604c006238002a083660594550512d5051225051311c5130624d31604d342c4d302c4d312a4d341c4d311c4d301c4d342c45302c45316039342c39302c39312a391530091450010068580060580062540050500030083b2a59362a59342a59302a59316855286451187609157609182e090064a0007660007658006c58006858007654006c54006854006054008a08002e080253153476a53276a13b6c6102505d023a5d3b2a59362a59342a593b6c553b6855366855316055364a55344a55363055343055303055342e55302e55453a512d3a51283a51223a512838512976092876094574092974091d74093476013b52013b3c01143a01008ae80076a40074a40076a0006c94006894007678007474006c6000686000606000685c00605c003a50003850007600453ae93b3aa53a3aa53b3aa1323aa1362e95342e953b3a793a7675143a71362e61342e61302e61346c5d306c5d023a5d1d64514556512d56512256511d76091456013b3a01007674006474006c5c0060580056503b3aa53b3aa1323aa13b3a793b72753a727532727539507545546d34366136365d34365d30365d4554593030592b64514554512d54512b54510064ac0072a0007274006c6c00686c00606c00546c007660006c600060600054580054503238ad1636a91436a93b38a53b38a13938a13b38793a6e75396e753b38753938753b687139687132687136706d34706d30706d306c6d363e6d2a386d306c61306661363e613b2e6136705d34705d30705d1776093b3801006c7c006e7400767000727000687000647000547000706c00666000765c00705c326cad3238ad3b38a53b38a13938a13238a136387d36367d3b38793770753b38753938753738753238753b70713970713770713270713b6c71396c71346c714556712a5671346c6d38386d36386d30386d333e613b705d346c5d38385d36385d30385d006cac00667c007074007070006c70006070005670363aad1430ad33387d36367d33367d386a753b6875396875386875376875366875356875326875336c71306c71386a71376a71336a713650713b4071394071384071364071353a712b3a71386a6d336a6d36506d353a6d35386d2b3261386a5d36505d353a5d35385d3b7001386a01384001353a01006ca0007680007280007080006c80006a74006874005674006a70006a6c005664006a5c3b3aa53b3aa1393aa1363aa13b3a81393a81383a81363a81363881363a7d36367d3b3a793b6c75396c75386c75376c75356c75346c754558752d58752b5875356c71346c71363a71356c6d346c6d363a6d2b5865356c5d346c5d363a5d252e55006cc0006c74005874005864004a5c004a54005450002c38163715143715326ee13b70d9376ad9326ad9386ed53b70d13760d13560d13666c94550c53868c13668c13766c13666c13566c11436b5193ab1326aad3b50a51136a50e36a5112ea53b70a13968a13868a13668a13268a13236a11436a10e36a11432a10e32a1366895152e95386a8136428136388136427d333a7d36367d33367d3b70793868793450793b70753766753666753566754550753450753150752d50752c50752950753942753842753642752c42752242751f40753236750e28753666714550713450713150712950713740713540712b4071203e71343a71333a71313a71303a71293a71283a7132367136666d45506d34506d31506d2d506d29506d2a3e6d343a6d333a6d313a6d303a6d293a6d283a6d2c4265283a65213a650e286536665d34505d29505d343a5d333a5d303a5d293a5d283a5d253a5d33365d30365d29365d28365d1d365d2a3e591f3059253055182e552a3e51223e511d36512230511f30511d30511c30511930510030511b2e4d1626451d28391c28391b28391928391628391726391626391526392844011d42011c4001183e01143001002838003058003054006450003050002c50002c4c00305b00386400386000366000385c00365c00365800385000365000364c00428000427c00407c004274004070003e70003e6c003e60003e5000428300427f005088004484004400004200004000003e00003c00003800003000002800008aa4005aa00052a0005088005078005074005208008a00007600007000006a00005a000056000052000050000050a6008ab4008ab0008aac008aa8008aa00076a00062a0004a74008a00008f17005e9700931c0068c40068c00068bc0068a000689400687800685c00a1240070d80070d40070d0006cd0006ccc006ec8006cc8006ac8002e44007408003c00003a0000a3430070db00367a00a5440076e40074e40076e00072e00074dc0072dc0070dc006ed4006ecc006acc0068c00066c0006874006674006274006074005274005074004a74004474004274003c74004070003c70003a70003e6c003a6c00386c004460003e60003a60003860003260003a5c00385c00365c00305c002e54002e4c002a4c003a4000283800263800a94b0014c2001442000c3a00ab5000a54400a12400931c008ae80076e80076e40074e40076e00072e00074dc0072dc0070dc0072d80070d8006ed80070d4006ed4006cd40076d00072d00070d0006ed0006cd0006ad0006ecc006ccc006acc0076c80072c80070c8006ec8006cc8006ac80068c80066c8008ac40068c4006ec0006ac00068c00066c00062c00068bc008ab4008ab0005ab0008aac006cac006aac0064ac005aac0058ac008aa8005aa80056a8008aa40076a40074a4008aa00072a00070a0006ca00068a00064a00062a0005aa00058a00052a0006c94006894005a88005688005088007284007084006c84005884004484006e80006c80006a80005680004280006c7c00667c00547c00447c00427c00407c007678007078006878005078006e74006a74006874006674006474006274006074005674005274005074004a74004474004274004074003e74003c74006870006670006470006270006070005470005270005070004070003e70003c70003a7000686c00666c00646c00626c00606c00526c00506c003e6c003a6c00386c005664003a64003864004a60004460003e60003a60003860003660003260004a5c003a5c00385c00365c00305c003658003058003054002e54002c54006450004450003e50003a50003850003650003250003050002c5000364c002e4c002c4c002a4c006844006244006044003644002e44002644003a40002e38002a3800283800263800223800140c008a0800760800740800aa04000c04008a00007600007000006a00005a00005600005200005000004400004200004000003e00003c00 49))) (.M 0 0 1 251 (.L 42 0x2b54712b3a710056740054702b58752c50752a36710058ac0056a800546c0058af0058ab005ab0005074005a000052000050a60062a00068c4007ad0007ef40044000080fc00448400428000407c005074003a70003e6c00386c003660003058002c50003a40002834001442000a360085000058a000140c008408000a04 28 43) (.M 0 0 1 254 (.M 0 0 0 251 (.L 534 0x361e31006c3c006c3036603d36283d366031302831301e31006c5000605000603c361c51301c5130283d361c3d301c3d00605000603c006c38006038301c51301c3d306239362c39312c39312a39006c58006258006254316859366059346059316059342a59312a59316855366039316039302c39006858006058006854362a59342a59302a59346c55306c55316055344a55343055303055342e5500689400686000606000685c006c58006c54342e95346461342e61302e61346c5d362a59362e55302e55006460006c5c00605c343661322e61367a5d327a5d307a5d36365d34365d30365d006c6c00686c00606c007a5c00605836706d34706d30706d386c6d306c6d363e6d36705d34705d30705d3d365d303059342655341c4d341839006c7c007a6c00706c00606000705c006c54006854006c38006c3000683036387d36367d3d7e6d346c6d38506d3d3e6d38386d36386d30386d3f2e6d382e6d3266613066613d7e5d387e5d346c5d38505d38385d36385d30385d36265534265536844d34844d361839341839368431348431005e970068bc0068300070d80070d0006cd00070c00070db0072e00084e40084d80084d00070a0007a7c007070006c70006070007e6c006660007e5c426ee54266d94266d1383aa13d387d3d367d36367d386c71306c71365071384071364071383a7136506d383a6d3f386d3d386d333e6136505d383a5d3f385d3d385d0084dc0072dc0084cc006ca0007080006c8000667c007074007e70007a70336b09427edd397edd427ed9427ed53f6ed5427ed13d6cc1383aa1363aa1383a81363a81383881363881363a7d33387d3d367d36367d33367d386c75386a753f7a71337a713f6a71386a71336a713d50713f40713d4071363a71353a71346c6d3f6a6d386a6d336a6d3d506d363a6d353a6d35386d346c5d3f6a5d386a5d3d505d363a5d353a5d35385d0084fc007edc007ed40070d4006cc0007aa0007e80007a80006c74006a74006a70006a6c006a5c002c38326af53f6add3f7ad5387ad53666c13d3aa13f3a813d3a813d38813638813d3a7d3d367d36367d3f7a75357a75366675357a713666713d3a71357a6d36666d36646d3d3a6d357a5d36665d36645d3d3a5d252e55162839348631007ad4006ccc006cc8007a74004a5c004a54002838008630001e303f80e53d7ee13f7ad94270d9326ad9386ed53d66d53f7ad14270d1367acd367ac93d66c93868c13d66c1383aa1152e953f6a813d42813642813d38813d427d36427d333a7d3d367d33367d3f7a75386c75356c753d66753566753f42753d42753842753642751f40753d6671354071203e71333a71303a71283a713d666d34506d343a6d333a6d303a6d283a6d3d665d34505d25505d343a5d333a5d303a5d283a5d253a5d34365d33365d32365d30365d28365d1d365d253055182e551418394328310f28310050740062a00068c4006cc00068c00068bc006ca0006894006c8400283c002830007ad8007ad0007acc007aa0007a84003054002c50002c3800305b007ef4007ed4006ac800646000366000385c00365c0080fc0084e40084e00072dc0070dc006ed4006acc0068c00066c000428000427c00407c006874006674006074005074004a74004274004070003e70003a70003e6c003a6c00386c003e60003a5c00385c00365c00305c002e54002a4c003a40002a38008630008430002630001c3000428300427f0014c20014420008320085000084fc0080fc007ef40080e4007ee4007ee0007ae00072e0007edc0072dc0070dc007ed8007ad80070d8007ad40070d4006ed4006cd40086d0007ed0007ad00070d0006cd0006ccc006acc0068cc006cc8006ac80068c80066c80068c40068c00066c00062c00068bc007aa00070a0006ca00068a00062a0006894005094007e84007a84007084006c84004484007a80006c80006a80004280007a7c006c7c00667c00427c00407c006a74006874006674006074005074004a74004274004074003e74006670006070005070004070003e70003a7000686c00666c00646c00606c00506c003e6c003a6c00386c006460004a60003e60003660007e5c007a5c004a5c003a5c00385c00365c00305c003058003054002e54002c54008650002c5000844c002a4c003a4000283c002a38002838002638001e38008630008430002630001e30001c3000140c008408000804004400 12 54) (.L 587 0x361e31006c3c006c3036603d36283d366031302831301e31006c5000605000603c361c51301c5130283d361c3d301c3d00605000603c006c38006038301c51301c3d306239362c39312c39312a39006c58006258006254316859366059346059316059342a59312a59316855366039316039302c39006858006058006854362a59342a59302a59346c55306c55316055304655343055303055342e5500608c00686000606000685c006c58006c54302e8d346461342e61302e61346c5d362a59366455346455324655323055362e55302e5500648c006460006c5c00605c322e8d343661322e61367a5d327a5d307a5d36365d34365d30365d006c6c00686c00606c007a5c00605836706d34706d30706d386c6d306c6d363e6d36705d34705d30705d3d365d303059232e55342655341c4d34183900608c006c7c007a6c00706c00606000705c00465c006c54006854004654006c38002c38006c3000683032668d30668d152e8d36387d36367d3d7e6d346c6d38506d3d3e6d38386d36386d30386d3f2e6d382e6d3266613066613d7e5d387e5d346c5d38505d304c5d234c5d38385d36385d30385d36265534265536844d34844d1628393618393418393486313684313484310070d80086d00070d0006cd00070c00070db0072e00084e40084d80084d00070a000668c007a7c007070006c70006070007e6c003e6c006660007e5c004c5c002838008630001e30426ee54266d94266d1383aa117549933548d3d387d36387d3d367d386c71306c71365071384071364071383a711f546d36506d383a6d3f386d3d386d33546136505d383a5d3f385d3d385d1418394328310f283100283c002830003054002c50002c3800305b00366000365c0084dc0072dc0084cc0066a8006ca000549800548c007080006c80007074007e70007a7000407000546c00546000545c336b09427edd397edd427ed9427ed53f6ed5427ed13d6cc13338a91836a9383aa1363aa12a36992a368d383a81363a81383881363881363a7d3d387d36387d386c75386a753f7a71337a713f6a71386a71336a713f56713d56712056712b54712054711f54713d5071363a71353a71346c6d3f6a6d386a6d1f546d3d506d363a6d353a6d35386d2a386d346c5d3f6a5d386a5d3d505d363a5d353a5d3d385d36385d35385d30385d2a385d1d385d00385c0084fc007edc007ed40070d4006cc0007eac007aac007aa0006c74006a74006a70005670005470006a6c326af53f6add3f7ad5387ad53666c13f3aad3d3aad3d3aa1363a813d3a7d3d387d36387d3f7a75357a753666751f5675357a713666712a56713d3a712b3a71357a6d36666d36646d3d3a6d36645d34505d007ad4006ccc006cc8007a7400567400505c3f80e53d7ee13f7ad94270d9326ad9386ed53d66d53f7ad14270d1367acd367ac93d66c93868c13d66c13f6aad3d58ad3356a9383aa11732a13658813d587d36587d3d387d3f7a75386c75356c753d66753566753f58753d58753858753658752b58752c50753d6671355671333a71303a71283a713d666d34506d234c6d343a6d333a6d303a6d283a6d283a65324661344c5d324c5d304c5d284c5d182e5500465400648c004c8c004c5c0058ac0056a800549800548c00588000587c00567c00587400567000546c0054600058af0058ab005ab0005074005a000052000050a60062a00068c4006cc00068c0006cb0006ca0007ad8007ad0007acc007ab0007aa0007ef4007ed4006ac80080fc0084e40084e00072dc0070dc006ed4006acc0068c00066c0006874006674006074005074004070003a70003e6c003a6c00386c003a5c00385c00365c00325c00305c002e54002a4c003a40002a38008630008430002630001c300014c20014420008320085000084fc0080fc007ef40080e4007ee4007ee0007ae00072e0007edc0072dc0070dc007ed8007ad80070d8007ad40070d4006ed4006cd40086d0007ed0007ad00070d0006cd0006ccc006acc0068cc006cc8006ac80068c80066c80068c40068c00066c00062c0007eb0007ab00070b0006cb0005ab0007aac006aac0066ac0058ac0066a80056a8007aa00070a0006ca00068a00062a00058a000689800649800609800549800509800648c00548c004c8c006c80005880005680005480007a7c006c7c00587c00567c00547c006a74006874006674006074005674005074004074003e74006670006070005470005070004070003e70003a7000686c00666c00646c00606c00506c004c6c00466c003e6c003a6c00386c003a64006460004660003660007e5c007a5c00465c003a5c00385c00365c00325c00305c003058003054002e54002c54008650002c5000844c002a4c003a4000283c002a38002838002638001e38008630008430002630001e30001c3000140c008408000804005a00005200 12 54)) (.L 1071 0x456239455e394500390e2401008ac4008abc008a38002400001c004528c5451cc54528bd451cbd452c51451c51455239455039453a394538394536392924391252010e52010e5001124a01123a010e3a011238010e38011236010e360100243800224a008a58006250005e50005248004a48003a48003848003648006044005e38005238005038003a38003838003638450459311c512f1c51296c49256c491d6a491c6a491b6a49306c45302645296c392f62392862391d62391c62391b62392f2a39167609007658005e5400625000604c006c48006a48006c44006c38006238002c083b6c592f62552f2655311c5130624d2f624d312c4d312a4d356c49362c49362c453026452f6239362c39312c39312a39162a09006c5800625800625400604c002a08316859366059346059316059342a59312a5931685531604d2f5c4d302c4d2e2c4d301c4d2e1c4d302c453660393160392f5c39302c392e2c39153009006858006058005c5800685400300835507535507135506d3b2a59362a59342a59302a592e2a593b72553b70553b6c55346c55306c552e6c55316055344a553430553030552e3055342e552e2e55188409182e09006aa0006c94006894008460006860006060005c6000685c005c5c007658006c58007654007254007054006c54008a08002e080253153684a53584a1362e95342e95427a61346461342e61302e612e2e61346c5d2e605d02505d023a5d3b2a59362a593b6c55396c55386c55362e55302e552984092884094574092974091d7409008ae80084a40074a40084a0007474007a60006460006c5c00605c453ae9423aa53a3aa5423aa13a76753a72753950753436613d2e61322e61367a5d327a5d307a5d36365d34365d30365d2e365d1d76090072a0008474007674006c6c00686c00606c005c6c007a5c0060583b84e9423aa5423aa1393aa13938a14272753b72753b38753b36753b2e753b72713b70713b36713b2e713b726d3b706d36706d34706d30706d2e706d3b6c6d396c6d386c6d306c6d2e6c6d45546d363e6d3b2e6d3b725d3b705d36705d34705d30705d2e705d3d365d4554593030594574092974090084e80076e40076e00076d8006c7c007674007274007670007270007a6c00766c00726c00706c00546c00846000606000765c00725c00705c005458007254007054006c54006854006c380074084272e90272e93b84e53b84e13b84d91636a94238a5422ea54238a1422ea136387d36367d3a6e75396e754238753b3875422e753b2e753b8471398471397071396e71426c71396c71373a71422e713b2e7139846d3d7e6d39706d396e6d346c6d38506d3d3e6d373a6d38386d36386d30386d2e386d2a386d422e6d3f2e6d3b2e6d392e6d382e6d326661306661422e6139845d3d7e5d3b7e5d397e5d387e5d39705d396e5d346c5d38505d38385d36385d30385d2e385d39265d39265538265536265534265539844d38844d36844d34844d368449368445368439361839368431398409005e970068bc0070d80070d0006cd00070c00070b80070db0072e00084e40084e00084d80084d00070a0007a7c006e74008470007070006e70006c70006070005c7000547000846c007e6c006e6c00666000845c007e5c006e5c007208426ee5426ae14266d94266d14238a5393aa1383aa14238a13d387d3d367d36367d397075377075423875373875427e71377e71427a71377071396c71386c71376c71306c712e6c714556712a5671365071394071384071364071383a71427e6d377e6d37706d36506d373e6d383a6d3f386d3d386d333e61427e5d377e5d37705d36505d383a5d3f385d3d385d396e090084dc0074dc0072dc0084d40084cc006ca0007280007080006c80006e7c00667c007074007e70007a70005670006e08336b09427ef53f84ed427edd3a7edd397edd427ed9427ed53f6ed5427ed13d6cc13660b9423aa5423aa1393aa1383aa1363aa1353aa14238a1393a81383a81363a81383881363881377e7d3f407d363a7d37387d33387d3d367d36367d33367d426c75396c75386c75386a75423875427e713f7a71337a713f6a71386a71376a71336a713d50713f40713d4071363a71353a712b3a71346c6d3f6a6d386a6d336a6d3d506d363a6d353a6d35386d346c5d386a5d3d505d363a5d353a5d35385d377e09007e080084fc007edc007ed40070d4006cc0007aa0007e80007a80006c74006a74005674006a70006a6c006a5c326af53f6add1d6add3f7ad5387ad53666c13d3aa1353aa1122e951226953f3a813d3a813d38813638813d3a7d3d367d36367d3f7a75377a75357a753666754558752b5875357a713666713d3a71357a6d36666d36646d3d3a6d357a5d36665d36645d3d3a5d2f4a55252e55252e4d252a4d007adc007ad4006ccc006cc8007a74005874004a5c004a54004a4c002c381637153f72e93f70e94204e93f80e53d7ee12e60e13d66dd3f7ad94270d93b70d9376ad9326ad9386ed53d66d53f7ad14270d1367acd367ac93d66c94550c53868c13d66c1454abd3660b91236a50e36a5122ea54204a5393aa1383aa1353aa10e36a10e32a1455095152e95132e95122e953f6a813d42813642813d38813f6a7d3d427d36427d35407d333a7d3d367d33367d3f7a75427075396c75386c75376c75356c753d66753766753566754550753150752c50752950753f42753d42753942753842753642752c42751f40750e28753d66714550713150712950713740713540712b4071203e71333a71313a71303a712e3a71293a71283a713d666d45506d34506d31506d29506d2a3e6d343a6d333a6d313a6d303a6d2e3a6d293a6d283a6d283a650e286534505d29505d25505d343a5d333a5d303a5d2e3a5d293a5d283a5d253a5d34365d33365d32365d30365d29365d28365d1d365d42265d3f265d3d265d2a3e591f30592f30552e3055253055182e551d36511d30511930514226491626494226451626451d28391c28391b28391928391628391626391526391726091526092550012844011d42011c40011b3e01002838003058003054003050002c50002c4c00305b00646000366000385c00365c00365800385000365000428000427c00407c004274004070003e70003e6c003e6000428300427f005088004484004400004200004000003e00003800003600002400008aa40052a0005088005074005208008a000052000050000050a6008aa00084a00062a00068c4006cc00068c00068bc008ab0008aac008aa8006ca0006c94006894006c84008a00008f1700931c007ad8007ad0007acc007aa0007a8400a124007ef4007ed4006ac8002e48007408002608003a0000a34300a5440080fc0084e40076e40074e40084e00076e00074e00074dc0072dc0070dc006ed4006ecc006acc0068c00066c0006874006674006274006074005c74005274005074004a74004274004070003a70003e6c003a6c00386c003e60003a60003260003a5c00385c00365c00305c002e5400844c007e4c007a4c002e4c002a4c003a4000843800283800263800a94b0014c2001442000c3a00ab5000a54400a12400931c0085000084fc0080fc007ef40084ec008ae80084e8007ee80076e80080e4007ee40076e40074e4007ee0007ae00076e00074e00072e0007edc007adc0074dc0072dc0070dc007ed8007ad80076d80072d80070d8006ed8007ad40070d4006ed4006cd4007ed0007ad00070d0006cd0006ecc006ccc006acc0068cc006cc8006ac80068c80066c8008ac40068c40068c00066c00062c0008abc0068bc0062bc0060b8005eb8008ab0008aac0058ac008aa80056a8008aa40084a40074a4008aa0007aa00072a00070a0006ca0006aa00068a00062a00058a00052a0008a94006c94006894005e94005094005088007e84007a84007284007084006c84005884004484007a80006e80006c80006a80005680004280007a7c006c7c006a7c00667c00547c00427c00407c006e74006a74006874006674006274006074005c74005674005274005074004a74004274004074003e74006670006270006070005c70005470005270005070004070003e70003a7000686c00666c00646c00626c00606c005c6c00526c00506c003e6c003a6c00386c003a64006460005e60005c60004a60003e60003a6000366000326000845c007e5c007a5c005c5c004a5c003a5c00385c00365c00305c003658003058003054002e54002c54003a50003850003650003250003050002c5000844c007e4c007a4c002e4c002c4c002a4c008448006c48006a48003a48003848003648002e48002648008444006c44006044002644003a40008438002a38002838002638002438008430001c3000140c008a08008408007e08007608007408002e08002a0800260800aa04000c04008a00005200005000004a00004400004200004000003e00 14 69))))) (.M 0 0 0 247 (.M 0 0 1 254 (.M 0 0 2 253 (.L 116 0x406e5d374c5d0080dc006e98267cdd4040dd3e80990080f8006e804040f9378081008098008080402e99402e8100805c40705d00705c407099384c5d007098387e99007e983f58993f2e99387e5d005898007e5c2c7a993f6c5d007a98006c5c00405c3d2e99367a5d207a5d007a5c3d685d00685c345e5d005e5c2f625d007c8000625c407e813e7e81314a5d007e80007a80004a5c3f3a813d3a813f7a7525505d007a7400505c4070dd3f6cb13d62993f6c813d62753d5875344c5d314c5d284c5d28345d0050680062a00062940068c40068bc007ad8007ad0007ac4007ef4007ed8004c5c0080fc0080e00070d8006cd00068bc0062bc005498005874003a7000386c00365c002e54002a4c0026300058ab0012be00129600126a000832008300007ef8007ee0007cdc0070dc007ab0006cb0005ab0006898006298005098005094006c8000627400407400345c00120c008208000804005a00 23 64) (.L 119 0x406e5d374c5d0080dc006e98267cdd4040dd3e80990080f8006e804040f9378081008098008080402e99402e8100805c40705d00705c407099384c5d007098387e99007e983f58993f2e99387e5d005898007e5c2c7a993f6c5d007a98006c5c00405c3d2e99367a5d207a5d007a5c3d685d00685c345e5d005e5c2f625d007c8000625c407e813e7e81314a5d007e80007a80004a5c3f3a813d3a813f7a7525505d007a7400505c4070dd3f6cb13d62993f6c813d62753d5875344c5d314c5d284c5d28345d0050680062a00062940068c40068bc007ad8007ad0007ac4007ef4007ed80080fc0080e0008500004c5c0084080076080076e40072e00070d8006cd00068bc0062bc005498005874003a7000386c00365c002e54002a4c0026300058ab0012be00129600126a000832007ef8007ee0007cdc0070dc007ab0006cb0005ab0006898006298005098005094006c8000627400407400345c00120c000804005a00 23 64)) (.M 0 0 2 253 (.LM 125 0x7c4c3e564d3e384d007cac00384c3e36ad1c564d00566c00564c1328ad2b2c6d2b2c512b3a4d1d284d007c6c005658003a503e386d2b3a591d6251007c70003a580062503e58712c3a711d5059312c510062740058740050740062580050581630ad3156752c56752856752b3261314a5931465928465900628c00508c005674005664004a5816309531308d282c8d2b38752b54712b58653150612550612830590054700058640050603e6cb11934b13150ad2b58a13e56712a36712c50692c3a65284c612834610050680062a00062940068c4005874005670003a7000546c00386c004c60003660004658003058002c50002834000a36007ad0000a04007ef4007cd8004c8c00aa0400a55600a54400a34000a12400931c0080fc0080f8006cd00068bc0058ac0056a8005498008b1e0058af0058ab0012be00129600126a008300006cb0005ab0007cac0058a0005098005094003a6400346400466000346000326000365800284c00120c008208008a00005a00 19) (.LM 378 0x8070407e71407071384e7100709c007e7000707038309d382e9d4072713956713f2a71382a71387e61382e61387e5d387e550072ac00709c00569c007270007e60007e5c007e540038543930ad2b309d3930713f6c611c56613f2c611c2c613f6c5d36305d3f2c5d362c5d3f2a5d362a5d3f6c593f56591c56593f6c553f56551c56552b2c5500709c006c60005660006c58005658006c54385e9d365e613f2c61362c612b2c613f2a5d362a5d367a593f3a59363a592b3a59362a59367a553f3a55363a552b3a55005e9c005e60007a58003a58007a54003a542f309d2b50753f3a712f62612f2c613d62592f62593d50591d50593d62553d50551d5055007e74006c740050740072600062600062580050580062540050541630ad1536a13f5675365675285675397861314a612b326127305d314a592f4a593d4659314659284659283659314a55314655284655007a8c00628c00508c00567400567000506c005664007860004e60004a60004a58004a54163095152e953d308d31308d28308d282c8d3f7a752b38753f54712b547128306d2b58653d50613150612f50612550613c4e6127366125505d283059282e550078e4007a74005470004e6c00586400506000505c3c84e53868bd1934b13f6cad3658ad3f6ca93658a93d62a12b58a12f4aa11630a1152ea12b549d2f489d2f4a91284c8d314a8d3f7a753d62753f58753d58753658751536752a367115367128586d2c546d27546d2c50692c3a653d6261314c61284c611c36612f3461283461253461284c5d28345d25345d27305d26305d2f46592546591d36591c3659254655232c550050680062b00062a00062940068c4006cbc0068bc006cb0007ad8007ad0007ac4007ab0003654007ef4007ed8005874005670003a7000546c003a6c00386c004e60004c60003660004658003058002e58002c50002834000a360080fc0080e0000a040085000084e4004c8c00840800760800aa0400a55600a54400a34000a12400931c0078e40076e40080e00072e0007ed80070d8007ad00070d0006cd0007ac4006cbc0068bc0062bc0058ac0058a80056a800789c00549c005498005e94005e68004a68008b1e0058af0058ab0012be00129600126a00a54400a34000a12400931c0085000080fc007ef40084f00080e40078e40076e40080e0007ee00072e0007ed8007ad80070d8007ad00070d0006cd0007ac40068c4006cbc0068bc0062bc007eb0007ab0006cb00062b0005ab0006cac0058ac006ca80058a80056a80062a0005ea00058a00056a000789c005e9c00569c00549c006298005498005098006294005e94005094005e90004e90004a90005e8c00508c004c8c004a8c006274005674005074005470004e70003a7000506c004e6c003a6c00386c005e68005068004a68005664003a64003464005e60004c60004a60004660003860003660003460003260007e5c004a5c00345c00305c004658003a58003858003658003058002e58007e54007a54003a54003854003654002e54002c54002c5000283400120c00840800760800aa04000a04008a00005a00 28))) (.M 0 0 1 251 (.M 0 0 2 253 (.L 505 0x407c713e6e71006e700080f80080dc4040f94022dd0080dc00870000890c00808000887000886c00866000804418370d1137014038814480714470713e407144806d43806d40386d44306d448061438061437061008070007070004070008060007060407e71387e71207e71407071384e7144706d43706d40706d40306d407061384c6140704500709c007098007e7000706c0070441136e138309d382e9d3830993f3671383671387e6d387e61387e5d007098007e6c00706c007e60007060007e5c3830993f58712c4e713f7a6d387a6d3f306d3f7a61387a613f6c613f58613f40613d36613f6c5d3f585d3f405d36305d2c305d20305d00589c007a6c006c60005860004060006c5c2c309d3d306d367a612c7a61207a61367a5d2c7a5d00709c007a60007a5c385e9d3d306d3d68613436613d685d005e9c00686c006c6000686000685c2f309d3d2c6d342c6d365e61345e613d2c61342c61345e5d3d2c5d342c5d005e60005e5c007a580068582f309d3d2c6d342c6d2f62613d2c61342c612f2c612f625d2f2c5d3d2a5d342a5d2f2a5d3d62593462592f62593d50593450593d62553462552f62553d505534505500626000625c0062580050580062540050541536a12c5061314a613d3a61343a61313a612f3a61283661314a5d3d3a5d343a5d313a5d2f3a5d3d5059345059315059314a592f4a593d4659344659314659284659283659315055314a552f4a55344655314655284655007a8c00688c00628c00508c007c8000506c004a60003a60004a5c003a5c004a58004a54163095152e953d308d34308d31308d28308d282c8d407e813e7e81407a813f7a813e7a813d306d34306d28306d3d50613450613150612f50612550611d50613d505d34505d31505d2f505d25505d1d505d27305d283059282e550080dc007e80007a80005060004e6000505c4480e14380e13d7ee14070dd3868bd3f7ab13f6cb13d62a12f4aa11630a1152ea12f489d2f349d2f4a91284c8d314a8d3f6c813f3a813d3a813f7a753f62753d62753d50753450753150751736753f34753d34752f34753d626d34506d31506d283a6d3d306d34306d31306d2750691d50693d62613450613150612f50612c5061255061344c61314c61284c61274c612736612036611d36612f346128346125346134505d31505d2f505d25505d344c5d314c5d284c5d274c5d2f345d28345d25345d26305d3f265d3d265d2f46592546592f4655254655232c553f804d3d804d0050740050680062b00062a00062940068c4006cbc0068bc006cb00068a0004658007ad8007ad0007ac4007ab0007aa000509c005098004e98004c8c005074007a6c00506c004e6c004c6000509f00509b007ef4007ed80052a000365c0036540036440052000044000080fc0080f80080f40080e0007ed80070d8007ad00070d0006cd0007ec4007ac4006cbc0068bc0062bc005e9400448400808000428000407c004070003a7000406c003e6c003a6c00386c005e68004a68004c60003660004658003658003058002e58002c5000804c0080440028340012be00129600126a000a3600890c0089000087000083000080fc0080f8007ef80080f4007ef4007cf40080e0007ee0007ae0007cdc0070dc007ed8007ad80070d8007ad00070d0006cd0007ec4007ac40068c4006cbc0068bc0062bc007eb0007ab0006cb00062b0007aa00068a00062a0005ea00058a00052a0005e9c00589c00509c006898006298005098004e98006294005e94005094005e90004e90004a90005e8c00508c004c8c004a8c004484007c80007a80006c8000428000407c006874006274005e74005074004074008870004e70004070003a7000886c00866c00686c00626c00506c004e6c00406c003e6c003a6c00386c007e68007a68005e68005068004a68003a68008860008660005e60004c60004a60004660004060003a60003660003460007e5c007a5c005e5c004a5c003a5c00365c00345c00305c004658003658003058002e58007a54003654002e54002c54002c5000804c007e4c007a4c002e4c008044007044006e4400364400283400120c008208000a04005200004400 28 64) (.L 452 0x394c610072980072601836e539369939806d40386d008070407e71407071384e7140706d40306d407061384c6100709c007098007e7000706c38309d382e9d3830993f3671383671387e6d387e61387e5d007098007e6c00706c007e60007060007e5c3830993f58712c4e713f7a6d387a6d3f306d3f7a61387a613f6c613f58613f40613d36613f6c5d3f585d3f405d36305d2c305d20305d00589c007a6c006c60005860004060006c5c2c309d3d306d367a612c7a61207a61367a5d2c7a5d00709c007a60007a5c385e9d3d306d3d68613436613d685d005e9c00686c006c6000686000685c2f309d3d2c6d342c6d365e61345e613d2c61342c61345e5d3d2c5d342c5d005e60005e5c007a580068582f309d3d2c6d342c6d2f62613d2c61342c612f2c612f625d2f2c5d3d2a5d342a5d2f2a5d3d62593462592f62593d50593450593d62553462552f62553d505534505500726000626000625c0062580050580062540050541536a13978612c5061314a613d3a61343a61313a612f3a61283661314a5d3d3a5d343a5d313a5d2f3a5d3d5059345059315059314a592f4a593d4659344659314659284659283659315055314a552f4a55344655314655284655007a8c00688c00628c00508c00506c007860004a60003a60004a5c003a5c004a58004a54163095152e953d308d34308d31308d28308d282c8d3f7a813d306d34306d28306d3d50613450613150612f50612550611d50613c4e613d505d34505d31505d2f505d25505d1d505d27305d283059282e550078e4007e80007a80005060004e6000505c3c84e53d7ee13868bd3f7ab13f6cb13d62a12f4aa11630a1152ea12f489d2f349d2f4a91284c8d314a8d3f6c813f3a813d3a813f7a753f62753d62753d50753450753150751736753f34753d34752f34753d626d34506d31506d283a6d3d306d34306d31306d2750691d50693d62613450613150612f50612c5061255061344c61314c61284c61274c612736612036611d36612f34612834612534613d625d34505d31505d2f505d25505d344c5d314c5d284c5d274c5d2f345d28345d25345d26305d2f46592546592f4655254655232c550050740050680062b00062a00062940068c4006cbc0068bc006cb00068a0007ad8007ad0007ac4007ab0007aa0007a6c007ef4007ed80046580080fc0080e000509c005098004e98004c8c00507400506c004e6c004c6000509f00509b0085000084e40052a000365c0036540084080076080052000044000078e40076e40080e00072e0007ed80070d8007ad00070d0006cd0007ec4007ac4006cbc0068bc0062bc005e9400448400428000407c003a7000406c003e6c003a6c00386c005e68004a68004c60003660004658003658003058002e58002c500028340012be00129600126a000a360085000080fc007ef40084f00080e40078e40076e40080e0007ee0007ae00072e0007ed8007ad80070d8007ad00070d0006cd0007ec4007ac40068c4006cbc0068bc0062bc007eb0007ab0006cb00062b0007aa00068a00062a0005ea00058a00052a000789c005e9c00589c00509c006898006298005098004e98006294005e94005094005e90004e90004a90005e8c00508c004c8c004a8c004484007a80006c8000428000407c006874006274005e74005074004074004e70003a7000686c00626c00506c004e6c004c6c00406c003e6c003a6c00386c007e68007a68005e68005068004a68003a68005e60004c60004a60004660004060003a60003660003460007e5c007a5c005e5c004a5c003a5c00365c00345c00305c004658003658003058002e58007a54003654002e54002c54002c5000283400120c008408007608000a04005200004400 24 57)) (.M 0 0 1 254 (.M 0 0 2 253 (.M 0 0 0 253 (.L 499 0x407c713e6e71006e700080f80080dc008070007c704040f91c40f94022dd208071407071403a710080dc00804400870000890c00889c008080008074007070112f0144309d402e8140267538367100706c00886000866000865c00805c00804c008044132f01112f0144809d38306d44806143806144706143706143705d40705d00809c00807000806000706000705c44709d40709d407071384e7138306d407061384c61384c5d00709c00709800705c38309d382e9d382e99387e61387e5d007098007e60007060007e5c3830993f7a61387a613f58612c4c613f6c5d3f585d3f405d005898007a60006c5c00585c00405c2c2e993d68613d2e61367a5d2c7a5d207a5d00709c006860007a5c276ce1345c613d685d0068b8006c9c005c6000685c003a4c3462b9364c9d2e62613d2c61342c612e2c61345e5d3d2a5d342a5d3d62593462592e62593d2a59342a59347a551d7a4d1d624d0062b8006c98006260005e5c006258007a54006854007a4c00624c132af53148b9365e99132a753148613d3a61343a61313a612f625d3d2a5d342a5d2f2a5d3d50593450593150593148592e48592430593d62553462552f62553d50553450551d5055312a4d005e98006290004860003a6000625c005058004858006254005054132ac52f46993150912f628d3d50613450613150612e50612450611d5061314a5d3d3a5d343a5d313a5d2f3a5d27305d3150592450593d46593446593146592e4659284659244659283059345055315055314a552f4a55344655314655284655252e55005ca0005090007a8c00688c00628c00508c007c80005060004e60004a5c003a5c004658004a540046542e32a12c3099152e952832913d2e8d342e8d312e8d282e8d407e813e7e81407a813f7a813e7a81152e75132e753d4c61344c61314c61284c61274c613d505d34505d31505d2f505d25505d1d505d232a59282e55232e550080dc008080007e80007a80005064004c6000505c00465c4480e14380e13d7ee14070dd345eb93f7ab13f6cb11832b13d62a12f4aa11630a1152ea13d62993450993150992f46992f3499314a91284c8d314a8d2f4a8d28308d3f6c81403a813f3a813d3a81407a753f7a754062753f62753d62753d50753450753150753f34753d34752f34752650691d50692c5065283a65283465283461262e6134505d31505d2f505d25505d344c5d314c5d284c5d274c5d234c5d2f345d28345d25345d43265d3f265d3d265d2f46552546551d2e553d265543804d3f804d3d804d1d2e4d0050740050680062b00062a00062940068c4006cbc0068bc006cb00068a0007ad8007ad0007ac4007ab0007aa0007ef4007ed8004654002e440080fc0080f80080f40080e0007ed80070d8007ad0006cd00080c4007ec4007ac4006cbc0068bc0062bc005898005098004e98005e94004c8c008074005074004070003a7000386c005e68004a68004e60003a6000346000326000805c004c5c003a5c00365c00345c00305c002e5400804c002a4c00804400263000509f00509b0012be00129600126a00083200890c0089000087000083000080fc0080f8007ef80080f4007ef4007cf40080e0007ee0007ae0007cdc0070dc007ed8007ad80070d8007ad0006cd00080c4007ec4007ac40068c4006cbc0068bc0062bc0062b8005eb8007eb0007ab0006cb00062b0007aa00068a00062a0005ea0005ca00058a00052a000889c006898006298005e98005898005098004e98006294005e94005094005c90005090004a90005e8c005c8c00508c004c8c004a8c00488c007c80007a80006c80006874006274005e74005074004074004e70004070003a7000386c007e68007a68005e68005068004a68003a68005c64004864003a64003464008860008660005c60004c60004860004660003a6000366000346000326000865c00805c007e5c007a5c005e5c004a5c00465c00405c003a5c00365c00345c00305c004658003058007a54003a54002e54002c5400864c00804c007e4c007a4c003a4c002e4c002a4c008044006e44002e4400263000120c008208000804005200 28 64) (.LM 69 0x7a5c3d685d3d365d007a6c00685c3d3e6d345e5d007a7c005e5c3d367d3d386d2f625d007a7000625c3d4071314a5d007a80004a5c3d38813d3a7125505d007a7400505c3d62753d427534365d31365d28365d28345d0050680062a00062940068c40068bc007ad0007ac4007ef400365c0080fc0068bc0062bc004274004070003a70003e6c00386c00365c002e54002a4c00263000428300427f0012be00129600126a000832008300005094007a8400448400627400686c00626c00506c00345c00120c008208000804004400 23)) (.M 0 0 0 253 (.L 388 0x394c61007298007260392e99398061392e6139805d00806000805c40706140705d00706000705c407061384c61384c5d00709800705c382e99387e61387e5d007098007e60007060007e5c3830993f7a61387a613f58612c4c613f6c5d3f585d3f405d005898007a60006c5c00585c00405c2c2e993d68613d2e61367a5d2c7a5d207a5d006860007a5c345c613d685d0068b8005c6000685c3462b92e62613d2c61342c612e2c61345e5d3d2a5d342a5d3d62593462592e62593d2a59342a59347a550062b8006260005e5c006258007a540068543148b93978613148613d3a61343a61313a612f625d3d2a5d342a5d2f2a5d3d50593450593150593148592e48592430593d62553462552f62553d5055345055006290007860004860003a6000625c0050580048580062540050543150913d50613450613150612e50612450611d50613c4e61314a5d3d3a5d343a5d313a5d2f3a5d3150592450593d46593446593146592e46592846592446592830593d5055345055315055314a552f4a55344655314655284655252e55005ca0005090007a8c00688c00628c00508c005060004e60004a5c003a5c004658004a540046542e32a12c3099152e952832913d2e8d342e8d312e8d282e8d3f7a813d4c61344c61314c61284c61274c613d505d34505d31505d2f505d25505d1d505d232a59282e55232e550078e4007e80007a80005064004c6000505c00465c3c84e53d7ee1345eb93f7ab13f6cb11832b13d62a12f4aa11630a1152ea13d6299345099315099314a91284c8d314a8d28308d3f6c813f3a813d3a813f7a753f62753d62753d50753450753150753f34753d34752f34751d50692c5065283a65283465283461262e613d625d34505d31505d2f505d25505d344c5d314c5d284c5d234c5d2f345d28345d25345d2f46552546550050740050680062b00062a00062940068c40068bc006cb00068a0007ad8007ad0007ac4007ab0007aa0007ef4007ed80080fc0080e00085000084e40046540084080076080078e40076e40080e00072e0007ed80070d8007ad0006cd0007ec4007ac40068bc0062bc005898005098004e98005e94004c8c005074003a7000386c005e68004a68004e60003a60003460003260004c5c003a5c00365c00345c00305c002e54002a4c00263000509f00509b0012be00129600126a0008320085000080fc007ef40084f00080e40078e40076e40080e0007ee0007ae00072e0007ed8007ad80070d8007ad0006cd0007ec4007ac40068c40068bc0062bc0062b8005eb8007eb0007ab0006cb00062b0007aa00068a00062a0005ea0005ca00058a00052a000789c006898006298005898005098004e98006294005e94005094005c90005090004a90005e8c005c8c00508c004c8c004a8c00488c007a80006c80006874006274005e74005074004074003a7000386c007e68007a68005e68005068004a68003a68005c64004864003a64003464005c60004c60004860004660003a6000346000326000805c007e5c007a5c005e5c004a5c00465c00405c003a5c00365c00345c00305c004658003058007a54002e54002c54002a4c00263000120c008408007608000804005200 24 57) (.LM 74 0x7a5c3d685d3d365d007a6c00685c3d3e6d345e5d007a7c005e5c3d367d3d386d2f625d007a7000625c3d4071314a5d007a80004a5c3d38813d3a7125505d007a7400505c3d62753d427534365d31365d28365d28345d0050680062a00062940068c40068bc007ad0007ac4007ef40080fc00850000365c0084080076080076e40072e00070d8006cd00068bc0062bc004274004070003a70003e6c00386c00365c002e54002a4c00263000428300427f0012be00129600126a000832005094007a8400448400627400686c00626c00506c00345c00120c000804004400 23))) (.M 0 0 2 253 (.M 0 0 0 253 (.L 506 0x407c713e6e71006e700080f80080dc008070007c704040f91c40f94022dd208071407071403a710080dc00804400870000890c00889c008080008074007070112f0144309d402e8140267538367100706c00886000866000865c00805c00804c008044132f01112f0144809d38306d44806143806144706143706143705d40705d00809c00807000806000706000705c44709d40709d407071384e7138306d407061384c61384c5d00709c00709800705c38309d382e9d382e99387e61387e5d007098007e60007060007e5c3830993f7a61387a613f58612c4c613f6c5d3f585d3f405d005898007a60006c5c00585c00405c2c2e993d68613d2e61367a5d2c7a5d207a5d00709c006860007a5c276ce1345c613d685d0068b8006c9c005c6000685c003a4c3462b9364c9d2e62613d2c61342c612e2c61345e5d3d2a5d342a5d3d62593462592e62593d2a59342a59347a551d7a4d1d624d0062b8006c98006260005e5c006258007a54006854007a4c00624c132af53148b9365e99132a753148613d3a61343a61313a612f625d3d2a5d342a5d2f2a5d3d50593450593150593148592e48592430593d62553462552f62553d50553450551d5055312a4d005e98006290004860003a6000625c005058004858006254005054132ac52f46993150912f628d3d50613450613150612e50612450611d5061314a5d3d3a5d343a5d313a5d2f3a5d27305d3150592450593d46593446593146592e4659284659244659283059345055315055314a552f4a55344655314655284655252e55005ca0005090007a8c00688c00628c00508c007c80005060004e60004a5c003a5c004658004a540046542e32a12c3099152e952832913d2e8d342e8d312e8d282e8d407e813e7e81407a813f7a813e7a81152e75132e753d4c61344c61314c61284c61274c613d505d34505d31505d2f505d25505d1d505d232a59282e55232e550080dc008080007e80007a80005064004c6000505c00465c4480e14380e13d7ee14070dd345eb93f7ab13f6cb11832b13d62a12f4aa11630a1152ea13d62993450993150992f46992f3499314a91284c8d314a8d2f4a8d28308d3f6c81403a813f3a813d3a81407a753f7a754062753f62753d62753d50753450753150753f34753d34752f34752650691d50692c5065283a65283465283461262e6134505d31505d2f505d25505d344c5d314c5d284c5d274c5d234c5d2f345d28345d25345d43265d40265d3f265d3d265d2f46552546551d2e553d265543804d3f804d3d804d1d2e4d4026450050740050680062b00062a00062940068c4006cbc0068bc006cb00068a0007ad8007ad0007ac4007ab0007aa0007ef4007ed8004654002e440080fc0080f80080f40080e0007ed80070d8007ad0006cd00080c4007ec4007ac4006cbc0068bc0062bc005898005098004e98005e94004c8c008074005074004070003a7000386c005e68004a68004e60003a6000346000326000805c004c5c003a5c00365c00345c00305c002e5400864c00804c007e4c007a4c002e4c002a4c00804400263800509f00509b0012be00129600126a000c3a00890c0089000087000083000080fc0080f8007ef80080f4007ef4007cf40080e0007ee0007ae0007cdc0070dc007ed8007ad80070d8007ad0006cd00080c4007ec4007ac40068c4006cbc0068bc0062bc0062b8005eb8007eb0007ab0006cb00062b0007aa00068a00062a0005ea0005ca00058a00052a000889c006898006298005e98005898005098004e98006294005e94005094005c90005090004a90005e8c005c8c00508c004c8c004a8c00488c007c80007a80006c80006874006274005e74005074004074004e70004070003a7000386c007e68007a68005e68005068004a68003a68005c64004864003a64003464008860008660005c60004c60004860004660003a6000366000346000326000865c00805c007e5c007a5c005e5c004a5c00465c00405c003a5c00365c00345c00305c004658003058007a54003a54002e54002c5400864c00804c007e4c007a4c003a4c002e4c002a4c008044006e44002e4400264400263800120c008208000c04005200 28 64) (.LM 69 0x7a5c3d685d3d365d007a6c00685c3d3e6d345e5d007a7c005e5c3d367d3d386d2f625d007a7000625c3d4071314a5d007a80004a5c3d38813d3a7125505d007a7400505c3d62753d427534365d31365d28365d28345d0050680062a00062940068c40068bc007ad0007ac4007ef400365c0080fc0068bc0062bc004274004070003a70003e6c00386c00365c002e54002a4c00263800428300427f0012be00129600126a000c3a008300005094007a8400448400627400686c00626c00506c00345c00120c008208000c04004400 23)) (.M 0 0 0 253 (.L 400 0x394c61007298007260392e99398061392e6139805d00806000805c40706140705d00706000705c407061384c61384c5d00709800705c382e99387e61387e5d007098007e60007060007e5c3830993f7a61387a613f58612c4c613f6c5d3f585d3f405d005898007a60006c5c00585c00405c2c2e993d68613d2e61367a5d2c7a5d207a5d006860007a5c345c613d685d0068b8005c6000685c3462b92e62613d2c61342c612e2c61345e5d3d2a5d342a5d3d62593462592e62593d2a59342a59347a550062b8006260005e5c006258007a540068543148b93978613148613d3a61343a61313a612f625d3d2a5d342a5d2f2a5d3d50593450593150593148592e48592430593d62553462552f62553d5055345055006290007860004860003a6000625c0050580048580062540050543150913d50613450613150612e50612450611d50613c4e61314a5d3d3a5d343a5d313a5d2f3a5d3150592450593d46593446593146592e46592846592446592830593d5055345055315055314a552f4a55344655314655284655252e55005ca0005090007a8c00688c00628c00508c005060004e60004a5c003a5c004658004a540046542e32a12c3099152e952832913d2e8d342e8d312e8d282e8d3f7a813d4c61344c61314c61284c61274c613d505d34505d31505d2f505d25505d1d505d232a59282e55232e550078e4007e80007a80005064004c6000505c00465c3c84e53d7ee1345eb93f7ab13f6cb11832b13d62a12f4aa11630a1152ea13d6299345099315099314a91284c8d314a8d28308d3f6c813f3a813d3a813f7a753f62753d62753d50753450753150753f34753d34752f34751d50692c5065283a65283465283461262e613d625d34505d31505d2f505d25505d344c5d314c5d284c5d234c5d2f345d28345d25345d40265d3f265d3d265d2f46552546553d26550050740050680062b00062a00062940068c40068bc006cb00068a0007ad8007ad0007ac4007ab0007aa0007ef4007ed80080fc0080e00085000084e40046540084080076080078e40076e40080e00072e0007ed80070d8007ad0006cd0007ec4007ac40068bc0062bc005898005098004e98005e94004c8c005074003a7000386c005e68004a68004e60003a60003460003260004c5c003a5c00365c00345c00305c002e5400804c007e4c007a4c002e4c002a4c00263800509f00509b0012be00129600126a000c3a0085000080fc007ef40084f00080e40078e40076e40080e0007ee0007ae00072e0007ed8007ad80070d8007ad0006cd0007ec4007ac40068c40068bc0062bc0062b8005eb8007eb0007ab0006cb00062b0007aa00068a00062a0005ea0005ca00058a00052a000789c006898006298005898005098004e98006294005e94005094005c90005090004a90005e8c005c8c00508c004c8c004a8c00488c007a80006c80006874006274005e74005074004074003a7000386c007e68007a68005e68005068004a68003a68005c64004864003a64003464005c60004c60004860004660003a6000346000326000805c007e5c007a5c005e5c004a5c00465c00405c003a5c00365c00345c00305c004658003058007a54002e54002c5400804c007e4c007a4c002e4c002a4c00263800120c008408007608000c04005200 24 57) (.LM 74 0x7a5c3d685d3d365d007a6c00685c3d3e6d345e5d007a7c005e5c3d367d3d386d2f625d007a7000625c3d4071314a5d007a80004a5c3d38813d3a7125505d007a7400505c3d62753d427534365d31365d28365d28345d0050680062a00062940068c40068bc007ad0007ac4007ef40080fc00850000365c0084080076080076e40072e00070d8006cd00068bc0062bc004274004070003a70003e6c00386c00365c002e54002a4c00263800428300427f0012be00129600126a000c3a005094007a8400448400627400686c00626c00506c00345c00120c000c04004400 23))))))))))))
private lemma ok_G22_L2_R1 : ckA 12 1 2 6 10 98 Q_G22_L2_R1 T_G22_L2_R1 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e ha hq hc he4 hen hem full x y x' y' hxy hxy'
  subst hc; subst he4
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 4, a + 4 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 4 - 1, a + 4 - 1 + 1, a + 4 + 4 - 1, a + 4 + 4 - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 4, a + 4 + 4}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  have hr : a + 4 + 4 = n - 3 := by omega
  · have Y := lay_of (n := n) (Z := 12) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, a + 8, n - 2])
      rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
    exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 6) (E := 10) (by omega) (by omega)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G22_L2_R1
