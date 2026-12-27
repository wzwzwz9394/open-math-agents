import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
Layout L2_R2 late-early branch (2 <= a, c = a + 2, c + 4 < e, e + 1 < n - 2; surviving pair-modes 2032, 2130, 2132).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2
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



def FT : ℕ := 8796093022207

lemma FT_tb (t : ℕ) : FT.testBit t = decide (t < 43) := by
  have : FT = 2 ^ 43 - 1 := by norm_num [FT]
  rw [this, Nat.testBit_two_pow_sub_one]

lemma lor_tb (a b t : ℕ) : (Nat.lor a b).testBit t = (a.testBit t || b.testBit t) := Nat.testBit_or ..
lemma land_tb (a b t : ℕ) : (Nat.land a b).testBit t = (a.testBit t && b.testBit t) := Nat.testBit_and ..
lemma xor_tb (a b t : ℕ) : (Nat.xor a b).testBit t = (a.testBit t ^^ b.testBit t) := Nat.testBit_xor ..
lemma shr_tb (a k t : ℕ) : (Nat.shiftRight a k).testBit t = a.testBit (k + t) := Nat.testBit_shiftRight ..
lemma shl_tb (a k t : ℕ) : (Nat.shiftLeft a k).testBit t = (decide (t ≥ k) && a.testBit (t - k)) :=
  Nat.testBit_shiftLeft ..

def cm (x : ℕ) : ℕ := Nat.xor FT (Nat.land x FT)

lemma cm_tb (x t : ℕ) : (cm x).testBit t = true ↔ t < 43 ∧ x.testBit t = false := by
  rw [cm, xor_tb, land_tb, FT_tb]
  by_cases h : t < 43 <;> simp [h]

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
  rv : ∀ p q, R p q → ∀ t, t < 43 → Z q p t = !(Z p q t)
  tr : ∀ p q r, R p q → R q r → R p r → ∀ t, t < 43 → Z p q t = true → Z q r t = true → Z p r t = true
  fl : ∀ p q, p < P → q < P → R p q → ∃ e < 42,
    ((∀ t, t < 43 → Z p q t = decide (e < t)) ∧ U.testBit (44 * (8 * p + m p) + e) = true ∧
      D.testBit (44 * (8 * q + m q) + e) = true) ∨
    ((∀ t, t < 43 → Z p q t = decide (t ≤ e)) ∧ D.testBit (44 * (8 * p + m p) + e) = true ∧
      U.testBit (44 * (8 * q + m q) + e) = true)
  ip : ∀ p q, p < P → q < P → im p q = true → 4 ≤ m p → 4 ≤ m q
  rl : ∀ a b t p q s, a < P → b < P → p < P → q < P → t < 43 → s < 43 →
    R a b → R p q → ex a b t p q s = true → Z a b t = true → Z p q s = true
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (5632 * i + 44 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (5632 * i + 44 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 43 ∧ st.testBit (5632 * i + 44 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 128) (hq : q < 128) (hx : ∀ s, x.testBit s = true → s < 43)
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
def en (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (44 * k)) FT

lemma en_tb {T k t : ℕ} (ht : t < 43) (h : T.testBit (44 * k + t) = true) : (en T k).testBit t = true := by
  rw [en, land_tb, shr_tb, FT_tb, h, decide_eq_true ht]; rfl

def b1 (x k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1

lemma b1_tb (x k : ℕ) : b1 x k = x.testBit k := by
  have h : (Nat.land (Nat.shiftRight x k) 1) = (x.testBit k).toNat := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [land_tb, shr_tb]
    rcases t with _ | t
    · cases h : x.testBit k <;> simp [h]
    · have a : (1 : ℕ).testBit (t + 1) = false := by
        rw [Nat.testBit_succ]; simp
      rw [a]
      cases x.testBit k <;> simp [Nat.testBit_succ]
  rw [b1, h]
  cases x.testBit k <;> rfl

/-- Union of the entries of point `p` that are not removed. -/
def un (T r p n : ℕ) : ℕ :=
  Nat.rec 0 (fun c y => Nat.lor y (bif b1 r c then 0 else en T (8 * p + c))) n

lemma un_tb {T r p c t : ℕ} (ht : t < 43) (hr : r.testBit c = false)
    (h : T.testBit (44 * (8 * p + c) + t) = true) : ∀ n, c < n → (un T r p n).testBit t = true := by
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

lemma ru_tb {A B e : ℕ} (he : e < 42) (h1 : ∀ t, A.testBit t = true → e < t) (h2 : ∀ t, B.testBit t = true → t ≤ e) :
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

lemma nw_lt {X Y t : ℕ} (h : (nw X Y).testBit t = true) : t < 43 := ((cm_tb _ _).mp h).1

lemma nw_up {X Y e t : ℕ} (he : e < 42) (hX : X.testBit e = true) (h : (nw X Y).testBit t = true) : e < t := by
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
  have Bt : ∀ t, (rd st j i).testBit t = true → t < 43 ∧ Z i j t = false := by
    intro t ht
    have a := S1 j i hj hi (C.rs _ _ hr) t ht
    have b := ((rd_tb _ _ _ _).mp ht).1
    rw [rv t b] at a
    exact ⟨b, by simpa using a⟩
  have At' : ∀ t, (rd st i j).testBit t = true → t < 43 := fun t ht => ((rd_tb _ _ _ _).mp ht).1
  generalize hX : ru (rd st i j) (rd st j i) = X
  generalize hY : ru (rd st j i) (rd st i j) = Y
  generalize w8 rm i = ri at *
  generalize w8 rm j = rj at *
  -- the conclusion from the two words and the two pairs of slot sets
  have fin : ∀ ri' rj' Fu Fd : ℕ, (∀ s, ri'.testBit s = true → s < 8) → (∀ s, rj'.testBit s = true → s < 8) →
      ri'.testBit (m i) = false → rj'.testBit (m j) = false →
      (((∀ t, t < 43 → Z i j t = decide (e < t)) ∧ Fu.testBit e = true) ∨
        ((∀ t, t < 43 → Z i j t = decide (t ≤ e)) ∧ Fd.testBit e = true)) →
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
  have l40 : e < 43 := by omega
  rcases hf with ⟨z, u, d⟩ | ⟨z, d, u⟩
  · have x : X.testBit e = true := by
      rw [← hX]
      refine ru_tb he (fun t ht => ?_) (fun t ht => ?_)
      · have := At t ht; rw [z t (At' t ht)] at this; simpa using this
      · have := Bt t ht; rw [z t this.1] at this; simpa using this.2
    have dj := un_tb l40 hrj d 8 mj
    have e1 : (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8).testBit (m i) = false :=
      nr_tb (t := e) (Or.inl ⟨en_tb l40 u, landt dj x⟩) 8
    have ui := un_tb l40 (lorf hri e1) u 8 mi
    have e2 := nr_tb (U := U) (D := D) (p := j) (c := m j) (t := e)
      (X := Nat.land (un D (Nat.lor ri (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8)) i 8) Y)
      (Or.inr ⟨en_tb l40 d, landt ui x⟩) 8
    have dj' := un_tb l40 (lorf hrj e2) d 8 mj
    exact fin _ _ _ _ (fun s => nr_lt 8) (fun s => nr_lt 8) e1 e2 (Or.inl ⟨z, landt (landt ui dj') x⟩)
  · have y : Y.testBit e = true := by
      rw [← hY]
      refine ru_tb he (fun t ht => ?_) (fun t ht => ?_)
      · have := Bt t ht; rw [z t this.1] at this; simpa using this.2
      · have := At t ht; rw [z t (At' t ht)] at this; simpa using this
    have uj := un_tb l40 hrj u 8 mj
    have e1 : (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8).testBit (m i) = false :=
      nr_tb (t := e) (Or.inr ⟨en_tb l40 d, landt uj y⟩) 8
    have di := un_tb l40 (lorf hri e1) d 8 mi
    have e2 := nr_tb (U := U) (D := D) (p := j) (c := m j) (t := e)
      (Y := Nat.land (un U (Nat.lor ri (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8)) i 8) X)
      (Or.inl ⟨en_tb l40 u, landt di y⟩) 8
    have uj' := un_tb l40 (lorf hrj e2) u 8 mj
    exact fin _ _ _ _ (fun s => nr_lt 8) (fun s => nr_lt 8) e1 e2 (Or.inr ⟨z, landt (landt di uj') y⟩)

/-- Transitivity step. -/
def oT (i j l st : ℕ) : ℕ :=
  wr (wr st i l (Nat.land (rd st i j) (rd st j l))) l i (Nat.land (rd st l j) (rd st j i))

lemma oT_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
    (h1 : R i j) (h2 : R j l) (h3 : R i l) (S : Snd P R Z m st rm) : Snd P R Z m (oT i j l st) rm := by
  refine ⟨?_, S.2⟩
  have b : ∀ a c d f s, (Nat.land (rd st a c) (rd st d f)).testBit s = true → s < 43 := by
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
        (Nat.blt t 43 && (Nat.blt s 43 && (df a b && (df p q &&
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

lemma hs_tb {a t : ℕ} (ht : t < 43) : (hs a).testBit t = decide (a ≤ t) := by
  rw [hs, land_tb, shl_tb, FT_tb, FT_tb]
  by_cases h : a ≤ t
  · simp [h]; omega
  · simp [h]

def p1 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 4 + 3 + 2 * (c % 2) else 3 * ei q 4 + 2 + c % 2
def p2 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 8 + 3 + 2 * (c / 2 % 2) else 3 * ei q 8 + 2 + c / 2 % 2
def p3 (q c : ℕ) : ℕ := bif b1 q 1 then 1 else 3 * ei q 12 + 2 + c / 4 % 2

def wd (q c : ℕ) : ℕ :=
  Nat.xor (bif b1 q 0 then FT else 0) (Nat.xor (hs (p1 q c)) (Nat.xor (hs (p2 q c)) (hs (p3 q c))))

lemma wd_tb {q c t : ℕ} (ht : t < 43) : (wd q c).testBit t =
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

def tab (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k y => Nat.lor y (Nat.shiftLeft (f k) (44 * k))) n

lemma tab_tb {f : ℕ → ℕ} {k t : ℕ} (h : (f k).testBit t = true) : ∀ n, k < n → (tab f n).testBit (44 * k + t) = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    show (Nat.lor (tab f n) (Nat.shiftLeft (f n) (44 * n))).testBit (44 * k + t) = true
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
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 42

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)

def pmTarget (pmCode : ℕ) (isFirst s : Bool) : ℕ :=
  bif Nat.beq pmCode 4 then (bif isFirst then (bif s then 2 else 0) else (bif s then 1 else 2))
  else bif Nat.beq pmCode 5 then (bif isFirst then (bif s then 2 else 0) else (bif s then 3 else 2))
  else bif Nat.beq pmCode 6 then (bif isFirst then (bif s then 1 else 2) else (bif s then 3 else 0))
  else bif Nat.beq pmCode 7 then (bif isFirst then (bif s then 1 else 2) else (bif s then 3 else 2))
  else bif Nat.beq pmCode 8 then (bif isFirst then (bif s then 2 else 1) else (bif s then 3 else 0))
  else bif Nat.beq pmCode 9 then (bif isFirst then (bif s then 2 else 1) else (bif s then 3 else 2))
  else bif Nat.beq pmCode 10 then (bif isFirst then (bif s then 1 else 0) else (bif s then 1 else 2))
  else (bif isFirst then (bif s then 3 else 0) else (bif s then 1 else 2))

def bad (S A pmCode q c : ℕ) : Bool :=
  bif b1 q 1 then
    Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) ||
    (!Nat.beq pmCode 0 && !Nat.beq c (pmTarget pmCode (Nat.beq (ei q 4) A) (b1 q 0)))
  else
    ((aj S (p1 q c) (p2 q c) || aj S (p2 q c) (p1 q c)) || ((aj S (p1 q c) (p3 q c) || aj S (p3 q c) (p1 q c)) ||
      (aj S (p2 q c) (p3 q c) || aj S (p3 q c) (p2 q c))))

def M1 : ℕ := bits (fun t => !Nat.beq (t % 3) 2) 43
def M2 : ℕ := bits (fun t => Nat.beq (t % 3) 2 || Nat.blt t 2) 43
def mk (q : ℕ) : ℕ := bif b1 q 1 then M2 else M1

def df (Q p q : ℕ) : Bool :=
  !Nat.beq (Nat.land (Nat.land (Nat.xor (wd (cd Q p) 0) (wd (cd Q q) 0)) (mk (cd Q p))) (mk (cd Q q))) 0

lemma mk_tb {q c t : ℕ} (_hc : c < 8) (h : (mk q).testBit t = true) : t < 43 ∧ (wd q c).testBit t = (wd q 0).testBit t := by
  have ht : t < 43 := by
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

def im (Z A E Q p q : ℕ) : Bool := (fun a b =>
  !b1 a 1 && (!b1 b 1 && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Nat.blt (ei a 4) (ei a 8) && (Nat.blt (ei a 8) Z &&
      (Nat.ble (ei a 12) (ei b 12) && (Nat.blt (ei b 12) Z &&
        ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
          ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
            (!b1 a 0 ||
              ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) (A + 2)) || (Nat.blt (ei b 12) E || Nat.blt E (ei a 12))) &&
               ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) (A + 2) || Nat.blt (A + 2) (ei a 12))) &&
                (!(Nat.beq (ei a 4) (A + 2) && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) A || Nat.blt A (ei a 12)))))))))))))))))
  (cd Q p) (cd Q q)

def wn1 (A x : ℕ) : Bool := (Nat.beq x A || Nat.beq x (A + 1)) || (Nat.beq x (A + 2) || Nat.beq x (A + 3))
def wn2 (A E x : ℕ) : Bool := (Nat.beq x (A + 1) || Nat.beq x (A + 2)) || (Nat.beq x (E - 1) || Nat.beq x E)

def nx (A E q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) (A + 2) && Nat.beq (ei q 12) E)) ||
    ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) (A + 2))) ||
      (Nat.beq (ei q 4) (A + 2) && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) A)))))

def okc (Z A E q : ℕ) : Bool :=
  bif b1 q 1 then (Nat.beq (ei q 4) A && Nat.beq (ei q 8) (A + 2)) || (Nat.beq (ei q 4) (A + 1) && Nat.beq (ei q 8) (E - 1)) else
  Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) &&
      (((wn1 A (ei q 4) && wn1 A (ei q 8)) || (wn2 A E (ei q 4) && wn2 A E (ei q 8))) && nx A E q)))))

def addRm : List (ℕ × ℕ) → ℕ → ℕ
  | [], rm => rm
  | (p, mask) :: rest, rm => addRm rest (aw rm p mask)

def addSt : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], st => st
  | (a, b, t) :: rest, st => addSt rest (wr st a b (Nat.shiftLeft 1 t))

def exList (rl : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (a b t p q s : ℕ) : Bool :=
  rl.any fun r => Nat.beq r.1 a && (Nat.beq r.2.1 b && (Nat.beq r.2.2.1 t &&
    (Nat.beq r.2.2.2.1 p && (Nat.beq r.2.2.2.2.1 q && Nat.beq r.2.2.2.2.2 s))))

def ckA (Z f A E pmCode P Q : ℕ)
    (rmX : List (ℕ × ℕ)) (stX : List (ℕ × ℕ × ℕ)) (rlX : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (T : Tr) : Bool :=
  Nat.ble P 128 && (allb P (fun p => okc Z A E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S A pmCode (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A E Q) (exList rlX) T (addSt stX 0) (addRm rmX rm))

structure Lay (n Z f : ℕ) (κ : ℕ → ℕ) : Prop where
  z0 : 0 < Z
  z1 : Z ≤ 14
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

lemma SL_tb (t : ℕ) (ht : t < 42) : (SL Z f).testBit t = sf Z f t := by
  rw [SL, bits_tb, decide_eq_true ht]; rfl

lemma ps_zero (Y : Lay n Z f κ) {t : ℕ} (ht : t < 42) (h : (SL Z f).testBit t = false) : ps n Z κ (t + 1) = ps n Z κ t := by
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


def PmAt (c0 c1 c2 c3 a e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  lt fx (2 * a + 2) + 2 * lt fx (2 * (a + 2) + 2) = c0 ∧
  lt fy (2 * a + 2) + 2 * lt fy (2 * (a + 2) + 2) = c1 ∧
  lt fx' (2 * (a + 1) + 2) + 2 * lt fx' (2 * (e - 1) + 2) = c2 ∧
  lt fy' (2 * (a + 1) + 2) + 2 * lt fy' (2 * (e - 1) + 2) = c3

def PmFor (pmCode a e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  if pmCode = 0 then True
  else if pmCode = 4 then PmAt 2 0 1 2 a e fx fy fx' fy'
  else if pmCode = 5 then PmAt 2 0 3 2 a e fx fy fx' fy'
  else if pmCode = 6 then PmAt 1 2 3 0 a e fx fy fx' fy'
  else if pmCode = 7 then PmAt 1 2 3 2 a e fx fy fx' fy'
  else if pmCode = 8 then PmAt 2 1 3 0 a e fx fy fx' fy'
  else if pmCode = 9 then PmAt 2 1 3 2 a e fx fy fx' fy'
  else if pmCode = 10 then PmAt 1 0 1 2 a e fx fy fx' fy'
  else PmAt 3 0 1 2 a e fx fy fx' fy'

structure Mm (n Z S A pmCode : ℕ) (κ : ℕ → ℕ) (q : ℕ) (f : ℕ → Bool) (m : ℕ) : Prop where
  lt : m < 8
  ds : Ds (2 * n - 1) f (b1 q 0) (ps n Z κ (p1 q m)) (ps n Z κ (p2 q m)) (ps n Z κ (p3 q m))
  c1 : Ct Z (p1 q m)
  c2 : Ct Z (p2 q m)
  c3 : Ct Z (p3 q m)
  nb : bad S A pmCode q m = false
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

lemma mm_std (Y : Lay n Z f κ) {A pmCode q : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = false)
    (e1 : ei q 4 < Z) (e2 : ei q 8 < Z) (e3 : ei q 12 < Z) (n1 : ei q 4 ≠ ei q 8) (n2 : ei q 12 ≠ ei q 4) (n3 : ei q 12 ≠ ei q 8)
    (h : Wc n g (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) :
    Mm n Z (SL Z f) A pmCode κ q g
      (lt g (2 * κ (ei q 4) + 1) + 2 * lt g (2 * κ (ei q 8) + 1) + 4 * lt g (2 * κ (ei q 12) + 1)) := by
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
  refine ⟨by omega, by rw [P1, P2, P3]; exact D, by rw [P1]; exact C1, by rw [P2]; exact C2,
    by rw [P3]; exact C3, ?_, fun _ => ⟨h, by rw [← l3]; omega⟩⟩
  rw [bad, h0, cond_false, P1, P2, P3]
  rw [aj_no Y C1 C2 C3 D (by omega) (by omega) isl, aj_no Y C2 C1 C3 D.p1 (by omega) (by omega) isl,
    aj_no Y C1 C3 C2 D.p2 (by omega) (by omega) isl, aj_no Y C3 C1 C2 D.p2.p1 (by omega) (by omega) isl,
    aj_no Y C2 C3 C1 D.p1.p2 (by omega) (by omega) isl, aj_no Y C3 C2 C1 D.p2.p1.p2 (by omega) (by omega) isl]
  rfl

lemma mm_x (Y : Lay n Z f κ) {A pmCode q i j : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = true)
    (e1 : ei q 4 + 1 < Z) (e2 : ei q 8 + 1 < Z)
    (k1 : κ (ei q 4) = i) (k1' : κ (ei q 4 + 1) = i + 1) (k2 : κ (ei q 8) = j) (k2' : κ (ei q 8 + 1) = j + 1)
    (hj : j < n - 2) (hij : i < j) (x0 : g 0 = b1 q 0) (x1 : g 1 = !(b1 q 0))
    (hw : ∀ m ≤ n - 2, g (2 * m + 2) = (!(b1 q 0) ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) (anti : g (0 + (2 * n - 1)) = !(g 0))
    (hfix : pmCode ≠ 0 → lt g (2 * i + 2) + 2 * lt g (2 * j + 2) =
      pmTarget pmCode (Nat.beq (ei q 4) A) (b1 q 0)) :
    Mm n Z (SL Z f) A pmCode κ q g (lt g (2 * i + 2) + 2 * lt g (2 * j + 2)) := by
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
  refine ⟨by omega, by rw [P1, P2, P3, one, E1, E2]; exact D, by rw [P1]; exact ⟨by omega, by omega, by omega⟩,
    by rw [P2]; exact ⟨by omega, by omega, by omega⟩, by rw [P3]; exact ⟨by omega, by omega, by omega⟩, ?_, fun h => ?_⟩
  · rw [bad, h0, cond_true, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases r : Nat.ble 4 (g1 + 2 * g2) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true r; omega
    · by_contra hadj
      rw [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hadj
      have hj_eq : j = i + 1 := by rw [← k2, ← hadj.1, k1']
      have hg1 : g1 = 1 := by omega
      have hg2 : g2 = 0 := by omega
      exact Dorig.no isl (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hp0 : pmCode = 0
      · subst hp0; rfl
      · rw [beqf.mpr hp0, Bool.not_false, Bool.true_and, Bool.not_eq_false', Nat.beq_eq]
        exact hfix hp0
  · rw [h0] at h; cases h

lemma Mm.rd (Y : Lay n Z f κ) {S A pmCode q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S A pmCode κ q g m) {t : ℕ} (ht : t < 43) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 42 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 42 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S A pmCode q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S A pmCode κ q g m) {e d : ℕ} (he : e < 42)
    (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    g d = (wd q m).testBit e ∧ g (d + 1) = (wd q m).testBit (e + 1) := by
  have b : ps n Z κ (e + 1) ≤ 2 * n - 1 := by
    have := ps_mono Y (show e + 1 ≤ 42 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 42 by have := Y.z1; omega)] at this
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



lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {a e A E q : ℕ} (hAE : A + 4 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (A + 3) = a + 3)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e)
    (h : nx A E q = true) (h48 : ei q 4 < ei q 8) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z)
    (n1 : ei q 12 ≠ ei q 4) (n2 : ei q 12 ≠ ei q 8) :
    ¬ (b1 q 0 = true ∧ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ) = {a, a + 2, e}) := by
  have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
    intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
  rintro ⟨hs, heq⟩
  have mem : ∀ z ∈ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ), z = a ∨ z = a + 2 ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (κ (ei q 4)) (by simp)
  have m2 := mem (κ (ei q 8)) (by simp)
  have m3 := mem (κ (ei q 12)) (by simp)
  have e1 : ei q 4 = A ∨ ei q 4 = A + 2 ∨ ei q 4 = E := by
    rcases m1 with m1 | m1 | m1
    · exact Or.inl (iq (by omega) (by omega) (m1.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq (by omega) (by omega) (m1.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq (by omega) hE (m1.trans kE.2.symm)))
  have e2 : ei q 8 = A ∨ ei q 8 = A + 2 ∨ ei q 8 = E := by
    rcases m2 with m2 | m2 | m2
    · exact Or.inl (iq h8 (by omega) (m2.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h8 (by omega) (m2.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h8 hE (m2.trans kE.2.symm)))
  have e3 : ei q 12 = A ∨ ei q 12 = A + 2 ∨ ei q 12 = E := by
    rcases m3 with m3 | m3 | m3
    · exact Or.inl (iq h12 (by omega) (m3.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h12 (by omega) (m3.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h12 hE (m3.trans kE.2.symm)))
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;> omega

def HasCode {N : ℕ} (n : ℕ) (b : Fin N → ℕ → Bool) (κ : ℕ → ℕ) (A : ℕ) (x y x' y' : Fin N) (q : ℕ) (z : Fin N) (m : ℕ) : Prop :=
  if b1 q 1 then
    if ei q 4 = A then
      if b1 q 0 then z = x ∧ m = lt (b x) (2 * κ A + 2) + 2 * lt (b x) (2 * κ (A + 2) + 2)
      else z = y ∧ m = lt (b y) (2 * κ A + 2) + 2 * lt (b y) (2 * κ (A + 2) + 2)
    else
      if b1 q 0 then z = x' ∧ m = lt (b x') (2 * κ (A + 1) + 2) + 2 * lt (b x') (2 * κ (ei q 8) + 2)
      else z = y' ∧ m = lt (b y') (2 * κ (A + 1) + 2) + 2 * lt (b y') (2 * κ (ei q 8) + 2)
  else
    Wc n (b z) (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)) ∧
    m = lt (b z) (2 * κ (ei q 4) + 1) + 2 * lt (b z) (2 * κ (ei q 8) + 1) + 4 * lt (b z) (2 * κ (ei q 12) + 1)

lemma ps_val {n Z : ℕ} {κ : ℕ → ℕ} {t e r : ℕ} (ht : t = 3 * e + 1 + r) (hr : r < 3) (he : e < Z) :
    ps n Z κ t = 2 * κ e + 1 + r := by
  subst ht; exact ps_c e r hr he

lemma hc_std {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    {s : Bool} {u v k : ℕ}
    (h : b1 q 1 = false ∧ b1 q 0 = s ∧ ei q 4 = u ∧ ei q 8 = v ∧ ei q 12 = k)
    (hc : HasCode n b κ A x y x' y' q z m) : Wc n (b z) s (κ u) (κ v) (κ k) := by
  simp only [HasCode, h.1, Bool.false_eq_true, ↓reduceIte, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] at hc
  exact hc.1

lemma hc_x {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 4 = A ∧ b1 q 0 = true)
    (hc : HasCode n b κ A x y x' y' q z m) : z = x := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte] at hc; exact hc.1

lemma hc_y {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 4 = A ∧ b1 q 0 = false)
    (hc : HasCode n b κ A x y x' y' q z m) : z = y := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte, Bool.false_eq_true] at hc; exact hc.1

lemma hc_x' {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 4 ≠ A ∧ b1 q 0 = true)
    (hc : HasCode n b κ A x y x' y' q z m) : z = x' := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte] at hc; exact hc.1

lemma hc_y' {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 4 ≠ A ∧ b1 q 0 = false)
    (hc : HasCode n b κ A x y x' y' q z m) : z = y' := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte, Bool.false_eq_true] at hc; exact hc.1

lemma addRm_ok {P : ℕ} {m : ℕ → ℕ} (hm : ∀ p, m p < 8) : ∀ (L : List (ℕ × ℕ)) (rm : ℕ),
    (∀ p, p < P → rm.testBit (8 * p + m p) = false) →
    (∀ p mask, (p, mask) ∈ L → mask < 256 ∧ mask.testBit (m p) = false) →
    ∀ p, p < P → (addRm L rm).testBit (8 * p + m p) = false := by
  intro L
  induction L with
  | nil => intro rm h _; exact h
  | cons hd tl ih =>
    rcases hd with ⟨i, mask⟩
    intro rm h hL
    refine ih (aw rm i mask) (fun p hp => ?_) (fun p ms hmem => hL p ms (List.mem_cons_of_mem _ hmem))
    obtain ⟨hmask, hbit⟩ := hL i mask (List.mem_cons_self ..)
    refine aw_tb (hm p) (fun s => mask_lt mask 8 s hmask) (h p hp) ?_
    rintro rfl; exact hbit

lemma addSt_ok {P : ℕ} {R : ℕ → ℕ → Prop} {Z : ℕ → ℕ → ℕ → Bool} (hP : P ≤ 128) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (st : ℕ),
    (∀ p q, p < P → q < P → R p q → ∀ t, (rd st p q).testBit t = true → Z p q t = true) →
    (∀ a b t, (a, b, t) ∈ L → a < P ∧ b < P ∧ t < 43 ∧ (R a b → Z a b t = true)) →
    ∀ p q, p < P → q < P → R p q → ∀ t, (rd (addSt L st) p q).testBit t = true → Z p q t = true := by
  intro L
  induction L with
  | nil => intro st h _; exact h
  | cons hd tl ih =>
    rcases hd with ⟨a, b, t₀⟩
    intro st h hL
    refine ih (wr st a b (Nat.shiftLeft 1 t₀)) (fun p q hp hq hpq t ht => ?_)
      (fun u v w hmem => hL u v w (List.mem_cons_of_mem _ hmem))
    obtain ⟨ha, hb, ht₀, hz⟩ := hL a b t₀ (List.mem_cons_self ..)
    rcases wr_tb (by omega) (by omega) (fun s hs => by rw [bit_tb hs]; exact ht₀) ht with ht | ⟨rfl, rfl, hw⟩
    · exact h p q hp hq hpq t ht
    · rw [bit_tb hw]; exact hz hpq

lemma wc_uniq (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k : ℕ} {z₁ z₂ : Fin N}
    (h1 : Wc n (b z₁) s u v k) (h2 : Wc n (b z₂) s u v k) : z₁ = z₂ := by
  by_contra hne
  obtain ⟨t, ht, a1, a2⟩ := differ bd rev anti fit hne
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · exact a2 (by rw [h1.2 m (by omega), h2.2 m (by omega)])
  · exact a1 (by rw [h1.2 m (by omega), h2.2 m (by omega)])

lemma rule_bwd (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    {u₁ v₁ u₂ v₂ : Fin N} {t₁ t₂ : ℕ} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (h : Zo (2 * n - 1) (d u₁ v₁) t₁ = true → Zo (2 * n - 1) (d u₂ v₂) t₂ = true) :
    Zo (2 * n - 1) (d v₂ u₂) t₂ = true → Zo (2 * n - 1) (d v₁ u₁) t₁ = true := by
  intro hz
  rw [Zo_rev (rev u₂ v₂ h2) (bd u₂ v₂ h2) (bd v₂ u₂ h2.symm)] at hz
  rw [Zo_rev (rev u₁ v₁ h1) (bd u₁ v₁ h1) (bd v₁ u₁ h1.symm)]
  cases h1z : Zo (2 * n - 1) (d u₁ v₁) t₁ with
  | false => rfl
  | true =>
    have := h h1z
    rw [this] at hz; simp at hz

lemma pm_for_target {pmCode a e : ℕ} {fx fy fx' fy' : ℕ → Bool}
    (hpm : PmFor pmCode a e fx fy fx' fy') (hp : pmCode ≠ 0) :
    lt fx (2 * a + 2) + 2 * lt fx (2 * (a + 2) + 2) = pmTarget pmCode true true ∧
    lt fy (2 * a + 2) + 2 * lt fy (2 * (a + 2) + 2) = pmTarget pmCode true false ∧
    lt fx' (2 * (a + 1) + 2) + 2 * lt fx' (2 * (e - 1) + 2) = pmTarget pmCode false true ∧
    lt fy' (2 * (a + 1) + 2) + 2 * lt fy' (2 * (e - 1) + 2) = pmTarget pmCode false false := by
  unfold PmFor at hpm
  rw [if_neg hp] at hpm
  split_ifs at hpm with h4 h5 h6 h7 h8 h9 h10
  · subst h4; exact hpm
  · subst h5; exact hpm
  · subst h6; exact hpm
  · subst h7; exact hpm
  · subst h8; exact hpm
  · subst h9; exact hpm
  · subst h10; exact hpm
  · unfold pmTarget
    rw [beqf.mpr h4, cond_false, beqf.mpr h5, cond_false, beqf.mpr h6, cond_false,
        beqf.mpr h7, cond_false, beqf.mpr h8, cond_false, beqf.mpr h9, cond_false,
        beqf.mpr h10, cond_false]
    exact hpm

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
    {a e : ℕ} (hae : a + 4 < e) (hen : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)))
    {A E : ℕ} (hAE : A + 4 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (A + 3) = a + 3)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e)
    {pmCode : ℕ} (hpm : PmFor pmCode a e (b x) (b y) (b x') (b y'))
    {P Q : ℕ} {rmX : List (ℕ × ℕ)} {stX : List (ℕ × ℕ × ℕ)} {rlX : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {T : Tr}
    (hrmX : ∀ p mask, (p, mask) ∈ rmX → p < P ∧ mask < 256 ∧
      ∀ z m, HasCode n b κ A x y x' y' (cd Q p) z m → mask.testBit m = false)
    (hstX : ∀ u v t, (u, v, t) ∈ stX → u < P ∧ v < P ∧ t < 43 ∧
      ∀ z₁ m₁ z₂ m₂, z₁ ≠ z₂ → HasCode n b κ A x y x' y' (cd Q u) z₁ m₁ →
        HasCode n b κ A x y x' y' (cd Q v) z₂ m₂ → Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true)
    (hrlX : ∀ u v t p q s, (u, v, t, p, q, s) ∈ rlX →
      ∀ z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄, z₁ ≠ z₂ → z₃ ≠ z₄ →
        HasCode n b κ A x y x' y' (cd Q u) z₁ m₁ → HasCode n b κ A x y x' y' (cd Q v) z₂ m₂ →
        HasCode n b κ A x y x' y' (cd Q p) z₃ m₃ → HasCode n b κ A x y x' y' (cd Q q) z₄ m₄ →
        Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true → Zo (2 * n - 1) (d z₃ z₄) (ps n Z κ s) = true)
    (h : ckA Z f A E pmCode P Q rmX stX rlX T = true) : False := by
  have wnk : ∀ e1 e2, ((wn1 A e1 && wn1 A e2) || (wn2 A E e1 && wn2 A E e2)) = true →
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1} := by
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
      have q1 : a + 2 - 1 = a + 1 := by omega
      have q3 : e - 1 + 1 = e := by omega
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.2.1, kA.2.2.1, kE.1, kE.2, q1, q3]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.2.1, kA.2.2.1, kE.1, kE.2, q1, q3]
  have ex : ∀ r, okc Z A E r = true → ∃ z m, Mm n Z (SL Z f) A pmCode κ r (b z) m ∧ HasCode n b κ A x y x' y' r z m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x, _, mm_x Y (i := a) (j := a + 2) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)
            (fun hp => by rw [hr1, t0, Nat.beq_refl]; exact (pm_for_target hpm hp).1), ?_⟩
          simp [HasCode, t1, hr1, hr2, t0, kA.1, kA.2.2.1]
        | false =>
          refine ⟨y, _, mm_x Y (i := a) (j := a + 2) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)
            (fun hp => by rw [hr1, t0, Nat.beq_refl]; exact (pm_for_target hpm hp).2.1), ?_⟩
          simp [HasCode, t1, hr1, hr2, t0, kA.1, kA.2.2.1]
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        have hne : ei r 4 ≠ A := by omega
        have kE1 : κ (ei r 8 + 1) = e - 1 + 1 := by
          rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x', _, mm_x Y (i := a + 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kA.2.1)
            (by rw [hr1]; exact kA.2.2.1) (by rw [hr2]; exact kE.1) kE1
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).1
              simp only [show a + 2 - 1 = a + 1 by omega] at h'
              rw [t0, h']; simp) (isl x') (anti x' 0)
            (fun hp => by
              rw [show Nat.beq (ei r 4) A = false from beqf.mpr hne, t0]
              exact (pm_for_target hpm hp).2.2.1), ?_⟩
          simp [HasCode, t1, hr1, hr2, hne, t0, kA.2.1, kE.1]
        | false =>
          refine ⟨y', _, mm_x Y (i := a + 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kA.2.1)
            (by rw [hr1]; exact kA.2.2.1) (by rw [hr2]; exact kE.1) kE1
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).2
              simp only [show a + 2 - 1 = a + 1 by omega] at h'
              rw [t0, h']; simp) (isl y') (anti y' 0)
            (fun hp => by
              rw [show Nat.beq (ei r 4) A = false from beqf.mpr hne, t0]
              exact (pm_for_target hpm hp).2.2.2), ?_⟩
          simp [HasCode, t1, hr1, hr2, hne, t0, kA.2.1, kE.1]
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hAE hE kA kE h7 h1 h2 h3 h4 h5)
      exact ⟨z, _, mm_std Y (A := A) (pmCode := pmCode) t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z),
        by simp [HasCode, t1, hz]⟩
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) A pmCode κ (cd Q u) (b z) m ∧ HasCode n b κ A x y x' y' (cd Q u) z m) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M, hc⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => ⟨M, hc⟩⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 Mhc using pick
  have M : ∀ u, u < P → Mm n Z (SL Z f) A pmCode κ (cd Q u) (b (pt u)) (m u) := fun u hu => (Mhc u hu).1
  have HC : ∀ u, u < P → HasCode n b κ A x y x' y' (cd Q u) (pt u) (m u) := fun u hu => (Mhc u hu).2
  have Zmax : 3 * Z ≤ 42 := by have := Y.z1; omega
  have top : ps n Z κ 42 = 2 * n - 1 := ps_top Y Zmax
  have le : ∀ t, t < 43 → ps n Z κ t ≤ 2 * n - 1 := by
    intro t ht; rw [← top]; exact ps_mono Y (by omega)
  have slot : ∀ e₀ < 2 * n - 1, ∃ e < 42, ps n Z κ e ≤ e₀ ∧ e₀ < ps n Z κ (e + 1) := by
    intro e₀ he
    by_contra g
    have : ∀ e, e ≤ 42 → ps n Z κ e ≤ e₀ := by
      intro e
      induction e with
      | zero => intro _; rw [ps_0]; omega
      | succ e ih =>
        intro h
        have ih' := ih (by omega)
        by_contra hlt
        exact g ⟨e, by omega, ih', by omega⟩
    have := this 42 le_rfl
    omega
  have dm : ∀ u, (8 * u + m u) / 8 = u ∧ (8 * u + m u) % 8 = m u := by
    intro u; have := m8 u; constructor <;> omega
  have main_fl : ∀ u v, u < P → v < P → pt u ≠ pt v → d (pt u) (pt v) < 2 * n - 1 → ∃ e < 42,
      (∀ t, t < 43 → Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t) = decide (e < t)) ∧
      (tab (fun k => us (SL Z f) (wd (cd Q (k / 8)) (k % 8))) (8 * P)).testBit (44 * (8 * u + m u) + e) = true ∧
      (tab (fun k => us (SL Z f) (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)).testBit (44 * (8 * v + m v) + e) = true := by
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
  refine ck_ok (P := P) (rm₀ := bits (fun k => bad (SL Z f) A pmCode (cd Q (k / 8)) (k % 8)) (8 * P))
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
        · have u_mem : κ (ei (cd Q u) 4) ∈ ({a, a + 2, e} : Finset ℕ) := by rw [← hset]; simp
          have v_mem : κ (ei (cd Q u) 8) ∈ ({a, a + 2, e} : Finset ℕ) := by rw [← hset]; simp
          have k_mem : k ∈ ({a, a + 2, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at u_mem v_mem k_mem
          have eu : ei (cd Q u) 4 = A ∨ ei (cd Q u) 4 = A + 2 ∨ ei (cd Q u) 4 = E := by
            rcases u_mem with h' | h' | h'
            · exact Or.inl (iq (by omega) (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq (by omega) (by omega) (h'.trans kA.2.2.1.symm)))
            · exact Or.inr (Or.inr (iq (by omega) hE (h'.trans kE.2.symm)))
          have ev : ei (cd Q u) 8 = A ∨ ei (cd Q u) 8 = A + 2 ∨ ei (cd Q u) 8 = E := by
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
              have hkv : κ (ei (cd Q u) 8) = a + 2 := by rw [ev]; exact kA.2.2.1
              omega
            · have : e < κ (ei (cd Q u) 12) := by rw [← kE.2]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = a + 2 := by rw [ev]; exact kA.2.2.1
              omega
          · rcases c14 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < a + 2 := by rw [← kA.2.2.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : a + 2 < κ (ei (cd Q u) 12) := by rw [← kA.2.2.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
          · omega
          · omega
          · rcases c24 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < a := by rw [← kA.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = a + 2 := by rw [eu]; exact kA.2.2.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : a < κ (ei (cd Q u) 12) := by rw [← kA.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a + 2 := by rw [eu]; exact kA.2.2.1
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
    · intro u v t p q s hu hv hp hq _ _ huv hpq hex hz
      rw [exList, List.any_eq_true] at hex
      obtain ⟨r, hr, heq⟩ := hex
      simp only [Bool.and_eq_true, Nat.beq_eq] at heq
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := heq
      rcases r with ⟨ru, rv, rt, rp, rq, rs⟩
      dsimp only at r1 r2 r3 r4 r5 r6
      rw [r1, r2, r3, r4, r5, r6] at hr
      exact hrlX u v t p q s hr _ _ _ _ _ _ _ _ huv hpq (HC u hu) (HC v hv) (HC p hp) (HC q hq) hz
    · intro u hu
      rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
  · refine ⟨?_, ?_⟩
    · refine addSt_ok hP stX 0 (fun p q _ _ _ t ht => ?_) (fun u v t hmem => ?_)
      · have := ((rd_tb _ _ _ _).mp ht).2
        rw [Nat.zero_testBit] at this; cases this
      · obtain ⟨hu, hv, ht, hz⟩ := hstX u v t hmem
        exact ⟨hu, hv, ht, fun huv => hz _ _ _ _ huv (HC u hu) (HC v hv)⟩
    · refine addRm_ok m8 rmX _ (fun u hu => ?_) (fun p mask hmem => ?_)
      · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
      · obtain ⟨hp, hm, hb⟩ := hrmX p mask hmem
        exact ⟨hm, hb _ _ (HC p hp)⟩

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


lemma lay_of {n Z f : ℕ} {l : List ℕ} (hl : l.length = Z) (h : 0 < Z ∧ Z ≤ 14) (g : Gd l f) (h0 : l.getD 0 0 = 0)
    (h1 : l.getD (Z - 1) 0 + 2 = n) : Lay n Z f (fun e => l.getD e 0) :=
  ⟨h.1, h.2, h0, h1, fun e he => Gd_ok l f g e (hl.symm ▸ he)⟩

lemma mono_const {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v t₀ lo hi : ℕ} {q : Fin N}
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s u v k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s u v k → Wc n (b p₂) s u v (k + 1) →
      p₁ ≠ q → p₂ ≠ q → Zo (2 * n - 1) (d p₁ q) t₀ = true → Zo (2 * n - 1) (d p₂ q) t₀ = true)
    (neq : ∀ k p, lo ≤ k → k ≤ hi → Wc n (b p) s u v k → p ≠ q)
    {k₁ k₂ : ℕ} (hk1 : lo ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ hi)
    {p₁ p₂ : Fin N} (hp1 : Wc n (b p₁) s u v k₁) (hp2 : Wc n (b p₂) s u v k₂)
    (hz : Zo (2 * n - 1) (d p₁ q) t₀ = true) : Zo (2 * n - 1) (d p₂ q) t₀ = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  induction j generalizing p₂ with
  | zero =>
    have := wc_uniq bd rev anti fit hp1 hp2
    subst this; exact hz
  | succ j ih =>
    obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
    have hprev := ih (by omega) hpm
    exact step (k₁ + j) (by omega) (by omega) pm p₂ hpm hp2
      (neq _ _ (by omega) (by omega) hpm) (neq _ _ (by omega) (by omega) hp2) hprev

lemma mono_const_qp {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v t₀ lo hi : ℕ} {q : Fin N}
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s u v k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s u v k → Wc n (b p₂) s u v (k + 1) →
      p₁ ≠ q → p₂ ≠ q → Zo (2 * n - 1) (d q p₁) t₀ = true → Zo (2 * n - 1) (d q p₂) t₀ = true)
    (neq : ∀ k p, lo ≤ k → k ≤ hi → Wc n (b p) s u v k → p ≠ q)
    {k₁ k₂ : ℕ} (hk1 : lo ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ hi)
    {p₁ p₂ : Fin N} (hp1 : Wc n (b p₁) s u v k₁) (hp2 : Wc n (b p₂) s u v k₂)
    (hz : Zo (2 * n - 1) (d q p₁) t₀ = true) : Zo (2 * n - 1) (d q p₂) t₀ = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  induction j generalizing p₂ with
  | zero =>
    have := wc_uniq bd rev anti fit hp1 hp2
    subst this; exact hz
  | succ j ih =>
    obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
    have hprev := ih (by omega) hpm
    exact step (k₁ + j) (by omega) (by omega) pm p₂ hpm hp2
      (neq _ _ (by omega) (by omega) hpm) (neq _ _ (by omega) (by omega) hp2) hprev

lemma mono_shift {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v lo hi : ℕ} {q : Fin N}
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s u v k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s u v k → Wc n (b p₂) s u v (k + 1) →
      p₁ ≠ q → p₂ ≠ q → Zo (2 * n - 1) (d p₁ q) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ q) (2 * (k + 1) + 2) = true)
    (neq : ∀ k p, lo ≤ k → k ≤ hi → Wc n (b p) s u v k → p ≠ q)
    {k₁ k₂ : ℕ} (hk1 : lo ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ hi)
    {p₁ p₂ : Fin N} (hp1 : Wc n (b p₁) s u v k₁) (hp2 : Wc n (b p₂) s u v k₂)
    (hz : Zo (2 * n - 1) (d p₁ q) (2 * k₁ + 2) = true) : Zo (2 * n - 1) (d p₂ q) (2 * k₂ + 2) = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  induction j generalizing p₂ with
  | zero =>
    have := wc_uniq bd rev anti fit hp1 hp2
    subst this; exact hz
  | succ j ih =>
    obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
    have hprev := ih (by omega) hpm
    exact step (k₁ + j) (by omega) (by omega) pm p₂ hpm hp2
      (neq _ _ (by omega) (by omega) hpm) (neq _ _ (by omega) (by omega) hp2) hprev

lemma mono_shift_qp {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v lo hi : ℕ} {q : Fin N}
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s u v k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s u v k → Wc n (b p₂) s u v (k + 1) →
      p₁ ≠ q → p₂ ≠ q → Zo (2 * n - 1) (d q p₁) (2 * k + 2) = true → Zo (2 * n - 1) (d q p₂) (2 * (k + 1) + 2) = true)
    (neq : ∀ k p, lo ≤ k → k ≤ hi → Wc n (b p) s u v k → p ≠ q)
    {k₁ k₂ : ℕ} (hk1 : lo ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ hi)
    {p₁ p₂ : Fin N} (hp1 : Wc n (b p₁) s u v k₁) (hp2 : Wc n (b p₂) s u v k₂)
    (hz : Zo (2 * n - 1) (d q p₁) (2 * k₁ + 2) = true) : Zo (2 * n - 1) (d q p₂) (2 * k₂ + 2) = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  induction j generalizing p₂ with
  | zero =>
    have := wc_uniq bd rev anti fit hp1 hp2
    subst this; exact hz
  | succ j ih =>
    obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
    have hprev := ih (by omega) hpm
    exact step (k₁ + j) (by omega) (by omega) pm p₂ hpm hp2
      (neq _ _ (by omega) (by omega) hpm) (neq _ _ (by omega) (by omega) hp2) hprev

lemma ne_wc_pair {n N : ℕ} {b : Fin N → ℕ → Bool} {s : Bool} {u v k : ℕ} {p q : Fin N}
    (hn : 1 ≤ n) (hp : Wc n (b p) s u v k) (hq : b q 0 ≠ b q 1) : p ≠ q := by
  rintro rfl
  have h0 := hp.1
  have h1 := hp.2 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.not_lt_zero, decide_false, Bool.xor_false] at h1
  exact hq (h0.trans h1.symm)

lemma ne_of_wc_sign {n N : ℕ} {b : Fin N → ℕ → Bool} {s1 s2 : Bool} {u v k u' v' k' : ℕ} {p q : Fin N}
    (hs : s1 ≠ s2) (hp : Wc n (b p) s1 u v k) (hq : Wc n (b q) s2 u' v' k') : p ≠ q := by
  rintro rfl; exact hs (hp.1.symm.trans hq.1)

lemma ne_of_wc_at {n N : ℕ} {b : Fin N → ℕ → Bool} {s : Bool} {u v k u' v' k' : ℕ} {p q : Fin N}
    (m : ℕ) (hm : m ≤ n - 1) (hp : Wc n (b p) s u v k) (hq : Wc n (b q) s u' v' k')
    (hdiff : (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))) ≠
             (decide (u' < m) ^^ (decide (v' < m) ^^ decide (k' < m)))) : p ≠ q := by
  rintro rfl
  have h1 := hp.2 m hm
  rw [hq.2 m hm] at h1
  revert h1 hdiff
  cases s <;> cases (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))) <;>
    cases (decide (u' < m) ^^ (decide (v' < m) ^^ decide (k' < m))) <;> simp



private theorem cert_pm_L2_R2_c2_13 : ckA 12 1089 2 9 0 76 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 [(2, 10)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.M 0 0x0 2 1 (.L 52 0x213c59213a59004274003c58003a58002c4000124200120c00140c00222b002e44003c5c002a5a004278002a4800242c00082e00488400960c00920c00080400952e009126004c9300952000911c004e98008604007e04007604008b1e00810e0078fe0074ee008b080084f80080f00074e4007ce00078d80072d80070d0006cc800529c005ed2005aca0054a7004487005e08005408005a00004400 22 33) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400920c00912600911800488400468000891a004c93004a8f0089040082f4007adc006ecc004e98004e94005cce00509f005c08005008 3)) (.M 0 0x0 1 1 (.M 0 0x0 2 1 (.LM 56 0x4258213c59213a59213459004274003c58003a58002c4000124200120c00345800140c002a5a00222b002a48002e44002434000c36003c5c000c04004278000e04001c1f00488400263800960c00920c00952e009126004c9300952000911c004e98002a4c007604008b1e0074ee008b080084f80074e4007ce00072d80070d0006cc000529c003254005ed20056c20054a700366b003667004268005e08005408005600003600 22) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400920c00912600911800488400468000891a004c93004a8f0089040082f4007adc006ecc004e98004e94005cce00509f005c08005008 3)) (.M 0 0x0 2 1 (.LM 43 0x4258213c59213a59213459004274003c58003a58002c4000124200120c00140c00222b002e44003c5c00427800488400960c00920c00952e009126004c9300952000911c004e98003458008b1e002a5a008b080084f8007ce00070d000529c002a4800242c005ed20054a700366b00082e004268005e08005408000804003600 22) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400920c00912600911800488400468000891a004c93004a8f0089040082f4007adc006ecc004e98004e94005cce00509f005c08005008 3)))) (.M 0 0x0 1 1 (.M 0 0x0 2 1 (.LM 46 0x140c00120c00222b002027002e44002c40002a5a003c5c003c58002a4c002630000a32004278000a0400488400960c00920c000e0400952e009126004c93001c1f00952000911c004e98002638007e04008b1e0078fe008b080084f8007ce00078d40070d0006ac400529c00384c005ed20058c60054a7003e7b003e73005e08005408005800003e00 3) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400920c00912600911800488400468000891a004c93004a8f0089040082f4007adc006ecc004e98004e94005cce00509f005c08005008 3)) (.M 0 0x0 2 1 (.LM 35 0x140c00120c00222b002027002e44002c40003c5c003c5800427800488400960c00920c00952e009126004c9300952000911c004e98008b1e002a5a008b080084f8007ce00070d000529c002a4800242c005ed20054a7003e7b00082e005e08005408000804003e00 3) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400920c00912600911800488400468000891a004c93004a8f0089040082f4007adc006ecc004e98004e94005cce00509f005c08005008 3)))) (.LM 16 0xe04000c04000a04000804001c1f001a1b00181700161300263800243400263000242c002a4c002a48003057003000 1)) = true := by decide +kernel
private theorem cert_pm_L2_R2_3_c3_02 : ckA 12 1089 2 9 0 67 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 [(2, 247), (3, 5)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 44 0x62b00060b0006ec4006cc00078dc0076d8007cf0007aec0080fb007ef70083000082fc00850700840c00120c001e27002a3c003854003e700064c700407c0064040042830044840074040070040068040072ea006ae2006ade0066d2005ec20072d40066bc006ab8005eb8005cac0046880050b2004eae00488f005008004808004e00 44) (.LM 46 0xc0400080400181b00141300203000202800244000284b003050183c511e3651003c6c1e3e6d003e6c00365000283800103a00100c00120c001e27002a3c003c60003854003e78003e70000e04001a1f00407c0022340042830044840024440068040066d20066bc005eb8005ca4004688002e48004aa600488f00326300325f004808004a00003200 1)) (.LM 38 0xa0400080400161700141300222c00202800244400244000264b00284c00283800103a00100c00120c001e27002a3c003854003850003e7000407c000e04004283001a1f004484002234007004006ae2006ab4005aa8004688003444004caa00488f003a73003a6b004808004c00003a00 1)) (.LM 16 0xe04000c04000a04000804001a1f00181b00161700141300223400203000222c002028002444002440002c4b002c00 1)) = true := by decide +kernel
private theorem cert_pm_L2_R2_3_c0_12 : ckA 12 1089 2 9 0 62 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 [(2, 247), (0, 6)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 3 1 (.M 0 0x0 3 2 (.L 53 0x2c48810058800048802c50812c4e81243a8124427500589c005080004e800040740042740050840058a0005eb00062bf0064c40068c8006ad3006a0c00100c001a2300223400264400488400284c004487002a50004404002c57002e58005a04005204004a040054b6004ca6004ca2004696004692003e8200549800467c004c78003e78003c7000305c003676003472003263005890003608003208003400 32 44) (.LM 33 0x4274004074005084004e80004487006ea0006c9c0044040072dc0070d8005a04005204004a040076e70074e30054b6004ca6004ca2004696003e820078ec0078e800549800467c004c78003e78003c70007af3003676003472007a0c003608003400 29)) (.LM 33 0x4274004074005084004e800044870058a000569c004404005eb0005cac005a04005204004a040062bf0060bb0054b6004ca6004ca2004696003e820064c40064c000549800467c004c78003e78003c700066cb00367600347200660c003608003400 29)) (.LM 16 0xe04000c04000a0400080400181f00161b001417001213001e30001c2c001e28001c2400203c002038002443002400 1)) = true := by decide +kernel
private theorem cert_pm_L2_R2_32_c1_01 : ckA 12 1089 2 9 0 15 0xb52165215421532115210521b52065205420532015300530083304220423 [(2, 247), (0, 251), (1, 3)] [] [] (.LM 14 0x612000a10000604000c14001c04001a3a001a3000182c001628000e1800122a00101f001200001000 4) = true := by decide +kernel
private theorem cert_pm_L2_R2_320_c3_2 : ckA 12 1089 2 9 0 46 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 [(2, 247), (0, 251), (1, 254), (3, 4)] [] [] (.M 0 0x0 3 1 (.LM 30 0x2440122641121841121c31002640002030001820000a22000a0c000c0c00121b001a2400243800223400264800264400284c002a53002c54001c30001632002e5800162800141c00305f001e3b00081e003008000804001e00 16) (.L 34 0x254879004a78004878253879243879254271244271004a84004884004270004070003c70004680004878004e90004c8c00529c0050980056a70054a3003e820058ac0058a8003e74003a6c005ab300448700347200326e004a90005a0c003408004404003200 30 37)) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R0_pos3 : ckA 12 1025 2 9 8 12 0xb43174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R0_pos1 : ckA 13 2177 2 10 8 12 0xc43174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R0_pos2 : ckA 13 2113 2 10 8 12 0xc43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R0_pos0 : ckA 14 4417 2 11 8 12 0xd43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R1_pos3 : ckA 12 65 2 9 8 27 0xb831a8319831793178316931683195318531b431a43194318431b421a421842154219321532119411521094105210832083304220423 [] [(12, 3, 0), (3, 13, 0)] [] (.LM 44 0x1e2409203d0f0e250f181d002024002030001e3000181c00223011063100220c00180c100e25111a0d0c1a0d00201c00161c00121c001c2c001e2400263c002438002a4c002848002e57002c5300142e00305c003058001420001018003263000a1e00081a00346400224000203c002234001a3000340c001a0c000a08002204000800 9) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R1_pos1 : ckA 13 2113 2 9 8 27 0xc8319831793178316931683195318531c431b431a43194318431b421a421842154219321532119411521094105210832083304220423 [] [(12, 3, 0), (3, 13, 0)] [] (.LM 44 0x1e2409203d0f0e250f181d002024002030001e3000181c00223011063100220c00180c100e25111a0d0c1a0d00201c00161c00121c001c2c001e2400283c002638002c50002a4c00305b002e5700142e00326000325c001420001018003467002447002443000a1e00081a00203c002234001a3000340c001a0c000a08002404000800 9) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R1_pos2 : ckA 13 1089 2 9 8 29 0xc831b8319831793178316931683195318531c431b431a43194318431c421b421a421842154219321532119411521094105210832083304220423 [] [(13, 3, 0), (3, 14, 0)] [] (.LM 46 0x2024092241100e2510181d00222400223000203000181c001a3300263413063500260c001a0c110e25131c0d0d1c0d00221c00161c00121c001e2c002024002a4000283c002e54002c5000325f00305b00142e00346400346000142000101800366b002447000a1e00081a00386c002648002240002638001c3400380c001c0c000a08002604000800 9) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R1_pos0 : ckA 14 5185 2 9 8 28 0xd8319831793178316931683195318531d431c431a43194318431c421b421a421842154219321532119411521094105210832083304220423 [] [(13, 3, 0), (3, 14, 0)] [] (.LM 45 0x2024092241100e2510181d00222400223000203000181c001a3300243412063500240c001a0c110e25121c0d0d1c0d00221c00161c00121c001e2c002024002a4000283c002e54002c5000325f00305b00142e00346400346000142000101800366b00264b002647000a1e00081a002240002438001c3400360c001c0c000a08002604000800 9) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R2_pos3 : ckA 12 1088 2 9 8 19 0xb8319831793169319531b4319431543193215321193115310941093105310832083304220423 [] [(0, 5, 2), (8, 0, 5)] [] (.L 24 0x80c01060801000c10001000060411080a01001018001420001828001c30000808000800000e13001e3800121c00203f002240001624002447001a2f00101400240c000c08001a04 0 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R2_pos1 : ckA 13 2178 3 10 8 20 0xc941a9418a417a41a641c541a5416541a43164312a4126411a410a510a4106410942094305320533 [] [(0, 5, 2), (7, 0, 5)] [] (.L 25 0x70c01060801000c10000e00060411070a01000e1800121f001624001a2c001e3400080800080000101300203c00142000224300244400182800264b001c33000e1400260c000c08001c04 0 7) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R2_pos2 : ckA 13 2177 3 10 8 21 0xc941a9418a417a41a641c541a5416541a43164312a4126411a511a410a510a4106410942094305320533 [] [(0, 7, 5), (10, 0, 8)] [] (.LM 33 0x1010080e11080011081401000e100014000804110700110a0a01001420000a00001417001828001c30002038000808000800001213002240001624002447002648001a2c00284f001e37000c2200101c00141400280c001008000c08000a08001e04 4) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R2_pos0 : ckA 14 4357 4 11 8 22 0xda51ba519b518b51b751d651b6517651b54175413b5137512b511b611b510b610b5107510a520a5306420643 [] [(0, 7, 5), (9, 0, 8)] [] (.LM 34 0x1010080e11080011081201000e10001200080411070011090a01001220000a00001627001617001a2c001e3400223c00080800080000141300244400182800264b00284c001c30002a5300203b000c2200101c001214002a0c001008000c08000a08002004 4) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R3_pos3 : ckA 12 65 2 9 8 25 0xb431a4315431532115310531b940b540b830a830983078306830b53085308430b520a5208320183008300832083304220423 [] [(2, 7, 32), (8, 2, 35)] [] (.L 40 0x110e0900221c00220811241d11160900241c001608000e0802202d121e1d12041d0b260907100900260800200800284f002a5000243c00203c001e38001c34001836002c54001828001424001218000c14002e5b00081600305c00244400262c00222c00202c001e1c00101c00080c002408003004002600 2 17) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R3_pos1 : ckA 13 2113 2 9 8 25 0xc940a940984079406940a5409540c520b520a5209520a4209420842054208320432018301430083004300832083304220423 [] [(2, 15, 32), (16, 2, 35)] [] (.LM 48 0x2634131835130435002630002608132431131e09002430001e08001a08131e31121631121c2d0f20090d20090d1e09002848002a53002c54002034001e30001c2c00143600143200142e002e5800162400142000121c00101800305f00224300223f00223b000a1e00081a00264800263c00203c002438001e34001a3000182c000a0c003008002008000804002200 13) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R3_pos2 : ckA 13 1089 2 9 8 25 0xc431b4315431532115310531c940c540c830b830983078306830c53085308430c520b5208320183008300832083304220423 [] [(2, 7, 35), (8, 2, 38)] [] (.L 40 0x110e0900221c00220811241d11160900241c001608000e0802202d121e1d12041d0b260907100900243c00260800200800284f001c42001c3e002a50001c34001836002c54001828001424001218000c14002e5b00081600305c00244400262c00222c00202c001e1c00101c00080c002408003004002600 2 17) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R3_pos0 : ckA 14 5185 2 9 8 33 0xd8319831793169319531d43194315431932153211931153109310531d830b830983078306830d530b53085308430d520c520b5208320183008300832083304220423 [] [(2, 7, 35), (8, 2, 38)] [] (.LM 60 0x18200c28210c04210c2209002830002820002208140e3114042114041d081a09110e09001a20001a08000e080224350d04211400210d2609071009002808002800002c53003058003460003868002608002408002a4f00204a002046003a70002e5400203c003c77001c3e003e7800325c001c2c001628001418000c1400407f00366700122300081600263400243400223000221c00181c00101c00400c00080c002808001008003604002600001200001000 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R4_pos3 : ckA 12 1088 2 9 8 33 0xb8319831793169319531b431943184316431543184217421542193217321632153214321194115411931153114311521094109310531043105210832083304220423 [] [(5, 0, 0), (0, 10, 0)] [(0, 7, 2, 0, 12, 5), (17, 0, 15, 18, 0, 15)] (.R 51 0xe0000181f00263800263000344c003868000c08000c0000161b003a7000202c001e28003c77003e78003458003254003050002e40002e3c003034002c0800407f00366b00366700366300365f00285a00285600305c003258002a48002840002240001c30001a2c002228001628002024001624001c2000261c001018001414000c1400121000400c001c08001008000e08003604000800 0 7 2 0 12 5 (.R 31 0x2600002200001000113001131c010814010e0c01003044001420001c180030001820450a0a210e1819181601003040001818001014001600192a49182e41182841181a2d0e04190c0019080415050c091114010b1401130e01080c01 17 0 15 18 0 15 (.L 13 0x1a260100344c0034001a004d1a2c01002c00163201160401003200000400192401021001002400 0 26))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R4_pos1 : ckA 13 2178 3 10 8 52 0xc941a9418a4189417a417941a6419641c541a541954175416541953185316531a43184317431643154312a5126512a412641254126311a5116511a41164115410a5106510a41064105410631c5406540c6307630c5306530c4305430254005400942094305320533 [] [(15, 0, 0), (0, 20, 0)] [(0, 17, 2, 0, 22, 5), (0, 17, 2, 0, 28, 8), (33, 0, 18, 34, 0, 18)] (.R 201 0x220000385b003847004c78004678004670004644004c0800549800529800529400548c00528800546c00526c00243c002408005aa80058a4003a5c00365400264800284000244000283c002a38002838001e34002824002408002008003600002a00002800002400002000003a5f003657003453003a4b00364300343f005eb4005cb0005498005294004c7800487400406c003e68003834002c34002034001e3400541c00121c004c08001a08001a00001200000e000062bf0060bb00489a004896001836001026000c1e0064c40064c000509c005498005294005090004e90004e80004880004e7c005478004678005074004e6c003a6c00406400366400505c004e5400142000541c001818001018000c140066cb0056ab0056a70056a300569f00267a001c6600162b0008160064c40064c0005eb4005cb0005aa80058a400509c005498005298005294005090004e9000548c004c8c004a88005084004e80004880004280005478004c78004678005074004874004670003c70004e6c00406c003a6c003e6800406400366400546000505c003a5c004658003058004e54003654002e54004450004250003650003050002a5000544c003c4c00304c00284c003c48003048002648004644003840002c4000284000264000244000283c00263c00243c00203c002a38002838003834002c34002034001e3400282400142000541c00121c001018000c1400660c004c08003c08003808003008002c08002608002408002208002008001e08005604000804004e00003600002a00002800002400002000001e00001c00001a00001600001200000e00000400 0 17 2 0 22 5 (.R 0 0x0 0 17 2 0 28 8 (.R 129 0x3c48003048004600004200003c000030000026001e2049182049215001233c011e28011828011328011e2001182001005084003c5000305000284c003c400030400050002840851e1e51181e511e1251181251141e4d1e3841182c411e26411826411e263d18263d1e1a3d181a3d1e3835182c351e0435180435282a01132001005288005080005054003c40003840003040002c40002640003c3c00303c00263c003834002c34003c24003024002824001a08002a001536a1152ea1294a89284085284e81284881284e6d283a6d283a5d284e552736551e005118005114204d141e4d1e26491826491e04491804491324411e04411c04411804411604411304411c004116004114004113243d1e043d18043d13043d1e04351c04351804351604351c00351600351e00251800251400252a001d263c091024090f24090f20090d2009284e012338011e38012a3601293601273601232c01182c012228012128011b2801152801132401022401232201132001022001151c01141c01003800002c00 33 0 18 34 0 18 (.L 27 0x2a460100548c004c8c004c1c0054002a008d26008d26001d2a4c01004c1c004c0026541d26001d26520126040100541c0052000004002a001d2944012a3c012a30012a26010226011e2401182401004400 0 42)))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R4_pos2 : ckA 13 2177 3 10 8 32 0xc941a9418a417a41a641c541a541954175416541953185316531a4318431743164312a5126512a4126412541263115410a510a41064106310942094305320533 [] [(8, 0, 0), (0, 10, 0)] [(0, 6, 2, 0, 12, 8), (16, 0, 18, 17, 0, 18)] (.R 46 0xc0000181b00243800243000325400324800322c003664000a08000a0000161700386c003050001e2c003a73002656002652003c74002e4c002c3c00263c002e34001a2c001e24001624003e7b00346700346300345f00345b000e3a000826002e5800305400284400203c001c30002028001628002418003e0c001c08000e08000c08003404000800 0 6 2 0 12 8 (.R 24 0x2400002000102e01121c010e0a01002e40001c14002e00171e410e1815171601002e3c001814001600182845172c3d17263d171a2d0e04150c00151916011014010b1401120c01 16 0 18 17 0 18 (.LM 9 0x3248190049003200192a01002a00153001003000182201002200 18))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R4_pos0 : ckA 14 4357 4 11 8 55 0xda51ba519b519a518b518a51b751a751d651b651a65186517651a64196417641b54195418541754165413b6137613b513751365137412b6127612b51275126511b611b51165117410b6107610b5107510741d6507650d7408740d6407640d5406540365006500a520a5306420643 [] [(20, 0, 0), (0, 23, 0)] [(0, 16, 2, 0, 21, 5), (0, 16, 2, 0, 25, 8), (0, 16, 2, 0, 31, 11), (36, 0, 21, 37, 0, 21)] (.R 208 0x2000003e67003e57003e43005284004c84004c7c004c40005208005aa40058a40058a0005a98005894005a780058780022080060b4005eb0004068003c60002e5400304c002e4c00244400223c002e34002e24002208001e08003c00003000002e00002200001e0000406b003c63003a5f004047003c3f0064c00062bc005aa40058a0005284004e80004678004474003e34003234002e34002a34001e34005a1c00121c005208001a08001a00001200000e000068cb0066c7004ea6004ea2001836001026000c1e006ad0006acc0056a8005aa40058a000569c00549c00548c004e8c005488005a84004c84005680005478004078004670003c70005a6c005668005460005a58001420005a1c001818001018000c14006cd7005cb7005cb3005caf005cab00248600246e00245a001c72001c4e00162b000816006ad0006acc0064c00062bc0060b4005eb00056a8005aa40058a40058a000569c00549c005a9800529800509400569000548c004e8c00488c005a84005284004c84005680004e80004c7c00427c005478004678004078004474004670003c70005a6c005668004068004c64003664005460003c60003460004a5c00485c003c5c00365c00305c005a58002e58004c54002e54002c5400304c002e4c004248003648002c48004244003644002c44002444004c40003e3c00323c002a3c00243c00223c003e34003234002e34002a34001e34002e24001420005a1c00121c001018000c14006c0c005208004208003e08003608003208002c08002a08002408002208002008001e08005c04000804005400003c00003000002e00002600002200001e00001c00001a00001600001200000e00000400 0 16 2 0 21 5 (.R 0 0x0 0 16 2 0 25 8 (.R 0 0x0 0 16 2 0 31 11 (.R 136 0x425c00365c002e58004244003644002c44004c00004800211a5d1b1a5d21005d1b005d171a59211e451b1e45161e45245601264201211e011b1e01161e0100569000423c00363c002c3c004234003634002c340056002b469121125d1b125d16125d213e3d1b323d162a3d21243d1b243d16243d213e351b3235162a352104351b04351604352b300100589400568c00566000423c003e3c00363c00323c002c3c002a3c00243c003e34003234002a34004224003624002e24002c24001a08003000183cad1834ad2c50952b46912b548d2b4e8d2b54792b40792b40692b54612a3c6121005d1b005d172a591700552124451b24451624452104451b044516044512223d21043d1f043d1b043d19043d16043d15043d12043d1f003d19003d15003d2104351f04351b04351904351604351504351f00351900351500352100251b00251700251600252d001d2942090f22090d1e092b5401263e01213e012d3c012c3c012a3c012632011b3201252e01242e011e2e01182e01262a01162a01182601172601022201262001021e01003e00003200002a00 36 0 21 37 0 21 (.LM 34 0x5a9800529800521c2d009929009929001d00521c005a00005200295a1d29001d2d5201290401005a1c0052000004002d001d2958012d42012d36012d2c01022c01005800004200003600002c002c4a01212e011b2e01162e012122011b2201162201004a00 38))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R5_pos3 : ckA 12 65 2 9 8 9 0xb520a520a320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 14 0x80c09001008000c08080e09060e09001018000a1a000a1000061200101c000e18000e08000604001000 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R5_pos1 : ckA 13 2113 2 9 8 10 0xc520b520a520a320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 15 0x80c09001008000c08080e09060e09001018000a1a000a1000122300061200101c000e18000e08000604001200 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R5_pos2 : ckA 13 1089 2 9 8 9 0xc520b520b320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 14 0x80c09001008000c08080e09060e09001018000a1a000a1000061200101c000e18000e08000604001000 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R5_pos0 : ckA 14 5185 2 9 8 10 0xd520c520b520b320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 15 0x80c09001008000c08080e09060e09001018000a1a000a1000122300061200101c000e18000e08000604001200 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R6_pos3 : ckA 12 65 2 9 8 83 0xb831a8319831793178316931683195318531b431a431943184315431b521a5216521b421a4218421542193215321432119411541193115311431152109410931053104310521b940a94098407940694095406540b830a830983078306830b53095308530943084305430b520a520952085206520b42094208420742064205420b320832073206320532043201830153014301420132008300530043004200832083304220423 [] [(64, 3, 32), (3, 65, 35)] [(49, 0, 0, 54, 0, 0), (0, 51, 2, 0, 56, 5), (29, 3, 27, 28, 3, 27)] (.R 288 0x161b00971c0095180056a800648c001c30001c2c001c28001c18001c0c006408005008007200006c00006200006ecb006cc70058af009b2c009928007ee8007ce40078dc0076d80072d8005ab000509c004e98004c9400447c00385c003658002e58003454002c5400304800364400304400264400224000523c00283c008838003c38002638002634001c3000300c00260c00200c001c0c003000009f37009d3300851200850e007cfe004896003c82003c7e00266200265e00265a002656001a4a001a46001a4200a13c00a138008af80084f8008af0007cf0008aec0082e80080e80074e40072dc0078d4006ed4005cb400488400427c00366800386400366400345800325800325000324c002e4c002c4c00284c003e44003c44003244002c44002a4400264400223c003238002c38002238002038001e38003c34002634001c34002230002228001c28001a2800a34300911f00911b0091170068ea0060d600386f00386b003867000e32000a2a00a54400a13c00a138009b2c00992800932000971c009518008904008704008700008300008cfc008af80084f8008ef4008af0007cf00082e80080e8007ee80082e4007ce40074e4007ae00074e00078dc0072dc0076d80072d80078d4006ed4005eb8005cb4005ab00082a80056a800509c004e98004c9400648c00508c00548800488400548000447c00427c005074004674003a7000546c00446c00546800366800386400366400545c00405c00385c00365c00325c003658003458003258002e58003454002c54003250003c4c00324c002e4c002c4c00284c003a48003048005244003e44003c44003644003244003044002c44002a44002644002a4000224000523c00283c00223c008838003c38003238002c38002638002238002038001e38002634001c34003230002630002230001c3000262c001c2c00182c008228002228001c28001a28001628001424008220006620003c2000142000122000221c002218001c18001618000e1800821000521000a40c00820c00800c00320c00260c00240c00220c00200c001c0c00180c00160c00140c00100c000e0c000c0c006808006608006408005e08005008009204008804008204002204001c04001a04001404001004000e04000c04000a04000804000604007200006c00006400006200006000004600003a00003000 49 0 0 54 0 0 (.R 25 0x3628002e280066200066080066000070cf0080e8007ee8007ae000446c00405c008cfc008ef400548800548000546c00545c005458003218001618000e1800160c000c0c000c04006c00 0 51 2 0 56 5 (.R 201 0x31075413271033271412e7141545d41325d41145d1d062119820d08820d1d240d1c3205190c050082a80082640082280082200083000082a8008264008228008220003a2000321800320c00240c00100c0032042a2305082305410701412aa9086675412265411c652a3455412255412055033049082645411845412241411c41418839418831441c31411c31411c2941222119021940860d18820d19020d08020d192c05082c05082605192205082205191c05131c05006674005468008260008244008838008238002c2000262000222000860c003204002c04002604002204001c043304752a2c692a2a69411c65011c654174614122614100610122590812592a2c55412055011c4d08124d081c45410845412241442239412239012239412229161425131425113c2111521143800d41020d1d46091182054172010082e80082e400746000545c005458008254008844008244005444005244003c44008240002e28002c28002628002220001c2000800c0046080082040072001007050a07054174e502508d0250753300752a36694118653a006119365d2a2c5d0a2c5d2a36590a36590936590914592a2c5541225509144d2a36451e2645192645291e451e1c45081445440645410645441839411839081239410c39192631192231132231191c31131c31191631131631440631410631191c2d131c2d172629162629161c29131c29111c29131a291b14250e1425191c1941061944820d43820d40820d19260d191c0d131c0d0e180d0a160d0b0c0d0a020d08020d236409162605131a05110e05110c050e0c05070c054106053a7001396c01007000 29 3 27 28 3 27 (.L 4 0x4138051c060500827000380c 1 65)))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R6_pos1 : ckA 13 2113 2 9 8 82 0xc8319831793178316931683195318531c431943184315431c521b521a5216521c421b421a4218421542193215321432119411541193115311431152109410931053104310521c940a94098407940694095406540c830983078306830c53095308530943084305430c520a520952085206520c42094208420742064205420c320832073206320532043201830153014301420132008300530043004200832083304220423 [] [(63, 3, 32), (3, 64, 35)] [(64, 3, 0, 65, 3, 0), (48, 0, 0, 53, 0, 0), (0, 50, 2, 0, 55, 5), (29, 3, 27, 28, 3, 27)] (.R 179 0xa34300932300931f00931b0066e6005ed2005cb7003a73003a6f003a6b003a67000e32000a2a00a13c00a138009b2c00992800972000951c008b10008b04008b000089000087000083000086fc0080fc008ef8008cf40084f40090f0008cec007aec0082e4007ee4007ce40082e0007ae00072e00078dc0072dc0076d80070d80074d40070d40076d0006cd0005ab00058ac0080a40054a4004c9400628c004e8c00528800488400528000447c00427c004e7400467400526c00446c00526800366800386400366400525c00405c00385c00365c00325c003658003458003258002e58003454002c54003250003c4c00324c002e4c002c4c00284c003a48003048005044003e44003c44003644003244003044002c44002a44002644002a4000224000503c00283c00223c008a38003c38003238002c38002638002238002038001e38002634001c34003230002630002230001c3000262c001c2c00182c008028002228001c28001a28001628001424008220008020006420003c2000142000122000221c002218001c18001618000e1800821000801000501000a20c00800c007e0c00320c00260c00240c00220c00200c001c0c00180c00160c00140c00100c000e0c000c0c006608006408006208005c08004e08009204008a04008204008004002204001c04001a04001404001004000e04000c04000a04000804000604007000006a00006200006000005e00004600003a00003000 64 3 0 65 3 0 (.R 113 0x161b00972000951c0054a400628c001c30001c2c001c28001c18001c0c006208004e08007000006a00006000006cc7006ac30056ab004c9e009b2c009928008b10007ce4007ae00076d80074d40070d40058ac004c9400447c00385c003658002e58003454002c5400304800364400304400264400224000503c00283c008a38003c38002638002634001c3000300c00260c00200c001c0c003000009f37009d3300851600851200850e007afa004896003c82003c7e00266200265e00265a002656001a4a001a46001a4200a13c00a138008cf40084f4008cec007aec008ce80082e4007ee40072e00070d80076d0006cd0005ab000488400427c00366800386400366400345800325800325000324c002e4c002c4c00284c003e44003c44003244002c44002a4400264400223c003238002c38002238001e38003c34002634001c34002230002228001c28001a2800820c 48 0 0 53 0 0 (.R 24 0x3628006420006408006400006ecb007ee4007ce40078dc00446c00405c008ef80090f000528800528000526c00525c005258003218001618000e1800160c000c0c000c04006a00 0 50 2 0 55 5 (.R 232 0x31075403271033271402e7140525d40325d40145d1d062119820d08820d19800d08800d1d240d1c3205190c050080a40082640080640080280082200080200081060080fc0080a4008264008064008028008220008020003a2000321800320c00240c00100c0032040823052923010823014006fd402aa5086475412265402265411c65401c65293455402255402055033049082645411845401845402241401c41418a39408a39418a31408a31451c31411c31401c31401c294122214022211902193f860d18820d19020d08020d192c05082c05082605192205082205191c05131c05006474005268008260008244008044008a38008238008038002c2000262000222000860c003204002c04002604002204001c04320475292c69292a69411c65401c65011c65417261412261410061012259081259292c55402055011c4d08124d081c45410845400845402241452239412239402239012239402229161425131425113c21115011437e0d41020d40020d1d46091180054170010082e40082e000726000525c005258008054008a44008244008044005244005044003c44008040002c28002628002220001c2000820c007e0c0046080082040080040070004589011007010a07014172e1024e8d024e7532007529366941186540186539006119365d292c5d2936590a3659093659091459292c5540225509144d2936451e2645192645281e451e1c45081445450645410645400645451839411839401839081239410c39400c39192631192231132231191c31131c31191631131631450631410631400631191c2d131c2d172629162629161c29131c29111c29131a291b14250e1425191c1941061940061945820d43800d41800d3f800d19260d191c0d131c0d0e180d0a160d0b0c0d0a020d08020d236209418005162605131a05110e05110c050e0c05070c05400605396e01386a01006e00 29 3 27 28 3 27 (.L 4 0x4038051c060500807000380c 1 64))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R6_pos2 : ckA 13 1089 2 9 8 84 0xc831b8319831793178316931683195318531c431b431943184315431c521b5216521c421b4218421542193215321432119411541193115311431152109410931053104310521c940b940a94098407940694095406540c830983078306830c53095308530943084305430c520b520a520952085206520c42094208420742064205420c320832073206320532043201830153014301420132008300530043004200832083304220423 [] [(65, 3, 35), (3, 66, 38)] [(50, 0, 0, 55, 0, 0), (0, 52, 2, 0, 57, 5), (30, 3, 27, 28, 3, 27)] (.R 285 0x161b00992000971c0056a8006690001c30001c2c001c28001c18001c0c006608005008007400006e000064000070cf006ecb0058af004ea2009d30009b2c0080ec007ee8007ae00078dc0074dc005ab0004e9800468000385c003658002e58003454002c5400304800364400304400264400224000523c00283c008a38003e38002638002634001c3000300c00260c00200c001c0c00300000a13b009f37008716008712007f02004a9a003e86003e8200266200265e00265a002656001a4a001a46001a4200a34000a33c008cfc0086fc008cf4007ef4008cf00084ec0076e80074e0007ad80070d8005cb4004a8800448000366800386400366400345800325800325000324c002e4c002c4c00284c004044003e44003244002c44002a4400264400223c003238002c38002238002038001e38003e34002634001c34002230002228001c28001a2800a54700932300931f00931b006aee0062da005ebb003a73003a6f003a6b003a67000e32000a2a00a74800a34000a33c009d30009b2c00952400992000971c008b08008908008904008504008f00008cfc0086fc0090f8008cf4007ef40084ec0080ec0084e8007ee80076e8007ce40076e4007ae00074e00078dc0074dc007ad80070d80060bc005cb4005ab00084a80056a8004e9800669000509000548c004a88005484004680004480005078004878003c7400546c00466c00546800366800386400366400545c00425c00385c00365c00325c003658003458003258002e58003454002c54003250003e4c00324c002e4c002c4c00284c003c48003048005244004044003e44003644003244003044002c44002a44002644002a4000224000523c00283c00223c008a38003e38003238002c38002638002238002038001e38002634001c34003230002630002230001c3000262c001c2c00182c008428002228001c28001a28001628001424008420006820003e2000142000122000221c002218001c18001618000e1800841000521000a60c00840c00820c00320c00260c00240c00220c00200c001c0c00180c00160c00140c00100c000e0c000c0c006a08006808006608006008005008009404008a04008404002204001c04001a04001404001004000e04000c04000a04000804000604007400006e00006600006400006200004800003c00003000 50 0 0 55 0 0 (.R 24 0x3628002e280068200068080068000072d30080ec007ce400466c00425c008f000090f800548c00548400546c00545c005458003218001618000e1800160c000c0c000c04006e00 0 52 2 0 57 5 (.R 201 0x31079423271033271422e7142545d42325d42145d1e062119840d08840d1e240d1c3205190c050084a80084640084280084200085040084a8008464008428008420003c2000321800320c00240c00100c0032042a2309082309420705422aa9086879422265421c652a3455422255422055033049082645421845422241421c41428a39428a31451c31421c31421c2942222119021941880d18840d19020d08020d192c05082c05082605192205082205191c05131c05006878005468008460008444008a38008438002c2000262000222000880c003204002c04002604002204001c043404792a2c692a2a69421c65011c654276614222614200610122590812592a2c55422055011c4d08124d081c45420845422241452239422239012239422229161425131425113e2111521144820d42020d1e48091184054274010084ec0084e800766000545c005458008454008a44008444005444005244003e44008440002e28002c28002628002220001c2000820c0048080084040074001007090a07094276e90250910250793400792a36694218653b006119365d2a2c5d0a2c5d2a36590a36590936590914592a2c5542225509144d2a36451f2645192645291e451f1c45081445450645420645451839421839081239420c39192631192231132231191c31131c31191631131631450631420631191c2d131c2d172629162629161c29131c29111c29131a291b14250e1425191c1942061945840d44840d41840d19260d191c0d131c0d0e180d0a160d0b0c0d0a020d08020d246609162605131a05110e05110c050e0c05070c054206053b72013a6e01007200 30 3 27 28 3 27 (.L 4 0x4238051c060500847000380c 1 66)))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R6_pos0 : ckA 14 5185 2 9 8 82 0xd8319831793178316931683195318531d431943184315431d521c521b5216521d421c421b4218421542193215321432119411541193115311431152109410931053104310521d940a94098407940694095406540d830983078306830d53095308530943084305430d520a520952085206520d42094208420742064205420d320832073206320532043201830153014301420132008300530043004200832083304220423 [] [(63, 3, 35), (3, 64, 38)] [(64, 3, 0, 65, 3, 0), (48, 0, 0, 53, 0, 0), (0, 50, 2, 0, 55, 5), (29, 3, 27, 28, 3, 27)] (.R 178 0xa34300932300931f00931b0066e6005ed2005cb7003a73003a6f003a6b003a67000e32000a2a00a13c00a138009b2c00992800972000951c008b10008b04008b000089000087000083000086fc0080fc008ef8008cf40084f40090f0008cec007aec0082e4007ce40082e0007ae00072e00078dc0072dc0076d80070d80074d40070d40076d0006cd0005ab00058ac0080a40054a4004c9400628c004e8c00528800488400528000447c00427c004e7400467400526c00446c00526800366800386400366400525c00405c00385c00365c00325c003658003458003258002e58003454002c54003250003c4c00324c002e4c002c4c00284c003a48003048005044003e44003c44003644003244003044002c44002a44002644002a4000224000503c00283c00223c008a38003c38003238002c38002638002238002038001e38002634001c34003230002630002230001c3000262c001c2c00182c008028002228001c28001a28001628001424008220008020006420003c2000142000122000221c002218001c18001618000e1800821000801000501000a20c00800c007e0c00320c00260c00240c00220c00200c001c0c00180c00160c00140c00100c000e0c000c0c006608006408006208005c08004e08009204008a04008204008004002204001c04001a04001404001004000e04000c04000a04000804000604007000006a00006200006000005e00004600003a00003000 64 3 0 65 3 0 (.R 112 0x161b00972000951c0054a400628c001c30001c2c001c28001c18001c0c006208004e08007000006a00006000006cc7006ac30056ab004c9e009b2c009928008b10007ce4007ae00076d80074d40070d40058ac004c9400447c00385c003658002e58003454002c5400304800364400304400264400224000503c00283c008a38003c38002638002634001c3000300c00260c00200c001c0c003000009f37009d3300851600851200850e007afa004896003c82003c7e00266200265e00265a002656001a4a001a46001a4200a13c00a138008cf40084f4008cec007aec008ce80082e40072e00070d80076d0006cd0005ab000488400427c00366800386400366400345800325800325000324c002e4c002c4c00284c003e44003c44003244002c44002a4400264400223c003238002c38002238001e38003c34002634001c34002230002228001c28001a2800820c 48 0 0 53 0 0 (.R 23 0x3628006420006408006400006ecb007ce40078dc00446c00405c008ef80090f000528800528000526c00525c005258003218001618000e1800160c000c0c000c04006a00 0 50 2 0 55 5 (.R 232 0x31075403271033271402e7140525d40325d40145d1d062119820d08820d19800d08800d1d240d1c3205190c050080a40082640080640080280082200080200081060080fc0080a4008264008064008028008220008020003a2000321800320c00240c00100c0032040823052923010823014006fd402aa5086475412265402265411c65401c65293455402255402055033049082645411845401845402241401c41418a39408a39418a31408a31451c31411c31401c31401c294122214022211902193f860d18820d19020d08020d192c05082c05082605192205082205191c05131c05006474005268008260008244008044008a38008238008038002c2000262000222000860c003204002c04002604002204001c04320475292c69292a69411c65401c65011c65417261412261410061012259081259292c55402055011c4d08124d081c45410845400845402241452239412239402239012239402229161425131425113c21115011437e0d41020d40020d1d46091180054170010082e40082e000726000525c005258008054008a44008244008044005244005044003c44008040002c28002628002220001c2000820c007e0c0046080082040080040070004589011007010a07014172e1024e8d024e7532007529366941186540186539006119365d292c5d2936590a3659093659091459292c5540225509144d2936451e2645192645281e451e1c45081445450645410645400645451839411839401839081239410c39400c39192631192231132231191c31131c31191631131631450631410631400631191c2d131c2d172629162629161c29131c29111c29131a291b14250e1425191c1941061940061945820d43800d41800d3f800d19260d191c0d131c0d0e180d0a160d0b0c0d0a020d08020d236209418005162605131a05110e05110c050e0c05070c05400605396e01386a01006e00 29 3 27 28 3 27 (.L 4 0x4038051c060500807000380c 1 64))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R7_pos3 : ckA 12 1088 2 9 8 25 0xb940a940984079406940954095309430b5209520b42094205420b32083204320194018301430083004300832083304220423 [] [(5, 0, 15), (0, 7, 15)] [] (.LM 43 0x101c081e1d081c1d001e20001c20001e1c001c1c0f00210e00210e161d0f141d0e141d080a01001014001a2000243c00223400264800264400284c002a53002c5400161c002e58001c2c001e28001c2800305f00203f00183a00122a00182400141c001218000e14000c10000a0c003008000804002000001e00001c00000a00 7) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R7_pos1 : ckA 13 2178 3 10 8 39 0xc541654164315431264125411641154105410631ca50ba50a9508a507a50a650a640a5409540c630a630a5309530653054302a50295025401a5019501a4019400a40094005400942094305320533 [] [(5, 0, 18), (0, 7, 18)] [(30, 0, 0, 31, 0, 0)] (.R 33 0x407400305c003c0000448300427b003263004888004684003464002440001e42004a90004a8c003668001e38001c2c004c9700386f00264b00082e00407c00405800142000121c00101c001018000c14000a0c003808004c04000804003a00002600 30 0 0 31 0 0 (.LM 38 0x2c50162e51162051002e50002840002030001232001214090015001200090e01000e00072c01002c1c16401d20101d004020200c21004018203e211f1421200019003e28000c001624411f0029203a010a0a01060a01001414001a2b002234002c48002a44002c00002e58002e54003e00 20)) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R7_pos2 : ckA 13 2177 3 10 8 26 0xca50ba50a9508a507a50a650a640a540c630a630c530a5306530c430943054302a50294025401940094005400942094305320533 [] [(6, 0, 18), (0, 8, 18)] [] (.LM 44 0x1220092021091e21002024001e24002020001e201000250f00250f18211016210f1621090c01001218001c2400264000243800284c002848002a50001820002c57002e58001e3000202c001e2c001a3e00142e00305c001a2800162000141c003263002243000a22000a1a00081e000a0c003208000804002200002000001e00000c00 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R7_pos0 : ckA 14 4357 4 11 8 41 0xd6517651754165413751365127512651174106510741db60cb60ba609b608b60b760b750b650a650d740b740b640a640764065403b603a6036502b602a602b502a501b501a500a5006500a520a5306420643 [] [(6, 0, 21), (0, 8, 21)] [(31, 0, 0, 33, 0, 0)] (.R 36 0x4480003260003e0000488b00467f003467004c90004a8c003668002644002046004e98004e9400386c00203c001e3000509f003c82003a7300284f000a1a00083200448400445c00162400142000122000121c000e18000a0c003a08005004000804004000003c00002800 31 0 0 33 0 0 (.LM 38 0x2e54173055172255003054002a440022340014360014180a00190014000a1001001000082e01002e20174421221221004424220e2500441c22422521162522001d00422c000e0017264521002d2240010b0c01070c01001618001c2f002438002e4c002c48002e0000305c003058004200 21)) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R8_pos3 : ckA 12 1025 2 9 8 31 0x74316431b940a94098407940694095408540b520952085207520652084207420642054208320532043201840154018301430083004300832083304220423 [] [(29, 3, 0), (3, 30, 0)] [] (.LM 72 0x2c18161619161019002c2c002c2016182d162221002c44002c30161a45161c35161c31002c38162439002c48161c49161e39002c3c001018162e3d17203d162e21171221081a19002e40002e24001a1817284116263d172825142025111a210d16190d141900305c001618003263003464001c30001a2c001a2800366800284000263c00203c002438002238001e38002234001c34002030001a2800181c00141800386f002a53002a4f002a4b002a47000a1e00081a002e58002e50002c4c00182c002024001a20001220000a0c003808000804002a00 6) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R8_pos1 : ckA 13 2177 2 10 8 39 0xc4317431643154316421542153214321154115311431152104310521ca40ba40a9408a406a40a540a530c520b520a520c420a42094205420c3209320432019301430093004300932093304220423 [] [(36, 3, 0), (3, 37, 0)] [(26, 0, 0, 28, 0, 0), (3, 16, 30, 3, 17, 30)] (.R 53 0x404c00284c00340000386b002a53003e70003c70002c54002034001e30001c28001e24001c0000163a001636001632001026004a8800448400468000428000467c003c7400406c003a6c002e5800182400162000121c001018004c97004c8f00326e00305f00224300223f000a1e00081a00488c00488800404800263c001a30002228004a0c00480c00120c000a0c003008004c04000804003200002200 26 0 0 28 0 0 (.R 37 0x1b3a2910400d004040003a28201a411d1c29003a3800403400400c1d3c39201835201e3120420d00403c003c3800420c20123d1e003920263521440d00263400402400440c003c00094681034681131835131e31202425230625224a0d23480d22480d1e3801002424002648003800 3 16 30 3 17 30 (.L 9 0x23360d00466c00360c23146d2306291b140d00140c0a220d003628 3 35))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R8_pos2 : ckA 13 2113 2 10 8 39 0xc4318431743154317421542153214321154115311431152104310521ca40ba40a9408a406a40a540a530c520b520a520c420a42094205420c3209320432019301430093004300932093304220423 [] [(36, 3, 0), (3, 37, 0)] [(26, 0, 0, 28, 0, 0), (3, 16, 30, 3, 17, 30)] (.R 54 0x404c00284c00340000386b002a53004a88003e70003c70002c54002034001e30001c28001e24001c0000428a00163a00163600163200102600468000428000467c003c7400406c003a6c002e5800182400162000121c001018004c97004c8f00326e00305f00224300223f000a1e00081a00488c00488800448400404800263c001a30002228004a0c00480c00120c000a0c003008004c04000804003200002200 26 0 0 28 0 0 (.R 37 0x1b3a2910400d004040003a28201a411d1c29003a3800403400400c1d3c39201835201e3120420d00403c003c3800420c20123d1e003920263521440d00263400402400440c003c00094681034681131835131e31202425230625224a0d23480d22480d1e3801002424002648003800 3 16 30 3 17 30 (.L 9 0x23360d00466c00360c23146d2306291b140d00140c0a220d003628 3 35))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_R8_pos0 : ckA 14 4417 2 11 8 39 0xd4318431743154317421542153214321154115311431152104310521db40cb40ba409b406b40b540b530d520c520b520d420b420a4205420d320a32043201a3014300a3004300a320a3304220423 [] [(36, 3, 0), (3, 37, 0)] [(26, 0, 0, 28, 0, 0), (3, 16, 33, 3, 17, 33)] (.R 54 0x404c00284c00340000386b002a53004a88003e70003c70002c54002034001e30001c28001e24001c0000428a00163a00163600163200102600468000428000467c003c7400406c003a6c002e5800182400162000121c001018004c97004c8f00326e00305f00224300223f000a1e00081a00488c00488800448400404800263c001a30002228004a0c00480c00120c000a0c003008004c04000804003200002200 26 0 0 28 0 0 (.R 37 0x1b3a2910400d004040003a28201a411d1c29003a3800403400400c1d3c39201835201e3120420d00403c003c3800420c20123d1e003920263521440d00263400402400440c003c00094681034681131835131e31202425230625224a0d23480d22480d1e3801002424002648003800 3 16 33 3 17 33 (.L 9 0x23360d00466c00360c23146d2306291b140d00140c0a220d003628 3 35))) = true := by decide +kernel
private theorem cert_L2_R2_pm2130_BASE : ckA 12 1089 2 9 8 83 0xb831a8319831793178316931683195318531b431a43194318431743164315431b5216521b421a4218421742154217321632153214321194118411541153114311521094108410541053104310521b940a9409840794069409540b830983078306830b530a53095308530b430943084305430b520a520952085206520b4209420842074205420b320932083207320432018401930183014300840083004300832083304220423 [] [] [(45, 0, 0, 51, 0, 0), (0, 8, 15, 0, 5, 15), (2, 24, 32, 2, 25, 35), (0, 59, 15, 0, 58, 15), (63, 3, 32, 64, 3, 35), (3, 64, 0, 3, 63, 0), (3, 69, 0, 3, 68, 0), (3, 24, 27, 3, 25, 27)] (.R 379 0x971c0095180088bc0060bc0086b8005eb8007298006898005c98004e98005c84005c80005c7c006860005c6000685c005c5c006858005c58001e20005e08005c08004a08006a00006800006600005e00005c00005a00006abf0068bb0066b700509f004896009b2c00992800a0f8008ef8008cf4007cf4007cdc007ad80078d40072d00070cc006acc0078c80072c8007ac00052a000488c00728000727c007274006874005c74003a70003e6c00885c00725c00304c002e48002648002c4400244400643c00283c008638006438003038002e34002834002830001a3000840c007c08007800007200003a00002800002600002400002200001e00001c00009f37009d3300830a0078fa0078f600448e00347600347200346e00205200204e00204a00204600163e00163a00163600163200a13c00a13800a12000a11c00a31800a11800a30c00a10c00890c008ef80086f8008cf40088f00086f00082f0007cf00086e40078e40086e00090dc008edc007edc008ed80088d40086d0006ad00078c80072c80068c80088bc0086b80054a4008680004478003c6c008858002e58008648002c48002a40008638003634002c3400243400223400342c00202c008824008820008620001e20001a2000161c008c0c00880c00860c00a54700a54300932300931f00931b00931300930f0062de0058ca0056ab00326300325f00325b003257000a2200081e00a34000a13c00a138009b2c00992800a12000a31c00a11c00971c00a31800a118009518008d1400a30c00a10c00890c0085000090fc008ef8008cf80086f8008cf4008af4007cf40088f00086f00082f0007cf0007aec0088e80086e40078e40074e400a0dc0090dc008edc007edc007cdc008ed8008cd8007cd8007ad8006ed80088d40078d40086d00072d0006ad00070cc006acc0078c80072c80068c8007cc0007ac00076c00088bc0060bc0086b80074b8005eb80054a40052a0007298006898005c98004e9800488c005c84004a84008680007280005c8000727c005c7c004c7c00407c004478007274006874005c74004274004c70003a70003e6c003c6c004a64004264006860006460005c6000406000865c00725c00685c00645c005c5c004c5c003e5c00305c008658006858005c58002e58003a50003250004c4c00384c00304c002e4c003a48003648002e48002c48002648003a44002c44002444002a4000643c00283c008638006438003038002638003634002e34002c34002834002434002234001c34002830002230001a3000202c002828002428008824002e24002624001c24008820008620002c20001e20001a2000142000122000161c002818002418001018001a14001014000c1400a40c00a20c00a00c00900c008e0c008c0c00880c00860c00100c000c0c000a0c008c08007c08006e08006208006008005e08005c08005608004a08009204008404008004000804008600007800007200006a00006800006600006400005e00005c00005a00005800004200003e00003a00003200003000002e00002c00002800002600002400002200001e00001c00000400 45 0 0 51 0 0 (.R 131 0x51a11d215d11205d0d508ef94378f9458cf5467aed4472e94486e54478e5506cdd508ed9507cd9477cd94486d1446ad10e00c90800c93b7ac14486b9445eb9024a8539007d2e007d448675435c750d38750c3875024a653400612e006139005d34005d2e005d442e59432e593400592e005926244d262e491f2e493900493400492e00491d00493400452e00451d004532003d323039203039393e352e3e35203e351f2e351d28351d28311c1a31141a31141029182625181c25171025182e21321e21141e21171a21161a21141a21440621430621140a19080a19141a1547a00d40840d467c093e6e09215c093566013c6401396401305e01025e01025c011330010e3001122e01112c011124010a2401062401081e01007ac0002e24002624002e20002620006000006cc300a2dc0090dc007edc007cdc007cd8007ad8007cc0007ac000885c00865c003e5c00384c003e34003834007c08003e00008ef8008cf8008cf4008cec008edc008cd8004c7c004c70004c6c004c5c004c4c004c48008c08005e08006600 0 8 15 0 5 15 (.R 171 0x888e90e86e5442661391e5144304d443025343025185c09008860006860005c6000884c00723c008638008820135d11085d110e5d0d0e00c90826b9445c613426612e266139643d3926392e26390026393a2c21135c0100745800724c00684c005c4c00643c082ee9082ce93a5c5d3a5c59442e4d392e4d342e4d2e2e4d39244d34244d2e244d392e49342e492e2e4932683d442e25342e25341025342e212e2e21442c21342c212e2c2100885c00725c00685c005c5c008858006858005c5800884c00683c17871116871113871108871144245d39245d34245d2e245d4424593424592e24594422593422592e2259432e4d43244d445c49432e49445c4534283d432e2108140100865c008658006850008648007248006848005c48006844005c440014001788e91688e90900c943245d432459346a51443a49433a49393a49343a492e3a49443a45343a452e3a454340393940392e40393230250930010a28010088e8006a50003a48003a44007238005c38004038002828006424003024002e24002c200012004472e9444275350051394c4d344c4d2e4c4d1d1a491d1a451d1845391a392e1a39201a39393e352e3e35203e35141029321025181025171025001025322e21182e21162e21194209082e01008cec0088e40088d00088b8008884008674004c4c003e34003a34003a30002e20002820004208006a00000a00 2 24 32 2 25 35 (.R 38 0xa2f800a0f80076005186f95086f90386f94412613b8c013b60010086f8008824008c000060000969114300f9467c01307c013e7801006824007c000078000964d1321c253e78013c2801007850006438008c00007c000005190004f90e72c93c7251023201007250007238007420003208 0 59 15 0 58 15 (.R 43 0x516f1d036f1d517b19037b19036efd508cf551a0dd51a0d9516ed9506ed9036ed937a20d48a00d37a00d2e000d06100105100103100100a12000a11800a2f400a0f400a2dc00a0dc007a0c006e0c001000506f21517d19507d19037d1951a0f951a0f5507cf5037cf551a0dd507cdd037cdd506cdd507cd93ea00d087401007400 63 3 32 64 3 35 (.R 8 0xa31c00a0f400a0d800800c007e0c006c0c005c0c000a00 3 64 0 3 63 0 (.R 38 0x457a0d007a0c3d8c0d008c0c467c0d466c0d007c0c006c0c3da20d3e8e0d368e0d00a2f4008e0c518cf5476e0d00a318006e0c517d19516d19036d191928193ea20d36a20d37900d00a2f800a2d800281800900c518ef951a0f551a0d9518ed91400193da00d36a00d487e0d060a01007e0c 3 69 0 3 68 0 (.R 5 0x185c0d005c0c2e880d18880d00880c 3 24 27 3 25 27 (.LM 11 0x3e6c1f4c6d1f246d004c6c003e48003648002428000c2a000c0c06320d00320c 27))))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R0_pos3 : ckA 12 1025 2 9 9 12 0xb43174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R0_pos1 : ckA 13 2177 2 10 9 12 0xc43174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R0_pos2 : ckA 13 2113 2 10 9 12 0xc43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R0_pos0 : ckA 14 4417 2 11 9 12 0xd43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 28 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e001424001014000c14000a10001604000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R1_pos3 : ckA 12 65 2 9 9 29 0xb940a9409840794069409540a83098307930693095309430b520a520652094205420932043201940193014300940093004300832083304220423 [] [(3, 27, 12), (28, 3, 12)] [] (.L 50 0x1c1205090e0500382400121c0038041c2c25161e250f1a251c0c25091a1d0d181d0c141d1c06191c0605001a24002234002e4400305c003263003464003858002c54002a50001e34001828002652001836003668002648002444001c3000222c00182800162000141c001e3b000a2200081e00386c002c3c00203c001a30001218000c0c000a0c003808000e04000804000604002000 1 28) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R1_pos1 : ckA 13 2113 2 9 9 30 0xc940b940a9409840794069409540a83098307930693095309430c520a520652094205420932043201940193014300940093004300832083304220423 [] [(3, 27, 12), (28, 3, 12)] [] (.L 51 0x1c1205090e0500382400121c0038041c2c25161e250f1a251c0c25091a1d0d181d0c141d1c06191c0605001a24002234002e4400305c003263003464003858002c54002a50001e34001828002652001836003668002648002444001c3000222c00182800162000141c003a73003a6f00203f00203b000a2200081e002c3c001a30001218000c0c000a0c003a08000e04000804000604002000 1 28) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R1_pos2 : ckA 13 1089 2 9 9 38 0xc431b4315431532115310531c940b940a9409840794069409540c930b930a9309830793069309530c430b43094305430c5209420932043201940193014300940093004300832083304220423 [] [(3, 30, 12), (31, 3, 12)] [] (.L 75 0x1e2e19003c18002e18173e191e2019003c40003e180020181e06411f221910041910300d103009003e4400304000221800300c1f0445181a411800351f06191e061911061902061918040d11040d114009033e09000c0c00121b001824001e3000323c003464003e5c00400800300800300000428300366b002c62002c5e00448400386c002c54002a50004044002034002208002652001c46001c42004688003a7000264800243c001e2c001c2800162000141c00488f003c77000a2200081e004a90003e78003c5c003c0c000a0c003e08003008004a04000804004000001a00 6 30) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R1_pos0 : ckA 14 5185 2 9 9 32 0xd940c940b940a9409840794069409540b930a93098307930693095309430d5206520942054209320532043201940193014300940093004300832083304220423 [] [(3, 29, 12), (30, 3, 12)] [] (.L 71 0x1d120d003a2400120c1d2e25092e0d002e24173c251d0e25003c24003a1c1e02251d2e1d171a1d090e05002e34001a1c00121c002e0c003c041710351e0c250d1821170621091c1d0e1a1d0d161d0d141d1e0619173c0d173a0d1e0605001c24002238003044003260003c5c00161c003467002c5e003668002c54002a50001a30001a2c001a2800265200386c002648002444001e3400223000182000141c003e7b003e7300203f000a2200081e003a5c001c34001218003c0c003a0c00100c000c0c000a0c003e08000e04000804000604002000 3 29) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R2_pos3 : ckA 12 1088 2 9 9 22 0xb940a94098407940694095409430b42094205420b32093204320194019301430093004300832083304220423 [] [(5, 0, 15), (0, 7, 15)] [] (.L 30 0xe101d001c20001c1c0e00210e161d0e141d080a01001014001a20001e3400203c00224000244700264800161c00284c001c2c001c28002a5300183a00182400141c00101c001218000e14000c10000a0c002a08000804001c00 7 14) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R2_pos1 : ckA 13 2178 3 10 9 24 0xca50ba50a9508a507a50a650a540c530a5306530c430a43054302a502a4025401a501a400a4005400942094305320533 [] [(5, 0, 18), (0, 6, 18)] [] (.LM 46 0x14180a20190a0019002028002018000c00101229100e19060e0100202400201c000e00101a2510182510001d1018190a1e01070a01000e1400141f001e2800223c002444002648001a2400284f002a50002034002030001e00001c42002c54001e30001c2c001824001620002e5b000a26000822001424001818000e18000a0c002e08000804002000 6) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R2_pos2 : ckA 13 2177 3 10 9 23 0xca50ba50a9508a507a50a650a540c530a5306530c430a43054302a502a4025401a400a4005400942094305320533 [] [(6, 0, 18), (0, 8, 18)] [] (.L 31 0xf1221001e24001e200f00250f18210f1621090c01001218001c2400203800224000244400182000264b00284c001e30001e2c001a3e002a50001a2800162000141c002c57000a22000a1a00081e001220000a0c002c08000804001e00 8 15) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R2_pos0 : ckA 14 4357 4 11 9 25 0xdb60cb60ba609b608b60b760b650d640b6407640d540b54065403b603b5036502b602b501b500b5006500a520a5306420643 [] [(6, 0, 21), (0, 7, 21)] [] (.LM 47 0x161c0b221d0b001d00222c00221c000e0011142d11101d071001002228002220001000111c29111a29110021111a1d0b2001080c0100101800162300202c00244000264800284c001c28002a53002c54002238002234002000001e46002e58002034001e30001a2800182400305f000a2a000a1a000826001628001a1c00101c000a0c003008000804002200 7) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R3_pos3 : ckA 12 65 2 9 9 15 0xb930a93098307930693095309430b520a520932019300930083208330423 [] [(1, 6, 32), (7, 1, 35)] [] (.LM 24 0x1a040d0e050d0c05001a1c000c040d001d060e050d1c01001c00001c34001a3000182c00142e001424001220001014000a10000612001a18000e18000608001c04000e04000e00 1) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R3_pos1 : ckA 13 2113 2 9 9 23 0xc940a940984079406940a5409540c520b520a520a420942054209320432019301430093004300832083304220423 [] [(2, 13, 32), (14, 2, 35)] [] (.L 41 0x111809002230002208111631111a0900222c001a0800180811202d111a2d0d1c090c1c090c1a0900202c00244000264b00284c001c30001a2c00143200142e002a5000162400142000121c001018002c57001e3b001e37000a1e00081a002240002234001c34001a3000182c000a0c002c08001c08000804001e00 2 17) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R3_pos2 : ckA 13 1089 2 9 9 16 0xc930b930a93098307930693095309430c520b520932019300930083208330423 [] [(1, 6, 35), (7, 1, 38)] [] (.LM 26 0x1c040e0e050e0c05001c1c000c040e001d060e050e1e01001e00001a3e001a3a001a3000182c00142e001424001220001014000a10000612001e38001c18000e18000608001e04000e04000e00 1) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R3_pos0 : ckA 14 5185 2 9 9 25 0xd4315431532115310531d930a930b830983079306930d530b53095309430d520c520b5209320193009300832083304220423 [] [(2, 7, 35), (8, 2, 38)] [] (.LM 51 0x18200c26210c04210c2209002630002620002208130e3113042113041d081a09110e09001a20001a08000e080d04211300210d28090d2609071009002808002608002600002a5300244e002046002c5400244000203c001c3e002e58001c2c001628001418000c1400305f00122300081600283400263400223000221c00181c00101c00080c002608001008003004002800001200001000 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R4_pos3 : ckA 12 1088 2 9 9 48 0xb431843164315431842174215421732163215321432115411531143115210941053104310521b940a9409840794069409540b930a93098307930693095309430b42094205420b320932043201940193014300940093004300832083304220423 [] [(30, 0, 0), (0, 34, 0)] [(3, 27, 12, 3, 28, 12), (39, 0, 15, 40, 0, 15)] (.R 90 0x2e54a12d58992d52992d488d2004790f18210f16210f16151b160d2e56091e3e092e58012c4601274401234401203e01001214000c0c00121b001c24002038002e4000305c003e08003e0000467f003263004c8c004a88003464001820002c08002a5a005ca8005aa4005898005894005a9000588c003668002a5000284c001e3000362c001e2c005608005ebb005eb7005eb30052ae0052aa00386f00244e001a3e00142e005cb0005ab0005cac0054a0005298004e9800488c004e88004688004c8400468400407c004478003e7800427400385800244400224000202c001a2800162000122000141c001614001014000c14000e1000160c000a0c004008003808005e04000804003a00001e00 3 27 12 3 28 12 (.R 23 0x1e14000608004e000040000f1215032c09275a01204401005a9c004480001e24002c0c005a002d4c9d223c810f102516380d2d4601005a98004078001e2000380c004600 39 0 15 40 0 15 (.L 14 0x2e0c09005c18000c082e0019060009061e01001e18005c000004000f0a190206192e5001024001005000 2 46))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R4_pos1 : ckA 13 2178 3 10 9 72 0xca41ba41a9418a417a41a641c541a541954175416541953185316531a43184317431643154312a5126512a412641254126311a5116511a41164115410a5106510a41064105410631ca50ba50a9508a507a50a650ca40ba40b940a9408a407a40b640a640c540a5406540c630b6307630c530a5306530c430a43054302a502a4025400a500a4005400942094305320533 [] [(37, 0, 0), (0, 42, 0)] [(3, 34, 15, 3, 35, 15), (0, 8, 18, 0, 5, 18), (55, 0, 18, 56, 0, 18)] (.R 389 0x801012b62f92b5af93f76e13e6cdd3e7ad93e74d93e7ac53e66c54078b53e66b53e7aad3d62ad0800ad2a4ca52a4aa517049d0b049d0b009d2950992904992a00992950953404952e04952904952c00912700910800911704750b04750b007527365d1d365d3c04554000552600452b003926003915003917282d15282d02282d17222d151e2d242221151e21241c21111c210f1c21001c212418210f18210f16210e16212a1e150f161522160d3c6809265009255009254c09174c09154c09144c093f7a013e7a014062013d62013854013754013154012b54012950010250012c4e01294c01024c012b48012a48012c3a010e22010b22010b1c01081c010818010058a400589c005890004e90005874004e74004e2c005418000c0c004e08004e000064b300649f00121b0078d00072c8001c24001c200078080080f00080e40080d00080c40080b000809c00283800282c008008008500005094003c500050080087080066b40062ac0052a0005a98005698005498005098005494005690005490003e78005874004e74004c5c004c4400543c003a2c001820005008004c08003a08006200005600005400005000004c00003a0000890f0066b70062af0060ab0066a300629b00609700407f003876008b100080f0007eec0078d00074cc006cc4006ac0004280004e6c003a6c003868003668003464004c54004c50002e50002a50004838002238001e38004830001e3000442c00222c001e2c007808002a08002a00001c000018000016000074f20074ee003066002656002652001a3e001a3a00143200142e008d14007ef4007cf40080f0007eec007ce8007ae8007ad80074d8007ad40080d0007ccc007ac40066c4006cbc0062bc0080b4007cb4007aac004484003058003c50002c5000203400282c001c2c002628001a2800802000182000162000141c008014008f1b0083030082ff0082fb0082f70052d20048be00468b002447002443000a2200081e008d14008b10008708008500007ef4007cf40080f0007ef0007eec007ce8007ae80080e40076e0007cdc007ad80074d8006ed80080d00078d0007ccc0074cc0072c8007ac4006cc40066c4006ac0006cbc0062bc0080b80080b4007cb40078b40066b40080b0005cb0007aac0062ac005aac0070a8006ea80062a8005ca80056a80080a40068a4005ca40058a40054a40052a000809c00589c005a98005698005498005298005098005494005294005094004c94005690005490004e90004c90004484004280003e78005874004e74004674004e6c003a6c003868003668003464004e5c004c5c003a5c00365c003058004c54004c50003c50002e50002c50002a50004c44004844002e4400543c002a3c004838002a38002838002238001e38002034004830001e3000282c00222c001e2c001c2c001a28001c24008020001c2000182000162000141c005418008014001614001014000c14008e0c00160c000c0c000a0c008008007808006808005c08005208005008004e08004c08004a08004608003a08008204000804007a00006200005600005400005000004c00004a00004800003a00002a00002400002200001e00001c00001800001600000400 3 34 15 3 35 15 (.R 0 0x0 0 8 18 0 5 18 (.R 74 0x4c38005418006814005a14005614000608006e00005c000052000500d1054cb5054cad262a39402a21262a21151c21021c212a0a19033a090e2a09377c012e58013454012e5401295401007cdc0068a8005ca80054a4002a38005414004c14003a0c007c000058003e6cdd0500b10500ad344aa92e4aa90500a92a4aa505009d0554993452952e5295407855151639272e2d1d2e2d151e212b1c211d460d3e56012c5201294c01007cd8007cac005498005298006894005c94005294005890004e90007854005638002e2c002a2c001e2000541400460c005600000a00 55 0 18 56 0 18 (.L 69 0x400a01008014000a00405815400415404e094010094000090510010080b000809c008020005814001008000a080080000010000801010501014000b140009d0216212c4e152716150216150b3a09407801084c01004e2c003a2c004c20004e14007800055b0108489927062d1d062d2622212c06152706152c4e0d1d4e0d0800090500093c7e013c0401004c44004820005a1400580c004e0c007e000004000569010556b50348b103489d085691035491261c45261c212b0a212a0c0d27040d3f7001405c01405201025201007000 0 64)))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R4_pos2 : ckA 13 2177 3 10 9 71 0xca41ba41a9418a417a41a641c541a541954175416541953185316531a43184317431643154312a51295126512a41264125412631154116310a51095106510a4106410631ca50ba50a9508a507a50c650a650ca40ba40c940a9408a407a40c640a640c540a5406540c630b6307630c530a5306530c430a43054302a502a4025400a500a4005400942094305320533 [] [(44, 0, 0), (0, 46, 0)] [(3, 35, 15, 3, 36, 15), (0, 8, 18, 0, 5, 18), (54, 0, 18, 55, 0, 18), (2, 17, 35, 2, 18, 38)] (.R 306 0x1f5105417eed1f50ed3e74dd3d6ad93d78d53d72d53d78bd3d62bd4152a9417ea53f76a53b52a12a50992a04992a2e7d27365d2a045d27045d26004526003915003915282d151e2d001c2141021523160d417e093b6609265009174c09173a09123a090506053e78013d78013c5e01375c01365c012f5c01395a012f56012e56012a50010250012a4c01024c010e2201081c010818010052a000829c000c0c004e08004e00000c000064a700609f00121b0076cc0076c80070c00076a4001c24001c20007608007eec007ee000283800282c007e080082fc0082e40082a0003c50005008008204008504005eac005cac0054a00052a000509800507c004078004e6c004c5c003a48004c44001820005008004c08003a08005e00005c00005000004c0000870b0062a3005e9b00428300387600346e00890c007eec007ce80076cc0072c40072bc006abc0068b80072b4004484003868003464004c54002a50002238001e3000462c001e2c007608007200002a00001c000018000072ee0072ea003066002656002652001a3e001a3a00143200142e008b10007cf0007af0007eec007ce8007ae40078e40076e40078d40072d40078d0007ac40078bc0072bc0062bc0072b4006ab4005eb4007ea4004688003058003c50002c5000203400282c001c2c002628001a2800182000162000141c008d170080ff0080fb0080f70080f30054ce004ab6004aae00488f002447002443000a2200081e008b1000890c0085040082fc007cf0007af0007eec007cec007ce8007ae40078e40076e4007ee00074dc007ad80078d40072d4006cd40076cc0076c8007ac40072c40070c00078bc0072bc006abc0062bc006eb8006cb80068b8005eb80072b4006ab4005eb4005eac005cac0082a8007ea40076a40054a40076a00054a00052a000829c00549c00549800509800468800448400767c00547c00507c004078004874004e6c003868003464004e5c004c5c003e5c003a5c00365c003058004c54003c50002c50002a50003e48003a48002e48004c44002a3c002a38002838002238002034001e3000282c001e2c001c2c001a28001c24001c2000182000162000141c008214000c14008c0c00160c000c0c000a0c008208007e08007608006608005408005208005008004e08004c08004808003e08003a08003608008204008004000a04000804000604007800007200005e00005c00005a00005600005000004c00004a00002e00002a00002400002200001e00001c00001800000400 3 35 15 3 36 15 (.R 0 0x0 0 8 18 0 5 18 (.R 34 0x545c004c38000608006c002a4e5d262a39033a09367a01007ad8004e5c002a38003a0c003e08007a003d6ad93b047d2a047d2a045d27045d1516391d480d1f2e09122e093d5e01395e012a4c01007ad4007abc005498002a2c00480c002e08005e00000a00 54 0 18 55 0 18 (.R 12 0x3b0049114c093b7c0100547c004c44000c08007c002a2e7d261c450206193e6e01006e00 2 17 35 2 18 38 (.LM 57 0xc00060a01060401000c08000a00020a19000a19058209414e0905820100829c00821405010541009d4154010082a80082080082004150a9413ea94176a141767d415009413e094172010082a00076a000827c00767c0072004100a94100a13b00a141009d41247d3b247d4100494100090500094176013976010082480076480082000076000054000004000077050004ed0004a94176493b04493b0049022401007648002408007600 0))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R4_pos0 : ckA 14 4357 4 11 9 74 0xdb51cb51ba519b518b51b751d651b651a65186517651a64196417641b54195418541754165413b613a6137613b51375136513741276127512651165117410b610a6107610b5107510741db60cb60ba609b608b60d760b760db50cb50da50ba509b508b50d750b750d650b6507650d740c7408740d640b6407640d540b54065403b603b5036500b600b5006500a520a5306420643 [] [(44, 0, 0), (0, 45, 0)] [(3, 35, 18, 3, 36, 18), (0, 8, 21, 0, 5, 21), (57, 0, 21, 58, 0, 21), (2, 17, 38, 2, 18, 41)] (.R 330 0x1f51112e65012e5f014484f91f50f9417ae94070e5407ee14078e1407ec94068c94068bd407eb93f64b93c64b94452a94484a5427ca53e52a12a50992a04992a2e7d27365d2a045d27045d26004526003915003915282d151e2d001c2144021523160d4484093e6c09265009174c09173a09123a09050605417e01407e013f64013c60013a5a01395a01325a012e5a012e56012d56012a50010250012a4c01024c010e2201081c010818010052a000889c000c0c004e08004e00000c00006aa700669f00121b007cd8007cd40076cc007ca4001c24001c20007c080084f80084ec00283800282c0084080089080088f00088a0003c50005008008804008b100068bc0064b8005cac005aac0054a00052a000509800507c004078004e6c004c5c003a48004c44001820005008004c08003a08006400005c00005a00005000004c00008d170068bf0064bb0062b70068a300649b00428300387600346e008f180084f80082f4007cd80078d00078c80070c8006ec40078c00078b8004484003868003464004c54002a50002238001e3000462c001e2c007c08007800002a00001c000018000078fa0078f6003066002656002652001a3e001a3a00143200142e00911c0082fc0080fc0084f80082f40080f0007ef0007cf0007ee00078e0007edc0080d0007ec80078c80068c80078c00070c00064c00080bc007eb80084a4004688003058003c50002c5000203400282c001c2c002628001a2800182000162000141c00932300870b0087070087030086ff0054da004ac2004aae00488f002447002443000a2200081e00911c008f18008b100089080082fc0080fc0084f80082f80082f40080f0007ef0007cf00084ec007ae80080e4007ee00078e00072e0007cd8007cd40080d00078d00076cc007ec80078c80070c80068c8006ec40078c00070c00064c00080bc0068bc007eb80078b80064b8005eb80074b40072b40064b4005cb4005cac005aac0088a80084a4007ca40054a4007ca00054a00052a000889c00549c005498005098004688004484007c7c00547c00507c004078004874004e6c003868003464004e5c004c5c003e5c003a5c00365c003058004c54003c50002c50002a50003e48003a48002e48004c44002a3c002a38002838002238002034001e3000282c001e2c001c2c001a28001c24001c2000182000162000141c008814000c1400920c00160c000c0c000a0c008808008408007c08006c08005408005208005008004e08004c08004808003e08003a08003608008804008604000a04000804000604007e00007800006400006000005c00005a00005600005000004c00004a00002e00002a00002400002200001e00001c00001800000400 3 35 18 3 36 18 (.R 0 0x0 0 8 21 0 5 21 (.R 34 0x545c004c380006080072002a4e5d262a39033a093980010080e4004e5c002a38003a0c003e080080004070e53e047d2a047d2a045d27045d1516391d480d1f2e09122e09405c013c5c012a4c010080e00080b8005498002a2c00480c002e08005c00000a00 57 0 21 58 0 21 (.R 12 0x3e0049114c093e820100547c004c44000c080082002a2e7d261c45020619417401007400 2 17 38 2 18 41 (.LM 57 0xc00060a01060401000c08000a00020a19000a19058809444e0905880100889c00881405011144009d4454010088a80088080088004450a9443ea9447ca1447c7d445009443e094478010088a0007ca000887c007c7c0078004400a94400a13e00a144009d44247d3e247d440049440009050009447c013c7c01008848007c48008800007c00005400000400007d110004f90004a9447c493e04493e0049022401007c48002408007c00 0))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R5_pos3 : ckA 12 65 2 9 9 9 0xb520a520a320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 14 0x80c09001008000c08080e09060e09001018000a1a000a1000061200101c000e18000e08000604001000 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R5_pos1 : ckA 13 2113 2 9 9 10 0xc520b520a520a320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 15 0x80c09001008000c08080e09060e09001018000a1a000a1000122300061200101c000e18000e08000604001200 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R5_pos2 : ckA 13 1089 2 9 9 9 0xc520b520b320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 14 0x80c09001008000c08080e09060e09001018000a1a000a1000061200101c000e18000e08000604001000 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R5_pos0 : ckA 14 5185 2 9 9 10 0xd520c520b520b320432014300430083204220423 [] [(2, 7, 27), (8, 2, 27)] [] (.L 15 0x80c09001008000c08080e09060e09001018000a1a000a1000122300061200101c000e18000e08000604001200 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R6_pos3 : ckA 12 1025 2 9 9 30 0x74216421b940a94098407940694095409430b52095208520752065209420842074206420542093205320432019301430093004300832083304220423 [] [(28, 3, 0), (3, 29, 0)] [] (.LM 65 0x2c3016223116163116202d002c44002c40161845161641161a31002c34002c2c162435160c2d002c48002c18161a49161c35162a19002c38002a18162639161e39161e2d1516191514190a12190b1019002a28002c54002c3c002e5800121800305f003260001624001620003464002638002434001c34002230001a3000202c00182c002a28001e2800162000141c00101800366b00284f00284b002847002843000a1e00081a002c4c001e38002a2c001e2c001424000a0c003608000804002800 12) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R6_pos1 : ckA 13 2177 2 10 9 40 0xc43174315431742164215421532115311521054105310521ca40ba40a9408a406a40a540c430a43094305430c520b520c420a4205420c320a32043201a401a3014300a400a3004300932093304220423 [] [(35, 3, 0), (3, 36, 0)] [(0, 8, 15, 0, 5, 15), (3, 16, 30, 3, 17, 30)] (.R 82 0x132a99264a55253a5523164d1d003915282d13282d151e2d23062d151e210f1621151e150f161526480d132801091c01081801000c0c00121b001c24001c2000283800282c002800002c50004a74002e58001820003a0000407700305f004280003260002038001e30001e2c001e00001c0000244e001a3e001a3a004c8c004688004a8400448400427c00346400282c001c2c002428001a2800162000141c004e9b004e9700387e00366b002243000a2200081e004c94004c90004678003c74003a54002a50002a4c00284c002a3c00223c001220001614000c1400460c00160c000a0c003608004e04000804003800002200001800 0 8 15 0 5 15 (.R 28 0x150619153a0d103a0d003a40002a24003a0c1d1c411510251d3c0d1d000d032601003a38002a20003c0c00260c1d2a39151c21134c0d1e460d004c4c002a3800460c134699151639234c0d00464c002a2c004c0c 3 16 30 3 17 30 (.L 12 0x90a01001214000a00092a15000c15061e01001e18002a140f0619150c150f220d002a18 0 9))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R6_pos2 : ckA 13 2113 2 10 9 40 0xc43184315431842174215421532115311521054105310521ca40ba40a9408a406a40a540c430a43094305430c520b520c420a4205420c320a32043201a401a3014300a400a3004300932093304220423 [] [(35, 3, 0), (3, 36, 0)] [(0, 8, 15, 0, 5, 15), (3, 16, 30, 3, 17, 30)] (.R 82 0x132a99264a55253a5523164d1d003915282d13282d151e2d23062d151e210f1621151e150f161526480d132801091c01081801000c0c00121b001c24001c2000283800282c002800002c50004a74002e58001820003a0000407700305f004c8c004280003260002038001e30001e2c001e00001c0000448e00244e001a3e001a3a004a8400448400427c00346400282c001c2c002428001a2800162000141c004e9b004e9700387e00366b002243000a2200081e004c94004c90004678003c74003a54002a50002a4c00284c002a3c00223c001220001614000c1400460c00160c000a0c003608004e04000804003800002200001800 0 8 15 0 5 15 (.R 28 0x150619153a0d103a0d003a40002a24003a0c1d1c411510251d3c0d1d000d032601003a38002a20003c0c00260c1d2a39151c21134c0d1e460d004c4c002a3800460c134699151639234c0d00464c002a2c004c0c 3 16 30 3 17 30 (.L 12 0x90a01001214000a00092a15000c15061e01001e18002a140f0619150c150f220d002a18 0 9))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_R6_pos0 : ckA 14 4417 2 11 9 40 0xd43184315431842174215421532115311521054105310521db40cb40ba409b406b40b540d430b430a4305430d520c520d420b4205420d320b32043201b401b3014300b400b3004300a320a3304220423 [] [(35, 3, 0), (3, 36, 0)] [(0, 8, 15, 0, 5, 15), (3, 16, 33, 3, 17, 33)] (.R 82 0x132a99264a55253a5523164d1d003915282d13282d151e2d23062d151e210f1621151e150f161526480d132801091c01081801000c0c00121b001c24001c2000283800282c002800002c50004a74002e58001820003a0000407700305f004c8c004280003260002038001e30001e2c001e00001c0000448e00244e001a3e001a3a004a8400448400427c00346400282c001c2c002428001a2800162000141c004e9b004e9700387e00366b002243000a2200081e004c94004c90004678003c74003a54002a50002a4c00284c002a3c00223c001220001614000c1400460c00160c000a0c003608004e04000804003800002200001800 0 8 15 0 5 15 (.R 28 0x150619153a0d103a0d003a40002a24003a0c1d1c411510251d3c0d1d000d032601003a38002a20003c0c00260c1d2a39151c21134c0d1e460d004c4c002a3800460c134699151639234c0d00464c002a2c004c0c 3 16 33 3 17 33 (.L 12 0x90a01001214000a00092a15000c15061e01001e18002a140f0619150c150f220d002a18 0 9))) = true := by decide +kernel
private theorem cert_L2_R2_pm2132_BASE : ckA 12 1089 2 9 9 67 0xb931a9319831793169319531b431943184316431543184217421642154217321632153214321194118411541153114311521094108410541053104310521b940a9409840794069409540b930a930983079306930b530a5309530b43094305430b520a5206520b42094205420b320932043201940193014300940093004300832083304220423 [] [] [(37, 0, 0, 43, 0, 0), (3, 34, 12, 3, 35, 12), (0, 8, 15, 0, 5, 15), (2, 17, 32, 2, 18, 35), (0, 51, 15, 0, 50, 15), (18, 3, 27, 17, 3, 27), (3, 54, 0, 3, 53, 0)] (.R 274 0x7cf400729c00509c007098004e98004e78004c78003e78004c60004c5c003a48004c44001820004e08004c08003a08005a00005600004e00004c00004a00007efb005a9f00589b00569700407f0038760080fc0076dc0074d8006ed8006ebc0068b40062b00060ac005aac0068a80062a8006ca000428000386c003668006454004c54006450004c50002e50002a50007244002844002238001e38005430001e3000722c00702c00442c00222c001e2c001e0c006e08006800002a00002800001e00001c000018000068de0068da00326a002656002652001a3e001a3a00143200142e0083000082ec0082e00072e00076dc0070dc0074d80070d80072d00070d0006ed0006cd0006ad00070c40068c40070c00076bc005ab00068a80062a80058a800729c00709800448400705c003258007050003c50002c5000703800203400722c00702c00282c001c2c002628001a2800722000702000182000162000141c00740c00720c00700c0085070078ef0078eb0078e70078e30052be0048aa00468b002447002443000a2200081e0083000080fc007cf40082ec007aec0076e80082e00072e00076dc0074dc0070dc0074d80070d8006ed80072d40072d00070d0006ed0006cd0006ad0006ccc0072c80070c40068c40064c40076bc006ebc006eb80068b40062b0005ab00060ac005aac0068a80062a80058a8006ea0006ca00066a000729c00509c007098004e98004484004280004e78004c78003e7800467400386c003668004c60003a6000705c00645c004c5c003c5c003258006454004c54003054006450004c50003c50002e50002c50002a50003a48003048007044004c44002e44002844002a3c00243c002a38002838002238001e38002034005430001e3000722c00702c00282c00222c001e2c001c2c001a28001c24007220007020001c2000182000162000141c001e18001018001614001014000c1400840c00820c00740c00720c00700c001c0c00160c00100c000c0c000a0c007608007408006e08005e08005208005008004e08004c08004608003a08007804000804007000006800005a00005600005400004e00004c00004a00004800003000002a00002800002400002200001e00001c00001800000400 37 0 0 43 0 0 (.R 92 0x184ce5174ce5142ae5174ce13a76dd3868dd3868d93a6ccd3962c93970c53968c5366ea1336ca1397099394e991e285d39225d397055384c55394e51384c51273c51263c51380051270051260051381c452600452600391500392a003132282d17282d15282d17222d151e2d151e21111c210f1c21001c210f18211116210f16210e16210f0a19080a190f1615111c0d22160d11160d0e100d3a76093a6e09375e09184c09183a09123a092d5601345401284e01024e01024c011422010e2201081c01081801006ca0000c0c005000000c00005ca300121b0082bc006ebc006eb8006ea0001c24001c20001c0c006e080076dc0076bc00703800283800282c007608002800007aec003c5c003c50004e08005600 3 34 12 3 35 12 (.R 0 0x0 0 8 15 0 5 15 (.R 80 0x872c93910452a5831322221114c09007244006444004c440058300072201170e50870e5391c45321c45261c453216452c1e31382221391c21381c21321c2100704400583c007238007038006438004c3800642c0006081172c90e72c90b72c9381c453916453816452c5a3d392a39382a39322a39262a39391639381639392a21382a21322a21151c21033a090072c8005a3c002a3800722c00702c003a0c3962c93930552d003d151639392e2d382e2d322e2d39282d38282d151e211d460d1230090072c400729800726000725c003c5c007054007250007050002e2c002a2c001e2000460c003008005a00000a00 2 17 32 2 18 35 (.R 41 0x82bc006c00006600416eed4170dd0370dd4170bd386ebd3674013374013650013350010070dc0074000050003800dd3a6e01286e01376801366801006e00006c00006800376801366801341e0100683c34623d00623c31183d006230007400006e000004000004e90004dd315431022401005430006420002408 0 51 15 0 50 15 (.R 28 0x121e0d0f0c0d0f000d030009030c01001e18000c00036ee90f001937820d060a010082dc004c0c000a00036ce94176dd0370d926000d0610010510010310010082ec0070d8001000415eed3800d9086401006400 18 3 27 17 3 27 (.R 15 0x720c006c0c36740d394c0d00740c004c0c39220d26220d3a040d36000d26000d03220100220c000608000600 3 54 0 3 53 0 (.L 2 0x396a0d006a0c 3 57)))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm2032_BASE : ckA 12 1089 2 9 5 25 0xb931a9319831793169319531a4319431843195216521b421a421842154219321532119411521094105210832083304220423 [] [] [] (.M 0 0x0 17 1 (.L 33 0x131e2d00262c001e2c13222d13202d0f0e2d0f181d00264000222c00202c00161c00181c00223000264400284c002a53002c54001e30001c3e00142e002e58001c2800142000101800305f001a33000a1e00081a00263c00300c000a08001a04000800 11 19) (.L 24 0x122225002424002224120e25110e2512181d11181d00243000223000181c00161c00142e00142000121c001018001a33000a1e00081a00244400222c002224000a08001a04000800 9 18)) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L2_R2_pm2130 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 1 3 0 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 8 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k → Wc n (b p₂) true (a) (a + 2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k → Wc n (b p₂) true (a + 1) (e) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d x p₁) (2 * k + 2) = true → Zo (2 * n - 1) (d x p₂) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev x p₂ hne2.symm) (bd x p₂ hne2.symm) (bd p₂ x hne2)]
      cases h : Zo (2 * n - 1) (d x p₂) (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 4) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 4) (v := 10) (k := 2) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 5) (v := 11) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 5) (v := 11) (k := 2) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k₁ → Wc n (b p₂) true (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d x p₁) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d x p₂) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift_qp (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k → Wc n (b p₂) false (a) (a + 3) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * k + 2) = true → Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R3_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R3_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R3_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR3 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k₁ → Wc n (b p₂) false (a) (a + 3) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d x' p₂) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (a + 2) k → Wc n (b p₂) true (a + 1) (a + 2) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (0) = true → Zo (2 * n - 1) (d p₂ x) (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R4_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R4_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 5) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 10) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 10) (k := 2) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R4_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 5) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 10) (k := 2) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R4_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 5) (v := 6) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 6) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 11) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 5) (v := 11) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (k) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 11) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 5) (v := 11) (k := 2) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (k + 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 11) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 5) (v := 11) (k := 3) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 4) (v := 5) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR4 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (a + 2) k₁ → Wc n (b p₂) true (a + 1) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ x) (0) = true → Zo (2 * n - 1) (d p₂ x) (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k → Wc n (b p₂) false (a) (a + 3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (e - 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R5_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R5_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R5_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R5_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR5 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k₁ → Wc n (b p₂) false (a) (a + 3) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR6_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k → Wc n (b p₂) true (a) (a + 2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R6_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R6_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR1 (e + 2) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R6_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R6_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR1 (k + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 13) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  have hR6 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR6_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR7_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R7_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R7_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have w_hc3 := hc_std (s := true) (u := 4) (v := 5) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_x (by decide) hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc2 e_hc4; exact hR4 (0) (1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R7_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R7_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := true) (u := 5) (v := 6) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have w_hc3 := hc_std (s := true) (u := 5) (v := 6) (k := 2) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_x (by decide) hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc2 e_hc4; exact hR4 (0) (k + 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR7 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR7_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR8_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (a + 2) k → Wc n (b p₂) true (a + 1) (a + 2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2130_R8_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R8_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R8_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_R8_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR8 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (a + 2) k₁ → Wc n (b p₂) true (a + 1) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR8_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R2_pm2130_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR7 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR6 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 3) (v := 4) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_R2_pm2132 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 1 3 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 9 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 2) (e) k → Wc n (b p₂) false (a + 2) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 2) (e) k₁ → Wc n (b p₂) false (a + 2) (e) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 5) (v := 11) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k → Wc n (b p₂) false (a) (a + 3) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * k + 2) = true → Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R3_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R3_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R3_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR3 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k₁ → Wc n (b p₂) false (a) (a + 3) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d x' p₂) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (a + 2) k → Wc n (b p₂) true (a + 1) (a + 2) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (0) = true → Zo (2 * n - 1) (d p₂ x) (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R4_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R4_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 5) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 5) (v := 10) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R4_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 5) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 5) (v := 10) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 6) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 6) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R4_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 5) (v := 6) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 6) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 6) (v := 11) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 6) (v := 11) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 11) (k := 3) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 4) (v := 5) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 4) (v := 5) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 7) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 7) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR4 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (a + 2) k₁ → Wc n (b p₂) true (a + 1) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ x) (0) = true → Zo (2 * n - 1) (d p₂ x) (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k → Wc n (b p₂) false (a) (a + 3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (e - 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R5_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R5_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R5_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R5_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR5 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 3) k₁ → Wc n (b p₂) false (a) (a + 3) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR6_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k → Wc n (b p₂) true (a) (a + 2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2132_R6_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R6_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R6_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_R6_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR6 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR6_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R2_pm2132_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 3) (v := 4) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 5) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_R2_pm2032 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 0 3 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 5 a e (b x) (b y) (b x') (b y') := hpm
  have Yb := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm2032_BASE
set_option maxHeartbeats 2400000 in
private lemma solve_H2 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hbit : b x' (2 * e + 1) = b x' (2 * e)) (hbit2 : b x (2 * a + 3) ≠ b x (2 * a + 2)) : False := by
  have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b x) (2 * a + 2); have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have my_lt : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b y) (2 * a + 2); have := lt_lt (b y) (2 * (a + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b x') (2 * (a + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b y') (2 * (a + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hlt_e : lt (b x') (2 * (e - 1) + 2) = 1 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega, hbit]
    cases b x' (2 * e) <;> rfl
  have hlt_a : lt (b x) (2 * a + 2) = 0 := by
    unfold lt; rw [show 2 * a + 2 + 1 = 2 * a + 3 by omega]
    cases h1 : b x (2 * a + 3) <;> cases h2 : b x (2 * a + 2) <;> simp only [h1, h2] at hbit2 ⊢ <;> first | exact absurd rfl hbit2 | rfl
  have hm2 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨ lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_c2_13
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 0 = true := by decide
    have heq8 : ei (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm2_3 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by omega
  have hm3 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 0 ∨ lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_3_c3_02
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 4 ≠ 2 ∧ b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 0 = false := by decide
      have heq8 : ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 1 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_3_c0_12
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 0) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 0) 4 = 2 ∧ b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne mx_lt; generalize lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm0_2 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 2 := by have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have hm1 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 0 ∨ lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 1 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_32_c1_01
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb52165215421532115210521b52065205420532015300530083304220423 2) 1 = true ∧ ei (cd 0xb52165215421532115210521b52065205420532015300530083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb52165215421532115210521b52065205420532015300530083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb52165215421532115210521b52065205420532015300530083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb52165215421532115210521b52065205420532015300530083304220423 0) 1 = true ∧ ei (cd 0xb52165215421532115210521b52065205420532015300530083304220423 0) 4 = 2 ∧ b1 (cd 0xb52165215421532115210521b52065205420532015300530083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm0_2]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb52165215421532115210521b52065205420532015300530083304220423 1) 1 = true ∧ ei (cd 0xb52165215421532115210521b52065205420532015300530083304220423 1) 4 = 2 ∧ b1 (cd 0xb52165215421532115210521b52065205420532015300530083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my_lt; generalize lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  rcases hm1 with hm1_0 | hm1_1
  · have hm3_2 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_320_c3_2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 2) 1 = true ∧ ei (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 2) 0 = true := by decide
        have heq8 : ei (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 2) 8 = 9 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 0) 1 = true ∧ ei (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 0) 4 = 2 ∧ b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 1) 1 = true ∧ ei (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 1) 4 = 2 ∧ b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1_0]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 3) 1 = true ∧ ei (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 3) 4 ≠ 2 ∧ b1 (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 3) 0 = false := by decide
        have heq8 : ei (cd 0xb8319831793178316931683195318531a43194318431b421a42184215421932153211941152109410521b940a9409840794069409540953094308430b520952094208420542043201940184014200940084004200832083304220423 3) 8 = 9 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact branch_L2_R2_pm2032 hn d b bd rev tri anti isl fit ha2 hce hr2 full hxy hxy' ⟨hm0_2, hm1_0, hm2_3, hm3_2⟩
  · rcases hm3 with hm3_0 | hm3_2
    · exact branch_L2_R2_pm2130 hn d b bd rev tri anti isl fit ha2 hce hr2 full hxy hxy' ⟨hm0_2, hm1_1, hm2_3, hm3_0⟩
    · exact branch_L2_R2_pm2132 hn d b bd rev tri anti isl fit ha2 hce hr2 full hxy hxy' ⟨hm0_2, hm1_1, hm2_3, hm3_2⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a e ha2 hce hr2 hem full x y x' y' hxy hbit hbit2 hxy'
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 (by simpa [show a + 2 - 1 = a + 1 by omega] using g6) g7
  have hxy'' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) := by
    simpa [show a + 2 - 1 = a + 1 by omega] using hxy'
  exact solve_H2 hn d b bd rev tri anti isl fit ha2 hce hr2 hfull hxy hxy'' hbit hbit2
