import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
Layout L1_R2 early branch (a = 1, c = 3, 7 < e, e + 1 < n - 2, b x' (2 * e + 1) != b x' (2 * e)).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2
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
    ((∀ t, t < 40 → Z p q t = decide (e < t)) ∧ U.testBit (44 * (8 * p + m p) + e) = true ∧
      D.testBit (44 * (8 * q + m q) + e) = true) ∨
    ((∀ t, t < 40 → Z p q t = decide (t ≤ e)) ∧ D.testBit (44 * (8 * p + m p) + e) = true ∧
      U.testBit (44 * (8 * q + m q) + e) = true)
  ip : ∀ p q, p < P → q < P → im p q = true → 4 ≤ m p → 4 ≤ m q
  rl : ∀ a b t p q s, a < P → b < P → p < P → q < P → t < 40 → s < 40 →
    R a b → R p q → ex a b t p q s = true → Z a b t = true → Z p q s = true
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (5632 * i + 44 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (5632 * i + 44 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 40 ∧ st.testBit (5632 * i + 44 * j + t) = true := by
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
def en (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (44 * k)) FT

lemma en_tb {T k t : ℕ} (ht : t < 40) (h : T.testBit (44 * k + t) = true) : (en T k).testBit t = true := by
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

lemma un_tb {T r p c t : ℕ} (ht : t < 40) (hr : r.testBit c = false)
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
  have l40 : e < 40 := by omega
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
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 39

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)

def pmTarget (pmCode : ℕ) (isFirst s : Bool) : ℕ :=
  bif Nat.beq pmCode 1 then (bif isFirst then (bif s then 1 else 0) else (bif s then 1 else 2))
  else bif Nat.beq pmCode 2 then (bif isFirst then (bif s then 2 else 0) else (bif s then 1 else 2))
  else bif Nat.beq pmCode 3 then (bif isFirst then (bif s then 3 else 0) else (bif s then 1 else 2))
  else bif Nat.beq pmCode 4 then (bif isFirst then (bif s then 1 else 2) else (bif s then 3 else 0))
  else bif Nat.beq pmCode 5 then (bif isFirst then (bif s then 1 else 2) else (bif s then 3 else 2))
  else bif Nat.beq pmCode 6 then (bif isFirst then (bif s then 2 else 1) else (bif s then 3 else 0))
  else bif Nat.beq pmCode 7 then (bif isFirst then (bif s then 2 else 1) else (bif s then 3 else 2))
  else (bif isFirst then (bif s then 2 else 0) else (bif s then 3 else 2))

def bad (S A pmCode q c : ℕ) : Bool :=
  bif b1 q 1 then
    Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) ||
    (!Nat.beq pmCode 0 && !Nat.beq c (pmTarget pmCode (Nat.beq (ei q 4) A) (b1 q 0)))
  else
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


def PmAt (c0 c1 c2 c3 a e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  lt fx (2 * a + 2) + 2 * lt fx (2 * (a + 2) + 2) = c0 ∧
  lt fy (2 * a + 2) + 2 * lt fy (2 * (a + 2) + 2) = c1 ∧
  lt fx' (2 * (a + 1) + 2) + 2 * lt fx' (2 * (e - 1) + 2) = c2 ∧
  lt fy' (2 * (a + 1) + 2) + 2 * lt fy' (2 * (e - 1) + 2) = c3

def PmFor (pmCode a e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  if pmCode = 0 then True
  else if pmCode = 1 then PmAt 1 0 1 2 a e fx fy fx' fy'
  else if pmCode = 2 then PmAt 2 0 1 2 a e fx fy fx' fy'
  else if pmCode = 3 then PmAt 3 0 1 2 a e fx fy fx' fy'
  else if pmCode = 4 then PmAt 1 2 3 0 a e fx fy fx' fy'
  else if pmCode = 5 then PmAt 1 2 3 2 a e fx fy fx' fy'
  else if pmCode = 6 then PmAt 2 1 3 0 a e fx fy fx' fy'
  else if pmCode = 7 then PmAt 2 1 3 2 a e fx fy fx' fy'
  else PmAt 2 0 3 2 a e fx fy fx' fy'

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

lemma Mm.rd (Y : Lay n Z f κ) {S A pmCode q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S A pmCode κ q g m) {t : ℕ} (ht : t < 40) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 39 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 39 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S A pmCode q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S A pmCode κ q g m) {e d : ℕ} (he : e < 39)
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
    (∀ a b t, (a, b, t) ∈ L → a < P ∧ b < P ∧ t < 40 ∧ (R a b → Z a b t = true)) →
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
  split_ifs at hpm with h1 h2 h3 h4 h5 h6 h7
  · subst h1; exact hpm
  · subst h2; exact hpm
  · subst h3; exact hpm
  · subst h4; exact hpm
  · subst h5; exact hpm
  · subst h6; exact hpm
  · subst h7; exact hpm
  · unfold pmTarget
    rw [beqf.mpr h1, cond_false, beqf.mpr h2, cond_false, beqf.mpr h3, cond_false,
        beqf.mpr h4, cond_false, beqf.mpr h5, cond_false, beqf.mpr h6, cond_false,
        beqf.mpr h7, cond_false]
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
    (hstX : ∀ u v t, (u, v, t) ∈ stX → u < P ∧ v < P ∧ t < 40 ∧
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
  have Zmax : 3 * Z ≤ 39 := by have := Y.z1; omega
  have top : ps n Z κ 39 = 2 * n - 1 := ps_top Y Zmax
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


lemma lay_of {n Z f : ℕ} {l : List ℕ} (hl : l.length = Z) (h : 0 < Z ∧ Z ≤ 13) (g : Gd l f) (h0 : l.getD 0 0 = 0)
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



private theorem cert_pm_L1_R2_c2_13 : ckA 11 544 1 8 0 64 0xa8219821a72187216821672158215721a421842174215421a321832173214321a41154114311821172114211321108210721042103210411a8209820a72087206820672058205720a42084207420a320832073204320a41084105410a31083107310431082104210321008300730082004200320041003100722072303120313 [(2, 10)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.M 0 0x0 2 1 (.L 47 0x1a2e3d1a2c3d003458002e3c002c3c001e2400120c00140c002028002e4000345c003a68003e77001c3e00407c001c2c001610007e0c007a0c000804007cfe0078f6007cf00078ec004480006e04006604005e040072ee0068de0060ce005cbe00468b00366b0072d8006cc80068c0005cb40064b00060a8005aa80058a0005498005008004608004c00003600 15 26) (.LM 28 0x140c00120c00100c002028001e24001a20002e40002c3c002e3400345c003258003a68003864007a0c0078f6003e77003c730078e800407c0040780070ea0042830070d4006ac40062ac00569c004e08004208 3)) (.M 0 0x0 1 1 (.M 0 0x0 2 1 (.LM 50 0x343c1a2e3d1a2c3d1a263d003458002e3c002c3c001e2400120c00140c00263c002028001c3e002e40001c2c001618000c0400345c000e04003a6800181c003e7700407c001c30007e0c007a0c007cfe0078f6007cf00078ec004480002438005e040072ee005cbe00468b00284f00284b0072d8006cc8005cb40064b0005aa80058a000549000344c005008004608004800002800 15) (.LM 28 0x140c00120c00100c002028001e24001a20002e40002c3c002e3400345c003258003a68003864007a0c0078f6003e77003c730078e800407c0040780070ea0042830070d4006ac40062ac00569c004e08004208 3)) (.M 0 0x0 2 1 (.LM 39 0x343c1a2e3d1a2c3d1a263d003458002e3c002c3c001e2400120c00140c002028002e4000345c003a68003e7700407c007e0c007a0c007cfe0078f6007cf00078ec00448000263c0072ee00468b00284f001c3e0072d8006cc80064b00058a000344c001c2c001610005008004608000804002800 15) (.LM 28 0x140c00120c00100c002028001e24001a20002e40002c3c002e3400345c003258003a68003864007a0c0078f6003e77003c730078e800407c0040780070ea0042830070d4006ac40062ac00569c004e08004208 3)))) (.M 0 0x0 1 1 (.M 0 0x0 2 1 (.LM 40 0x140c00120c002028001e24002e40002e3c001c3e00345c001c30001814000a04003a68000e04003e7700407c00181c007e0c007a0c007cfe0078f6007cf00078ec004480002a300066040072ee0060ce00468b00305f0030570072d8006cc80064b00060a40058a0005294005008004608004a00003000 3) (.LM 28 0x140c00120c00100c002028001e24001a20002e40002c3c002e3400345c003258003a68003864007a0c0078f6003e77003c730078e800407c0040780070ea0042830070d4006ac40062ac00569c004e08004208 3)) (.M 0 0x0 2 1 (.LM 31 0x140c00120c002028001e24002e40002e3c00345c003a68003e7700407c007e0c007a0c007cfe0078f6007cf00078ec0044800072ee00468b00305f001c3e0072d8006cc80064b00058a0001c2c001610005008004608000804003000 3) (.LM 28 0x140c00120c00100c002028001e24001a20002e40002c3c002e3400345c003258003a68003864007a0c0078f6003e77003c730078e800407c0040780070ea0042830070d4006ac40062ac00569c004e08004208 3)))) (.LM 12 0xe04000c04000a0400080400181c001618001814001610001c30001c2c00223b002200 1)) = true := by decide +kernel
private theorem cert_pm_L1_R2_1_c1_0 : ckA 11 544 1 8 0 55 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 [(2, 253), (1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 12 0x5204004a04004204004ca6004496003e86004c88003e74004470003a70003864003200 1) (.LM 47 0x60c60060b8005cb400620c000e0c0056b60056a000509000161c004a9300202c004a04000c04002440001218002648001424006c0c005e0c006ada005cbe00284f006ad0005cb0004878002a50001a280042040066d20054b2003e86003a7a002c57001c370066c800549c00648c004e8c004678003e74003a70003c6800385c003408002c08002e00001c00 49)) (.LM 53 0x507828487928467928407900487800509000508c0056a0005aaf005cb40060b80062c300620c000e0c00161c00407800202c004283002440004204000c04002648001218006c0c005e0c006ada005cbe00284f006ad0005cb0002a50001e24004a040066d20054b2004496003a7a002c5700223f0066c800549c00648c004e8c00508000467800446c003a6c003c68003660003408002c08003000002200 30)) (.LM 10 0xc04000a0400080400121800101400121000142400142000182b001800 1)) = true := by decide +kernel
private theorem cert_pm_L1_R2_1_c0_nz : ckA 11 544 1 8 0 7 0xa310431032100310072303120313 [(2, 253), (1, 254), (0, 254)] [] [] (.LM 5 0xa1a000a1000080c000604000c00 6) = true := by decide +kernel
private theorem cert_pm_L1_R2_1_c3_2 : ckA 11 544 1 8 0 24 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 [(1, 253), (0, 254), (2, 4)] [] [] (.LM 24 0xc14000a1000080c000608000e18002e08002408002c5e00224a00101f002c54002240001220002856001e4200142700284c001e38002634001c34001a3000182c001604001404 5) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R0_pos3 : ckA 11 512 1 8 1 23 0xa7308730683058308430a32083207320632053204320821072106210521042103210082003100722072303120313 [] [(8, 2, 17), (2, 9, 20)] [] (.L 40 0xe1a210e1221001c24001a200e1e250f14250d0e210d181d001e2800181c0f20291016290c0c1d00202c00244000264800284f002a5000203c001e38001c34001a30001818002c5700224300223f00223b00223700223300162800142400122000101c000e18001614000c10000a0c002c08000804002200 8 14) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R0_pos1 : ckA 12 1088 1 9 1 43 0xb921a92198217921592194219321b311a311831143119211821132110831092108210321b8209820792059209420b3209320632053204320198053104310921062105210421032100920032003100822082303120313 [] [(9, 2, 17), (2, 10, 20)] [] (.L 142 0x1f3439003e68003e380034380e3c7d1a3639003c380036381f36391e14391b0e391b08391a0839003c2800361c003610003410001c101e22291b081d0e2e111b02111a02111b48051a3c0500486c003c44002228002e10003c041b0a91114279111229112025173011180a111e0a05004244001c28002024003c14003614003014211a452112350e0429101025101e211b041d1e48151b0415180415004878004224001e20001408000e08000a08244279013869210a451e0429210a252104250f0e21214815111e150e0e110a12090712090512091c4405003608004470003e6c00488800488400487c004804004a90004c94000a04004e9b00509c000e14000e10002e620052a0002e5800224000203c002234001e1c001e140054a700468b004086002a5a00264700264300263f004278003e78004074004270003c68003868003668003a6400305c002a5000284800223c002e38001a3000242c001a24001424001220001c1c00181c00121c00101c001618004814001214000e10000a1000540c000c0c004208003c08003808003408003008001c08001208004604004404000804003200002600 14 31) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R0_pos2 : ckA 12 1056 1 9 1 21 0xb8309830793059309430b320932083207320432092108210721062103210092003100822082303120313 [] [(7, 2, 20), (2, 8, 23)] [] (.L 41 0xc0c090018180018080c10190c10090018200c1a210d1221001a24000c080d1c250e14250c1619080e09060e09001c28002038002240002447002648001c34001a3000142400122000101c00161800284f001e3b001e37001e2f000c1e00182c001018000e18001414000c10000a0c002808000e08000804001e00 2 12) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R0_pos0 : ckA 13 2208 1 10 1 39 0xca21ba21a9218a215a21a421a321c311b31193114311a2119211321109310a2109210321c920a9208a205a20a420c320a32043201a90a2107210621032100a900a20032003100922092303120313 [] [(9, 2, 20), (2, 10, 23)] [] (.L 105 0x1b341d00361c00341c1a401d1b2c1d004068003658003458002c1c162e1d1b081d16021d00401c002e1c000e10000e04042e6d170a1d20021d17021d0718110718050c0805002e14002e10001810002c041702150c261117021117400516340500405c002610003404170a81132811140a111a0a05003414002e140028141a4015170415140415004068000a08203a690130590c1011051209183c05002e08003c6000365c00407800407400406c004004004280004484000a0400468b00488c001014001010002652004a90002648001a20004c97003e7b00387600224a001e37003a68003668003864003a60003458003058002e5800325400284c002240002038002630001c2c00182000181c001618004014001214000e14000a10004c0c000c0c003008002c08002808003e04003c04000804002a00001e00 7 27) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R1_pos3 : ckA 11 32 1 8 1 20 0xa73097308730683058308430a32093208320a3109310431082103210082003100722072303120313 [] [(3, 9, 3), (10, 3, 3)] [] (.LM 35 0x121c091a1d09181d001a1c00181c0d161d0c161d0d061d0d140d00161c001c2c001e3800203f002240001a2400140c00244700102a001026000c1e002648001a30001a2c00182c001a28001824001018000e14000c10000e0c000a0c002608000804001a00001400 7) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R1_pos1 : ckA 12 1056 1 8 1 21 0xb7308730683058308430b320a32093208320a31093108310431082103210082003100722072303120313 [] [(3, 10, 3), (11, 3, 3)] [] (.L 37 0xe141d001c1c00141c0a1a1d0e0a1d0e1615001a1c0016140e181d0d181d0b12150b061500121400182400181c002030002240002447002648001c2800284f001e3b001e3700102a000c1e001c30001a30001c2c001a28001624001018000e14000c10000a0c002808000804001e00 7 14) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R1_pos2 : ckA 12 544 1 8 1 24 0xb730a7308730683058308430b320a3208320b310a3108310431082107210321008300820072003100722072303120313 [] [(3, 13, 3), (14, 3, 3)] [] (.LM 56 0x2218110e19110a1911181500223000221c00181411143111061d0c1e150f1215002228001e2400220c111e291106290f14251106190c0c15111c0d111a0d000e0c00181c001818001e30001e2800243c00264800284f002a50002234001c0c002c5700203f00163a001636001026002e5800224000223c002238001828001424001620001418000e18001214000c14001010001a0c00140c000c0c002e08000804002200001c00 6) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R1_pos0 : ckA 13 2592 1 8 1 23 0xc7308730683058308430c320b3208320b310a3108310431082107210321008300820072003100722072303120313 [] [(3, 13, 3), (14, 3, 3)] [] (.L 58 0x101815100c15002030002018101231100e1900202400182400201c0018140c1e25100a2510061d0c1e15101c150f1215001e24001c1400200c050c39101e250f14250e18191006190e06190c0c15101c0d101a0d000e0c00181c001818001e30001e2800243c00264800284f002a50002034002c5700224300223f00163600102600203c002038001c30001424001620001418000e18001214000c14001010001a0c000c0c002c08000804002200 5 16) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R2_pos3 : ckA 11 512 1 8 1 23 0xa7308730683058308430a32083207320632053204320821072106210521042103210082003100722072303120313 [] [(1, 8, 15), (9, 1, 15)] [] (.L 40 0xe1a210e1221001c24001a200e1e250f14250d0e210d181d001e2800181c0f20291016290c0c1d00202c00244000264800284f002a5000203c001e38001c34001a30001818002c5700224300223f00223b00223700223300162800142400122000101c000e18001614000c10000a0c002c08000804002200 8 14) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R2_pos1 : ckA 12 1088 1 9 1 11 0xb3206320532043206210521042103210031003120313 [] [(1, 5, 15), (6, 1, 15)] [] (.L 36 0x90a05001204000a04051005090c05001218001004090a19091015080805001014000804080815080e11040e05000e10000c04070611060a05040a0500122000101c001214001010000e0c000e0400142700142300141f000c14000a1000080c000608000a04000404001400 1 9) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R2_pos2 : ckA 12 1056 1 9 1 24 0xb8309830793059309430b320932083207320432092108210721062104210321009200420032003100822082303120313 [] [(1, 10, 15), (11, 1, 15)] [] (.LM 56 0x14180a02190a1e05001e28001e04000c040f02290f1605061205090805001e2c0012100f202d10182d091c110f1c050e1205002030001c24001c10001204102231111a310e10250e0a1109140500223400264400284c001218002a53002c5400224000203c001a3000182c001c24001c20001c14002e5b00244700244300243b00102e00102a001e38001424001220001a1c000c14001010000a10000e0c002e08000804002400 6) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R2_pos0 : ckA 13 2208 1 10 1 12 0xc32073204320721062104210321004200320031003120313 [] [(1, 7, 15), (8, 1, 15)] [] (.L 44 0xa10050014200014040a08210a0e05001410000e040a0e11070805001010000e10080211070211000804040c05060405000c080a1211061209001218001210001208001004090a19090611090609080e05000c1000141c00121800121400120c00162b001627000a1e00142400101c000c1400080c000a08000608000e04000404001600 1 10) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R3_pos3 : ckA 11 512 1 8 1 11 0xa3206320631062105210421032100310072303120313 [] [(6, 2, 33), (2, 7, 33)] [(2, 7, 20, 2, 6, 17)] (.R 10 0x142700122000101c000c14000c10000a1000080c000e08000604001400 2 7 20 2 6 17 (.L 13 0x80809001010001008080411081209001208001008000808080e09090c09040c09001218000c08 2 8)) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R3_pos1 : ckA 12 1088 1 9 1 11 0xb3206320631062105210421032100310082303120313 [] [(6, 2, 36), (2, 7, 36)] [(2, 7, 20, 2, 6, 17)] (.R 10 0x142700122000101c000c14000c10000a1000080c000e08000604001400 2 7 20 2 6 17 (.L 13 0x80809001010001008080411081209001208001008000808080e09090c09040c09001218000c08 2 8)) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R3_pos2 : ckA 12 1056 1 9 1 10 0xb320732073107210621032100310082303120313 [] [(5, 2, 36), (2, 6, 36)] [(2, 6, 23, 2, 5, 20)] (.R 9 0x122300081600101c000e18000a1000080c000c08000604001200 2 6 23 2 5 20 (.L 13 0x70809000e10000e08070411071009001008000e08000808070c09080a09040a09001014000a08 2 7)) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_R3_pos0 : ckA 13 2208 1 10 1 10 0xc320732073107210621032100310092303120313 [] [(5, 2, 39), (2, 6, 39)] [(2, 6, 23, 2, 5, 20)] (.R 9 0x122300081600101c000e18000a1000080c000c08000604001200 2 6 23 2 5 20 (.L 13 0x70809000e10000e08070411071009001008000e08000808070c09080a09040a09001014000a08 2 7)) = true := by decide +kernel
private theorem cert_L1_R2_pm1012_BASE : ckA 11 544 1 8 1 66 0xa8219821a72187216821672158215721a42184217421a321832173214321a411841173114311321107310321a7309730873068306730583057308430743054308720682058208420a320932083207320632053204320a3109310831073106310431082107210621052104210321007300820072004200320041003100722072303120313 [] [] [(3, 21, 3, 3, 22, 3), (2, 14, 20, 2, 13, 17), (14, 1, 15, 13, 1, 15), (13, 2, 33, 14, 2, 33)] (.R 412 0x518651b3439133439323035193035191c35223031191c312208310e34291328210e321d1316191308190a08190e08150c08150008151336110a36110836111b18111a18111318110e18110a18110818110718111a161115120d3260090718050c08050418010064600064140064040062ca0064c00062c000343800323800303400363000343000303000342c00262c002a24002820003610001810002a0c0018040018000008003270c13170c1291e6904166904164d1934391a1e391818351b2e311a2e31192e31182e311a1e3113362d1a1e2d0436291538251c20251436211b1e21192e1d0c2e111b161115380d1c200d0c2e050c2e01072e011718010416010070c000384000264000363c00343c002e3000362c002e1c002e100016003270c13170c1386ac13868c129486d22466d2a426d22346d2a206d04166d22466919244d1934491c36411336411a363d1b203d1934391b20391b20311716311b2e2d1a2e2d1b202d1b26291528251c20251b1e21141221170c1d1316110e16110c1611001611170c110a02110802110702110e7e0d32720d1c200d13120d080c05016a01355c010b2e010a2c010c20010b2001001404006ac0006ab800262800242800282400262400262000261000260c006a040070d40070d00070c800365000364c00344c00344800364000363c00343c00343800342800720c0070e60076e000486c00466c004668000e04000c04007aef007cf4004c90004a8c007e3800182000641c00181c001618001814001810001610007e0c007cfe00509b004e970080f8007cf0007af00072d80070d00064c00062c00052a000529c00548400428000366800346400326000365c00345c00325c00305c002a5000364c00284c00344800264800544000384000523c00363c00203c007e38003438002638002038001e38003030002e30002e2c003628002428001c28001828001820002e1c002e18001c0c006a04002e04002c000020000083030074f20066da0066d60066d2005ec20056ab0056a7003e82003a73003a6f003a6b003a67003a63003a5f00225a00225600225200224e00224a00164200163e00163a0080f8007cf4007cf0007af00076e00074dc0072d80070d40070d0006ed00072c80070c80070c4006ac00068c00064c00062c00066b8005eb80060b4005cb00054a40052a000529c005290004c90004a8c005488005288004688005484004280003e7800526c00486c00466c00446c00426c003c6c00386c00466800446800366800446400346400446000326000365c00345c00325c00305c003854003650002a5000364c00344c00324c00284c00344800324800264800364000284000264000343c00203c007e38003238002638002038001e38003034002634001c34002e30002630002030001e30001c30001a3000262c00222c00202c001e2c001c2c00182c003628003428002c28002628002428001c28001828002824002624002024002620001e2000182000122000641c002e1c001c1c00181c00141c00101c001618001418001018000e18006414001814004410001610001410001010000e10000c10000a1000820c007e0c00720c00260c00200c001c0c00140c00120c00100c006008005a08005608005408005208004408007204006c04006a04006404000e04000c04000a04000804005c00005800003a00002e00002c00001400000400 3 21 3 3 22 3 (.R 71 0x2a32692932692a4465294465023239320e39320a393202390e32151b44091944090e0e05320e01320a0100446c00446400363800263400641c001c1c003214000608001c04000e00000a0022186d2218651b26391332350e081d32021d00021d1918150e26110e141102000d0e34050e26050e14051310050a0e05080e05130c050a0c051a08051308050a0805080805000805032c01051801041401070801002638003234004430003230002620002618001418003214001c14001814003410002610001410001010000e10002c0c000e04000a00 2 14 20 2 13 17 (.R 0 0x0 14 1 15 13 1 15 (.R 24 0x236390d64090364091b54091b5209321a0900546c00526c00643400640c2a346d29346d2a5269320235321c0d32000d0e3609131a09005268006438003608001a08001a04006400 13 2 33 14 2 33 (.L 7 0x13060900260c00260813040d131c09001c08000608 2 19))))) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R0_pos3 : ckA 11 32 1 8 2 19 0xa8219821872168215821842193218321a3119311731143114211073104110722072303120313 [] [(9, 3, 0), (3, 10, 0)] [] (.L 25 0xc120d00180c00120c0c140d09140d001828001632001a2c001c34001e3b00203c002240001620000e22002444001824001424000e18001014000c1000240c00140c000a08001404000800 3 12) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R0_pos1 : ckA 12 1056 1 8 2 20 0xb8219821872168215821842193218321b311a3119311731143114211073104110722072303120313 [] [(9, 3, 0), (3, 10, 0)] [] (.L 26 0xd120d001a0c00120c0d140d09140d001a28001836001c30001e3800203f00224000244400182000264b00162b000e22001a24001424000e18001014000c1000260c00140c000a08001604000800 3 13) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R0_pos2 : ckA 12 544 1 8 2 20 0xb821a82198218721682158218421a3218321b311a311731143114211073104110722072303120313 [] [(9, 3, 0), (3, 10, 0)] [] (.L 26 0xc120d00180c00120c0c140d09140d001828001632001a2c001c34001e3b00203c002240001620002447000e22002648001824001424000e18001014000c1000260c00140c000a08001404000800 3 12) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R0_pos0 : ckA 13 2592 1 8 2 20 0xc82198218721682158218421a3218321c311b311a311731143114211073104110722072303120313 [] [(9, 3, 0), (3, 10, 0)] [] (.L 26 0xd120d001a0c00120c0d140d09140d001a28001836001c30001e3800203f00224000244400182000264b00162b000e22001a24001424000e18001014000c1000260c00140c000a08001604000800 3 13) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R1_pos3 : ckA 11 32 1 8 2 27 0xa73097308730683058308430a720972087206820582084208320a4109410931083104310821032100830082003100722072303120313 [] [(3, 19, 9), (20, 3, 9)] [] (.LM 58 0x322c19282d190c2d1934190032500034180016181906510b00511a26190b1a191318190c14191a06190d06190d280d19100d1a040d0328090b1a01000c0c001418001c28002a38002c54002808002800002e5b00305c00344c00284c002648002444001a2c00182800322000326300204600122e00122a000e2200346400203c001e38002834002630001a30001c2000121c001014000e1000280c00100c000a0c003408002808000804001a00 11) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R1_pos1 : ckA 12 1056 1 8 2 25 0xb730a730a720972087206820582084208320b410941084105410831073104310821032100820032003100722072303120313 [] [(3, 21, 9), (22, 3, 9)] [] (.L 47 0x171a29002e34002e28171435171629170a29002e2c002e14172a2d151c2d170c2d1706190a1215170615172c0d001214002e54002a5000284c001c2c001a2800182400305f00244e001e3b001e37001e3300122e00122a002e58002444002240002a3800162800142400202000121c001618001018000e10000a10002c0c000c0c000a0c003008000804001e00 10 23) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R1_pos2 : ckA 12 544 1 8 2 39 0xb821b7218721672157217421732173110731b730a7308730683058308430b720a72087206820582084208320b410a41084108310a210821072103210087008300820072003100722072303120313 [] [(3, 22, 9), (23, 3, 9)] [] (.LM 84 0x2c20164c21264a21160a21164a15004c58004a58004a20001014162e95254c5d262e59250659250a21081c1516180d004c5c002c30001c1400180c16069926065d0c00592506210e14150e0c150c3a0d1d2e0d080e0d162e010c2001000e0c001a1c001c18002438002234003048003044003260002e58004a0c002e00004896003467002a5e002a5a00488c003668002a50003a30002030001c2800448e00386f002652001e3b00123200122a004c9400448400428000407c003e78003a70003a5c00264800244400203c00222c001c2000101c001618004a14001414000c14001210004c0c002e0c000c0c003c08003a08002e08000804002000 8) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R1_pos0 : ckA 13 2592 1 8 2 71 0xc821b821a821982197218721682167215821572184217421c32183217321c41184115411c311931173114311921182117211421107310411c730b73087306830673058305730b43084307430c720b720a720872068205820a4208420832073201870c410841074105410831073104310821072104210321008700830082007200420032003100722072303120313 [] [(3, 30, 9), (31, 3, 9)] [(3, 52, 0, 3, 51, 0)] (.R 435 0x6cc80086bc008a78008a68003c48005240003c4000680c003c0c003c080028081a3d153678c9455cbd445cbd435cbd453e79421a751e1049291041290a411e0a411e32351e06351e06211e52151e06151e520d1e460d34020d33020d30020d143e091e0609140609030c05060805008ac80088c80086c80078c8008ab80088b80086b8008a7c003e50005240003a34003234005220005214000c1000520c00460c0028080006081e07151e07112f730d30670d1e070d4587094372cd4586c94486c93678c94372c93c72c93c70c93666c1436cbd4586b94486b94372b93964b945067d235279451c75441c75451a75441a75421a754514754414751e3a65451c65441c65451059441059450e59440e591f10510210511628411226412910411d30391d1a391e32351d32351d2835192835191c35450635440635450629440629162221121e21161c21141c21121c21111c21101c210f1c211218210f1821160e21120c210f0c212906211f062102062116281d14201d141a1d14101d1218190f1819101e1529061506181106021134740d346e0d293e0d233e0d023e0d1d300d16220d191c0d181c0d0a120d14100d11100d050c0d3066091f40091e4009033e0900142400120c0072cc0072c80072c00072bc00222400202400282000222000202000201c00740c00280c00220c0072ea0086e40078e40078e0003250003044002e4000323800303800320c00300c000c0c000c04007cf0008a6400886400446400446000425c0018200018180018100080fb008300004a88004884006078005278003e78001e38008434001e3000841c001e1400840c004008004e97004c93003a82003a7e003a7a008b080087080087040085040082fc0080fc0086e40086d8006ccc0072c8006cc80066c800509c005098005278003c74003a7000264800284000243c008a34008834002834001c34002430002024001820002418005214006e0c001a0c000c0c000a0c006608008d17008d13008d0f007afe006ade006ada0068cf0062ca0054a70054a3003672002a53002a4f002a4b001e46001e4200163a001636008b10008b0c00890c008b080087080087040085040083000082fc0080fc007cf0007aec0086e40078e40078e00076e00078d80074d0006ed00086cc0072cc006ccc0072c80070c8006cc80066c8006ac40086c00084c00072c0006cc00066c00072bc006cbc0060bc0064b8005eb80062b40064b0005aac00509c00509800528c004a8800488400527c00467c00407c006078005278004678004078003e78008a74008874003c74003a70003c68008a64008864006064004464003c64003a64003664003464004460003a6000326000425c008a58008858003c58003a58003a50003250002c50002648003044002c44002844002e4000284000264000244000243c00203c008a38008838003a38003238003038002c38002838002438002238002038001e38008a34008834008434002834001c34002430001e30001e2c00182c008a28008828003a28002224002024001424008a20008820002c20002820002420002220002020001e20001c20001820008a1c00881c00841c00201c001a1c00101c001e18001818001018005214000c14001610000c10000a10008c0c008a0c00880c00860c00840c00740c003e0c003c0c003a0c00320c00300c002c0c00280c00220c001c0c001a0c00140c00120c00100c000e0c000c0c000a0c006608006408006008005808005408004008003e08003c08007404006e04006804006604006004000c04000a04000804005600002a00 3 52 0 3 51 0 (.L 97 0x4260794206790084c000847800607800840c420ec1308679306679303279420e79308a6530886530286545066544066530661d333c1d1e1a1d443c0d423c0d193c0d423a0d008ac00088c00086c0008878008678008478006678008474008a64008864003c64006050003c34003a0c306715193d15193b15193515306711193d11193b1130670d4564cd4464cd4364cd4506cd4406cd4306cd336cc9455ec1445ec1435ec14506c14406c14306c14586bd4486bd448a79438a79428a79450679440679430679330679330479300479448a75428a75453c75452c75442c75450675440675453c691e2865448a59453c591e20594506594406591e20513004511e52411e24411e063530660d1d3c0d163c0d30040d336c09306c09366409033c0900660c 30 66)) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R2_pos3 : ckA 11 512 1 8 2 11 0xa7308730683068205820842083208210082007220723 [] [(6, 0, 17), (0, 7, 20)] [] (.L 16 0x80c01001000000c00080e01060e0100101800122000142700101c000e18000c14000a1000080c000608000404001400 0 8) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R2_pos1 : ckA 12 1088 1 9 2 12 0xb83098307930693069205920942093209210092008220823 [] [(6, 0, 17), (0, 7, 20)] [] (.L 17 0x80c01001000000c00080e01060e0100101800122300142400162b00101c000e18000c14000a1000080c000608000404001600 0 8) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R2_pos2 : ckA 12 1056 1 9 2 12 0xb83098307930792069205920942093209210092008220823 [] [(7, 0, 20), (0, 8, 23)] [] (.L 17 0x90e01001200000e0009100107100100121c00142400162b000c1e00122000101c000c14000a1000080c000608000404001600 0 9) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R2_pos0 : ckA 13 2208 1 10 2 13 0xc930a9308a307a307a206a205a20a420a320a2100a2009220923 [] [(7, 0, 20), (0, 8, 23)] [] (.L 18 0x90e01001200000e0009100107100100121c00142700162800182f000c1e00122000101c000c14000a1000080c000608000404001800 0 9) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R3_pos3 : ckA 11 512 1 8 2 68 0xa8219821a72187216821672158215721a42184217421a32183217321a31193117311631153114311421107310411a7308730683067305830573084307430a7209720872068205820842083207320a4109410841074106410541083107310631053104310821072106210521042103210083007300430082007200420032003100722072303120313 [] [(61, 2, 33), (2, 63, 33)] [(3, 35, 9, 3, 36, 9)] (.R 307 0x1270f50570f5147ef13f7cf1107cf10676f13c7aed3d74e10304912532613d1c61263455262c55253251262c51182e4d262c4d3f1c4d3d1c4d3d1a493e0e413c0e413e06413c06412634291a2a292616290d12290d24253e821d3c821d3d0c150d0815061a1106021123360d1b2c0d1b220d16100d108409038409108009427e09407e093c7e09107e09037e090674093c6c093a6c092556090508093d74053d6e053a6e05376805007aec0078ec007ae00076e00074e0006ed0007048004c2c002c2c002a2c002a28002c20007014002c0c006e04006ee20074dc0074d8003c58003a54007404000c04007ef0007ae8007adc004c78004a74004c68004a64004c58007e38007a34004c2c004a28007a18007818007618007418001a18001a10007e08007ef70080fc005098004e94007e38007a38002638007a340024340054a300529f0085000084fc0082f80082f00056a80056a400569400466c00326000365800345400325000304c002e4c002e48003644008440008040007e40003038002a2c001a2800821c007c1c007e0c00200c00480800870b008106006ad30058af00449200386f00386b00386700386300385f0085000084fc0080fc0082f80080f8007ef8007ef40082f0007ef0007cf0007af0007aec0078ec007ae80078e4007ae00076e00074e0007adc0074dc0078d80074d80072d8006ed0006ecc006ccc0066c80064c40062c00060bc0066b8005eb40056a80056a4005098005694004e94004c9400468800448400428000407c004c78003e78004a7400466c004c68004a64004a6000326000305c004c58003c58003658003458003a54003454002c54007e50003250003050002c50002a50007e4c007a4c00304c002e4c002c4c002a4c00284c007a48002e48002848002648003c44003644002c44008440008040007e40007c4000784000224000203c007e38007a38003038002638001e38007a34002434001c34002430001a30004c2c002c2c002a2c004a28002a28002028001a28001628002424001a24001424002c2000222000821c007c1c00781c00201c007a18007818007618007418001a18007a14007014001a14001414001214000c14001810000c10000a1000860c00840c00820c007e0c007c0c00780c002c0c00220c00200c00160c00140c00100c000e0c007e08007a08007808006c08005c08005808005608004a08004808000a08000808007a04007604007404007004006e04006a04006804000c04000a04000804000404005a00003800 3 35 9 3 36 9 (.L 69 0x251409004a080014082530090a20090a0a09004a60003008002008000a0802289502269525286125266102266102265125284d137e09187a09137a09057a09147809252809050c09100609050209027a05020c05007850004a50007e4c007a4c004a4c004a28001414007a08002808002608000c08000608000c04137afd147af1254c51262a513d2451022451254c4d262a4d3d244d02244d254c290a1a15127a093f78093d7809107809067809034809060805004c54007a48004c28001a14000c1000480c007808000c08000608 2 37)) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R3_pos1 : ckA 12 1088 1 9 2 71 0xb921a921b821982179217821692159215821b42194218421b32193218321b311a3118311431142110831043104210411b8309830793078305930583094308430b820a8209820792059209420842093208320b410a4109410841074106410541093108310731053104310921082105210421032100930083004300920082004200320031002100822082303120313 [] [(63, 2, 36), (2, 64, 36)] [(3, 37, 9, 3, 38, 9), (34, 2, 17, 35, 2, 23)] (.R 580 0x1274fd0674fd040cfd1104fd0904fd0804fd0402fd1082f9077af93e7ef50904f13f78e9040ce5407ce14004e13c72d53c70d50262bd0260bd030499110099294e692a3669282c692a366527346521365d27345d282c5d1f2c5d1f225d3f1c5d1a36591736592a50552a3655283655173455282c55294e51293451273451173251282c511b304d1b2e4d182e4d282c4d22224d21224d1f224d401e4d3f1e4d1a2e49282c491f22493f1c49223e451724453f06454110413e10414106413e06411a303d1a2e3d182e3d1a2e39285a351f24351524351f223528362d1b2a2d28182d0e142d0e24292818293f0e293c0e29020e293f06253c06254188213f88213e88211b2a211b20211b1221171c1d040c1d1624191524191612193f0e193c0e19280a190e0a19285a15071c150702153f1c11071c11390a110e0a1125380d1c2c0d1c220d16120d118a09108a09098a09038a091086090886094584091084090984090884090384094580094380094280093e80091180091080090f80090980090880090380090778093e70093c7009295a09275a09235a09044c09060a09040a093f78053f72053c7205396c05113801112c01007ef4007cf4007ee8007ae80078e80072d80072d4007448005030002c30002a30002a2c003624002c24003420002a20007418007218007214007210002c0c0072040072ea0078e40078e000426c004068003e58003c54004244003e44007818007804000e040042000085000080fc0080f8007ef0007ee40080e0005084004e8000507c004e7800506c004e68005058004e5400803c007e38005030004e2c007e1c007c1c007a1c00781c001c1c001c140080080085030084ff0087080089040087000088fc0088f80054a000529c00548400546c004c4400264400244400864000844000803c007e3c00263c007e3800243800243400842400882000862000842000241800840c004c08004c000087120058ab0056a700489a008b0c008b08008904008704008504008b000072d4005ab0005aac005aa4005aa0005a9c005a8c00488c004a7000366800366400346400365c00345c00325c00305c003858002e58003654002c54003450002c5000304c002e4c002e48008044007e44003844008a40008240007c4000364000303c002e3c002e38005a34002a30001c2c002e28008220002e1c005a14000c1000200c006208006008002c00002200008d17007d06006edb0068d6005cb700448e003a73003a6f003a6b003a67003a63003a5f00245a002456002452001a46001a42008b0c008b08008708008904008704008504008b000087000085000088fc0080fc0088f80082f80080f8007ef8007ef4007cf4007ef0007cec007ee8007ae80078e8007ee40078e40080e0007ce00078e00076e00072d80072d40070d40068cc006ac80062c00066bc0062bc0060bc005ab0005aac005aa40054a4005aa00054a0005a9c00529c00509c005a8c00488c005488005288005484005084004484004e8000507c00447c00427c004e78004a7000546c00506c00426c005268005068004e68004068003668004e64003664003464003660003460007e5c00505c004e5c00425c003e5c00365c00345c00325c00305c005058003e58003858003658003458002e58004e54003c54003654003454002e54002c54003450003250002e50002c50002a5000804c007e4c003e4c00364c00304c002e4c002c4c002a4c00284c007e48003e48003448002e48002c48002a48002848002648008a44008044007e44004244003e44003844002e44002c44002644002444008a40008640008440008240008040007c40003640002a4000803c007e3c00343c00303c002e3c00263c007e38003438002e38002438001e38005a34005034002434002234001c34005030002c30002a30004e2c002a2c00202c001c2c00182c007e28007828003e28002c28002828002628002428001c28001828001628008a24008424008024007e24007824003624002c24002224001424008820008620008420008220008020007e20007c20003420002a20002020001220007e1c007c1c007a1c00781c001c1c00141c007e18007818007418007218005018001c18001618001418001218000e18007214005a14005014001a14000e14000c14007e10007210004c10004610000e10000c10000a10008c0c008a0c00880c00840c00820c00800c007e0c007c0c00780c002c0c00220c00200c00180c00160c00120c00100c008008007e08007c08007008006408006208006008005e08005c08005a08005208004e08004c08000c08000a08000808007e04007a04007804007404007204006e04006c04000e04000c04000a04000804000404006000005e00004c00004200003a00003800003600002c00002200000400 3 37 9 3 38 9 (.R 261 0x228009225209008088005208402689293209291e0900444c00523c0032080f34a50f7e6922544d1a043d1a4e09194e09008088007e6800544c004e081342a91336a9407e89137e85133685137e6d3f14693f10692a504d282e4d2a144d28144d2a50292a3429282e291a2429272a09271609007e88007e84007e6c00505c003448005028007e20002a080016083f22893f22853f00853f126d3f006d294e6528285d28245d28145d22304d40044d1a5049283e291f2e291a2e29282c29282829161229280c290a7e250a78250a04253f0421134c09293209272e09192e09152e091520090b20090820090b0c093f5e01007ebc005268005264004e64004460005050004c4c005048007e44007e28007828003e28003428002e28002c28007e24007824005018002e08002608002008001e08001408001208000c080008080904fd0904f13f04bd3f00bd02269d1304992954692a50692954652a3465292865272865222e6127285d27245d022655294e51283451222e4d212e4d27284d272849281a493f04451f2e29162e293f0c293c0c291a0c29170c29020c290222253f04253c04252824191380093c7e09177e09137e090f7e09067e09047e09114c09272809170e090a0e09060e09040e09110609100609090609060209040209027e05020e053f040100546800506800445c00425c004e54004e5000804c007e4c004e4c004e48004c44007e3c005034004e2c003420003418002e18002418001618001418007e08002a08002808002608000e08000608000e04137f010472fd1304992a2a69282a69282869223e5d213e5d282a5d3f245d28245d2a5055275055022455275051282a5102245127504d283e4d282a4d3f244d02244d275049283e491f2e49282a49260645283e35282a3527502d2816291a3621282c19282a191a1c19171c19121c190b1c190a1c193f0e11127e09407c093f7c09107c09077c09407009034c09070a050078180080e00078d4003e5c005054003e4c007e48003e48003e3400502c003620002c18001c18000e14007210000e10004c0c007c08002208001e08001408001208000e08000608 34 2 17 35 2 23 (.LM 5 0x464c00461023044d230411004608 19))) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R3_pos2 : ckA 12 1056 1 9 2 71 0xb921a921b821982179217821692168215921582194218421b32193218321b311a31183114311421108310431042104110211b8309830793078305930583094308430b820a820982079205920942093208320b410a41094108410741064105410b31093108310731063104310b2109210821042103210093008300430092008200420032003100822082303120313 [] [(64, 2, 36), (2, 66, 36)] [(3, 36, 9, 3, 37, 9)] (.R 340 0x260f051175010575010e82fd4078e92662b92620b903049526346526345d401a5d273651173451272a5126344d17324d272a4d173049272a49272a45401a45410e393f0e394106393f06392736291b28292716290d12290d222541881d3f881d142215122215400c150d0815061a1106021124380d1c2a0d1c1e0d15100d0e8a09038a090e86094584094384094184093f84090e84090384090678094170093f70093c70092658090508094078054072053c7205396c050080e80078e80072d8007444004e2c002a2c00282c002828002a20007414002a0c0072040072ea0078e40078e0003e54003c50007804000c040084fc007cf00080e4004e7c004c78004e6c004c68004e54004c50004e2c004c28008018007818001a18001a100084080085030084fb0087080089040088fc00529c00509800863800843800803400223400881c00221400840c004a080087120056a70054a3004696008b0c008b080089040087040085040072d40062b80058ac0058a800589800468800487000346400345c00325c00305c003854003650002a5000344c002a4c003248002a48002e44005c40004c40002c4000383c008a38008238007e38002e3400282c001a2800821c001c0c008d17007b06007afe006edb0068d6005ab300428a003a73003a6f003a6b003a67003a63003a5f00225a00225600225200224e00224a00184200183e00183a008b0c008b080087080089040087040085040088fc0084fc0082fc0080fc0080f0007cf0007aec0080e80078e80080e40078e40082e0007ee00078e00076e00072d80072d40070d40068cc006ac80062c00066bc0060bc0082b80062b80058ac0058a800529c006298005c98005898005098004e98004688004280004e7c00407c004c78004870004e6c004c68004c6400346400805c004c5c00345c00325c00305c004e54003e54003854003654004c50003c50003650003450002e50002a5000344c00324c002e4c002a4c00284c008048003248003048002e48002a48002848002648008044002e44002a44002844002644002444005c40004c40002c40003e3c00383c002a3c008a38008638008438008238007e38002838008034002e34002234002230001a30004e2c002a2c00282c004c28002828001c28001a28001628002224001a24001424002a20001e2000881c00821c007e1c004c1c001c1c008018007818001a18008014007414001a14001414001214000c14001810000c10000a10008c0c008a0c00880c00840c00820c007e0c002a0c001e0c001c0c00160c00140c00100c000e0c008408008208008008007e08007008006408005a08005808004c08004a08000a08000808008004007804007404007204006e04006c04000c04000a04000804000404006000005e00003a00002c00 3 36 9 3 37 9 (.LM 72 0x4c08262809262409261409004c48002808002408001408263249262e09142e09122e09141c090a1c09140a09120a090a0a09004c64002e08002408001c08000a0826266526246526265d26225d2626492626452682091780091280090580090e0609050209028005020c05008298004c50004c4c004c48004c44004c28001414008008000608000c04265d0540225d264e51264e4d27284d264e49272849264e45272845264e290a1a15407e090e7e09034a09060805005c98004e50008044004e28001a14000c10004a0c008208007e08000c08000608 2)) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_R3_pos0 : ckA 13 2208 1 10 2 75 0xca21ba21c921a9218a2189217a216a2169215a215921c421a4219421c321a3219321c311b31193114311421109310431042104110211c930a9308a3089305a305930a4309430c920b920a9208a205a20a4209420a3209320c410b410a4109410841064105410c310a3109310831063104310c210a2109210421032100a30093004300a20092004200320031002100922092303120313 [] [(67, 2, 39), (2, 68, 39)] [(3, 38, 9, 3, 39, 9), (35, 2, 17, 36, 2, 26)] (.R 437 0x281115077f0d12790d06790d040d0d04030d0f8b094382fd437cf1040ced4484e94404e90e7cd1067cd13e74d14404d12866c12822c103049d2b386d2b3869283669283661431c612b52552b3855293855183655292c552a50512a3651283651183451292c5118324d292c49431c4945103d42103d45063d42063d34023929382d1c2a2d29182d0e142d0e2429459021429021040c1d152419132419430e193e0e19340a190e0a19071c15340215070215431c11071c113b0a110e0a11263a0d1d2c0d1d200d16120d0f92090392090f8e09498c090f8c09038c094988094788094688094588094288090f8809038809077c094574094274093e74092a5c09285c09245c09044e09060a09040a09437c054376053e76053b70053470050070d00086fc0082fc0086f0007ef0007cf00076e0007848005230002c30002a30002a2c002c24007818007618007614007610002c0c0076040076f2007cec007ce800426c004058003e54007c18007c04000e04008d100089080082f80086ec0088e800508400528000507c00527000506c00525800505400523000502c00861c007e1c007c1c001c1c001c14008808001c04008d13008d0f008d07008f18009114008f100091080056a40054a0005670008e3c008c3c008638007c38002438009020002418008c0c004e08008f22005aaf0058ab004a9e00931c009318009114008f14008d140093100076dc0070d00066c0005cb4005cb0005ca8005ca0005c90004a90004c7400386c003868003668003660003460003260003a58003854002c54003650002c50003048006044005044002e44003a4000923c008a3c00843c003038002a30001c2c008a20000c10001e0c00680400952700811600810a0072e3006cde005ebb004692003c77003c73003c6f003c6b003c67003c6300245e00245a00245600245200244e001a46001a42001a3e00931c009318008f18009114008f14008d14009310008f10008d10008b10009108008b080089080087080087040086fc0082fc0086f80082f80080f40086f0007ef0007cf00086ec007cec008ae80088e80084e8007ce8007ae80076e00076dc0074dc006cd40074d00070d0006ed00066c8006ac40064c4008ac00066c0005cb4005cb0005ca80056a80056a40066a00060a0005ca00054a00052a0005c90004a9000548c00468800508400528000448000507c004c7400567000527000546c00506c00426c00386c005068003868003668008660005060003660003460003260005258004058003a58003858005054003e54003854003654003054002c54003650003450003050002c50002a5000884c00864c00324c00304c008648003048002c48002a48002848002648006044005044002e44004040003a40002c4000923c008e3c008c3c008a3c00883c00843c002a3c008638007c38003038002438002434001c34005230002c30002a3000502c002a2c001e2c001c2c00182c002428001c28001628002c24002024009020008a20008420005020001e2000861c007e1c007c1c001c1c008618007c18007818007618006818001c18001618001418000e18007614006814001a14000e14000c14008610007610004e10004810000e10000c10000a1000940c00920c00900c008c0c008a0c00880c00840c002c0c00200c001e0c00180c00160c00120c00100c008a08008808008608008408007408006808005e08005c08005408005008004e08000c08000a08000808008604007e04007c04007804007604007204007004006804000e04000c04000a04000804000404006400006200003c00002e00 3 38 9 3 39 9 (.R 103 0x2354090054082a34090034081a5009005008138809282a0928160900884c002a080026080016081369112a506944044d34044d2a34092830091a3009153009133009151e090b1e09150c09130c090b0c0900546800506800684c003008002608001e08000c080008081304d12a56692b36692a28692828692828612824612a5051340c4d282849288a091886091386090686090486090f0609060209040209028605020e05008aa000566c00505400505000504800502c006818001618008608000608000e0428611504770d4474d12b2a6d4324612b5255285255285251292a51285249292a4928522d341c190b1c19430e114484094384090f8409447409034e09070a050088e80088d00060a000525400864800683800522c001c18000e14007610000e10004e0c008a08008408000e08000608 35 2 17 36 2 26 (.LM 5 0x484c00481024044d240411004808 19))) = true := by decide +kernel
private theorem cert_L1_R2_pm2012_BASE : ckA 11 544 1 8 2 72 0xa8219821a7218721682167215821572184217421a321832173214321741154117311431142110731043104210411a7308730683067305830573084307430a7209720872068205820942084207420a32083207320a4109410841074105410a3108310731063104310a2108210721062104210321008700830073004300820072004200320041003100722072303120313 [] [] [(3, 39, 9, 3, 40, 9), (36, 2, 17, 37, 2, 20), (2, 67, 33, 2, 65, 33)] (.R 425 0xb8909067b05417ef50266e9417ce53f6ee5077edd057edd3f78dd0778dd3f76dd1200a1284e8d2a3e811124814506813004812b52692c36692a2e694320694706614506612800612f545d1a365d2f2c5d2f54592c54592c36592a36592a2e592a2e55233e49203e492338492030492030451824454210454406454206452f54312f16312012311812311106313200313100312f542d2a362d1b2c2d2a182d42102d2f102d20102d18102d0f2829410e29020e29203025182e25182625182425428a212030211b2c211826211824212f22211b22211b1221131221121221001221410e190f0819448c0d27380d20300d1c2e0d1c240d17120d077e094276093f76092b5e092a5e09255e092050090d5009173801123801153401203001152e01122e01092e010926010b180100180c0018000082f4007ef40078dc005e30005430002e30002c3000882c002c2c003624002e24002c2000781c007a18002e0c0078f6007ef0007eec00446c004268003e5c003c58003e480082fc0082f800548800528400548000547c00527800546c00526800545c00543000821c007e1c001e1c008214001e14001e1000870700890c008b080089080058a80056a400586c005048008a4400884400864000283c002624008a20008a0c00880c005008005000008916005cb3005aaf004ca2008d10008b080089080087080078dc005eb8005eb4005eac005ea800509c004e98005e94004c94004e7000366800385c00305c005e58003658002e58003454002e5400325000304c003848003048008444005e4400364400304400244400344000323c002c30002230003228008420006e1400300c00220c006608003000002e00002a00002600002400008f1b00810a0070e6006cde0060bf004896003a73003a6f003a6b003a6700286200285e00285a002856001c4e001c4a001c46001c42008f14008d1000890c008b080089080087080082fc0082f80080f80082f4007ef4007ef00084ec007eec007cec0088e8007ee4007ce40078dc0076dc0072dc0070d8006cd4006ed00074cc0074c80066c8006ac40064c40060bc005eb8005eb4005eac0058ac005ea80058a80056a400509c004e98005e94004c9400569000508c004e8c00548800488800528400648000608000548000508000547c00467c00447c00407c005278004e7000467000586c00546c00446c005668005468005268004268003668004060005e5c00545c00405c003e5c00385c00365c00345c00305c003c58003658003458002e58008654003454002e54002c5400325000304c005448003e48003848003048002e48008a4400884400844400364400304400244400864000344000323c00283c002838001e38005034004a34005e30005430004030003030002e30002c3000223000882c00402c00302c002c2c00222c00182c008228002828001e28001a28003624002e24002624002424001824008a20008420002c2000262000242000222000162000122000821c007e1c00781c001e1c001a1c00141c008218007a18001e18001418000e18008214007e14006e14001e14001a14000e14001c10000c10008e0c008c0c008a0c00880c00840c002e0c00240c00220c00180c00160c00120c00100c008408007608007408006e08006808006608006008005e08005608005408005008001a08007a04000e04000c04000a04000804007400006400006200005000004000003a00003800003600003400003000002e00002a00002600002400000400 3 39 9 3 40 9 (.R 199 0x4384092456090086080084080056084288094334092b3409432a09421609421009008808003408002a08001608001008022e5502182d447409175e090c5e091a54091554090b54094422094222090b22090822091a0009150009080009005e5c005e300074080054080022080004002f185d2f045d2f60312f0431118a09088a092a3e092a2e093a18092a18091118091106093a0009021801006030008a08003e08002e080018080016080010080006083040314540092a40091f40091740091140090c40090b4009084009034009006080004008003e08002e080c64e930068102068102247d02125d008a8000643000400c00240800120830188102188145068120064532403102242520180d12500900504800743000403000402c4506812806492012313004313a003132003120003120102d20002d410e1520300d000e1400822800821c00141c0082140082e400566800545400603000822800322800402400402000500c00300c001808000a08001800001600417ee52a2e81081281202e7d2b58692c54692a3455300631020631410c29190c29202e2528300d18180d056e090c30010b3001007ee400548000586800546800405c00303000302c003218001418006e1400600c0006083f6ee50c62c94530812a24812c2c692a2c692a2a69458e6120245d20005d2c54592a2c5528464920123118123120102d18102d203025203021191e190a1e19370e1530040d035009083601007edc008668008e6000545800464800404800404400643000623000223000542c003024003620003020006e1c001e1800500c001408000e08004000 36 2 17 37 2 20 (.R 2 0x8608004a08 2 67 33 2 65 33 (.L 18 0xd14090d0e090d0a09001a28001a1c001a14001a08001408000e08000a080d04290d041d0d04150a82090782090582090d4a09008208 2 13)))) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R0_pos3 : ckA 11 32 1 8 3 9 0x93214321a311931142110421072203120313 [] [(5, 2, 0), (2, 6, 0)] [] (.L 14 0x80a09001008000a08080c09050c09001018000e22001014000c14000e1000080c000c08000c04000600 2 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R0_pos1 : ckA 12 1056 1 8 3 10 0x93214321b311a311931142110421072203120313 [] [(5, 2, 0), (2, 6, 0)] [] (.L 15 0x90a09001208000a08090c09050c09001218001026000e1b001214000c1400101000080c000c08000e04000600 2 9) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R0_pos2 : ckA 12 544 1 8 3 9 0xa3214321b311a31142110421072203120313 [] [(5, 2, 0), (2, 6, 0)] [] (.L 14 0x80a09001008000a08080c09050c09001018000e22001014000c14000e1000080c000c08000c04000600 2 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R0_pos0 : ckA 13 2592 1 8 3 10 0xa3214321c311b311a31142110421072203120313 [] [(5, 2, 0), (2, 6, 0)] [] (.L 15 0x90a09001208000a08090c09050c09001218001026000e1b001214000c1400101000080c000c08000e04000600 2 9) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R1_pos3 : ckA 11 32 1 8 3 27 0xa73097308730683058308430a7209720872068205820a420942084208320931083104310821032100830082003100722072303120313 [] [(3, 19, 9), (20, 3, 9)] [] (.L 67 0xb32010b1e0100322c001e2c0f102d190c2d0f1c21193419192801003250001c20001620003418001618190651081e2d0e18210f06211a26190b1e19131c190e14191a06190f06190f280d19100d1a040d032809000c0c001418001828001820002a30002c54002808002800002e5b00305c00344c00284c002648002444001e2c001c2800322000326300204600122e00122a000e2200346400283c002638001e38002034001c30001a3000182000121c001014000e1000280c00100c000a0c003408000804001e00 0 11) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R1_pos1 : ckA 12 1056 1 8 3 29 0xb730a73097308730683058308430a7209720872068205820b420a420942084208320931083104310821032100830082003100722072303120313 [] [(3, 20, 9), (21, 3, 9)] [] (.L 65 0x1a1e2d00342c001e2c0f102d1a0c2d0f1c211a361900343c001c200016200036180016181a063d081e2d0e18210f06211b28190b1e19141c190e14191b06190f06191b2a0d0f2a0d1a100d001820002c30002e5800305f00326000365000284c002648001e2c001c2800342000386f00386b00386700224a00203f00203b00122e00122a000e22003668003654002a3c002838001e38002234001c30001a3000182000121c001418001014000e10002a0c00100c000c0c000a0c003808000804002000 11 26) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R1_pos2 : ckA 12 544 1 8 3 28 0xb821b7218721672157217421732173110731b720a720872068205820b4208420b32083208210721032100820072003100722072303120313 [] [(3, 17, 9), (18, 3, 9)] [] (.LM 46 0x2220110a2111062111341500344400220c1124691a36491a064511160d00364800160c1b0649111a2d0b240d00244400223400340c00326a00204600326000203c00100c002e62001c3e000e22003668002e58002c54002a5000284c001c3000242c001a2c001828001424001218003414001014000e1000360c00240c000c0c002608000804001a00 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R1_pos0 : ckA 13 2592 1 8 3 74 0xc821b821982187216821672158215721842174215421c321832173214321c41184115411c311931173114311421107310421c730b7308730683067305830573084307430c720b720a7209720872068205820c420b4209420842074205420b32083207320432084107410831073104310821072106210421032100870083007300820072004200320031002100722072303120313 [] [(3, 37, 9), (38, 3, 9)] [(3, 55, 0, 3, 54, 0)] (.R 618 0x38af53d4abd2326bd3d8c95460695374a0d452a0d45260d3d260d36260d15260d008c94006e94008a54006c4c005e4c00464c002a4c008c0c002a0c00260c158d15138d15138cf5377c95461095462c55462655032655468e4d458e4d3d8e4d368e4d474a4d2f4a4d25304d03304d2f0c4d252021131a19464a0d454a0d184a0d46480d45480d46460d45460d3d460d008ed8008e94008c94008a94007c94008c90008a90008c8c008a8c007a8c004a60008c58008a54008e4c008c4c008a4c007a4c004a4000263400480c00460c134b1d164b19134b19134b15134af5476ad93672d53d4abd4790954690954590953d90953e0c954806954706953d0495469091459091484a9148069146908d45908d3d908d484a8d48068d255e61461059451e5546105525064115383d135235152c21252e19244a0d234a0d3d040d36040d367209396a09034a090072d4009094005e94005e60004a5c008c5800383c005234002c20006c0c004a0c004a083982d53e5e95375e95484c953e06953706952f069548229146208d2f188d3d088d2f14612f0c6125225d253e5946105925344d25144d2f124d253c45250645253a412506411c203d2932352f06312534292f0629163a211d2021255e1925061936700d255e0d25340d24220d250609008ed40082d4007cbc006ebc009098005e60003e58005e4c00524c00344c004844003c44004640003a40003840003234003428005e24005e18007a1000700c005e0c00340c00060825072125071d488f19488f15488ef5040cf5477ad93872d93982d5477ad5417ad54178d53e06bd3706bd3e02bd4806991846951746954822912f4a8d48228d48208d46208d48188d254879254675253e692538612338612f22612f14611f1259293a4d233a4d29284d47124d2f124d1a124d254645244645243c452532452432452332451e32452320452f0645253a41233a411c3a411d2241480641460641295c35192e351922354806312f06312f06291a06291622251322252f06251f06251a06251d2021161221182e192f06193d0a11468e0d458e0d3d8e0d377c0d37740d2f4c0d1f4c0d1a4c0d024c0d243c0d23320d1e220d19220d18220d0c160d15120d13120d060e0d38040d264e09254e09034c0900182c00160c00140c007ad8007ad400282c00262c002628002c24002a24002624002a20007a14007a10002a0c00260c0082f40082f0003a58008c54003854003250008e4c008c4c003a4c00304c003a44003244003044003a4000384000383c00302800320c00300c000e0c008704008af4005274005070005264005060005250001c1c008b0f008d14008cf40056a40054a0005e94004c94004a7c00467000466000465c002e44008c40008a3c002e38002e34008c20002e18008c0c008a0c004e08005aaf0058ab00469e00469a004696009118008f18009114008f14008d10008b100087000090f4008ef40082f0007ad80072d80070d80072d4006cd4007cbc006ebc005cb4005cb0005ca4005e94004a90005e8c004a8c00488c004688004a7c004a70004670003a7000365c003e58003a4c00284c003c44009040003a4000224000383c00203c005c3400262c007c18007a18005e18007a14000c10007c0c007a0c00740c00200c000e0c000c0c006c08007c0400932300931f008512007f06007f020076fa0076f60076f20070ea0070e6006edb0068d60060bf0060bb00428a00407f00407b00407700407300406f00245200244e001a46001a42001a3e00911c009118008f18009114008f14008d14008d10008b100087040087000085000090f4008ef4008cf4008af40082f40082f00080f0007eec0082e40072e0007cdc0074dc008ed8007ad80072d80070d8007ad40078d40072d4006cd40070d00076cc0068cc006ac80066c4007cbc007abc006ebc005cb4005cb0005ca40056a40054a0005e98004e98005e94004e94004c94004a9000908c005e8c004a8c00488c004688004c7c004a7c004a78004878005274004a74004674004274005070004a70004670003a70004c68004a68003e68005264004a64004864004664003c64003a64005060004a60004660003860004a5c00465c00365c00325c00305c003e58003a58008c54003854002c54005250003250002c50008e4c008c4c00344c00304c002a4c00284c009044004644003a44003244003044002e44002c44002844002644009040008c40003840002240008a3c00203c002e38005c34005234002634002434002234001c34009030005e3000463000282c00262c00182c003428003028002628008e24002c24002a24002624002224008c20002a20002020001220001c1c007c18007a18005e18001a18000e18007a14001a14000c14007a10004610000c10000a1000920c00900c008e0c008c0c008a0c007c0c007a0c004c0c004a0c00460c00320c00300c002a0c00260c00220c00200c00180c00160c00140c00120c00100c000e0c000c0c007a08007008006c08006a08006408006008004e08004c08004a08007c04007404006e04005e04000e04000c04000a04006200004000 3 55 0 3 54 0 (.LM 9 0x7a0c3d6c0d3d5e0d3d4a0d2f460d007abc007a94005e8c006c0c 3)) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R2_pos3 : ckA 11 512 1 8 3 76 0xa821982187216821672158215721a4218421742164215421a32183217321632153214321a3119311731163115311431182117211421108310731082104219830a7308730683067305830573084307430a72087206820672058205720a42084207420642054208320732053204320831073106310531043108210721062105210421032100830082004200320031002100722072303120313 [] [(2, 30, 24), (32, 2, 24)] [] (.LM 683 0x9020485c214842212128212116214806212e0221485c0d2e020d0090b800908400425000422c005c0c005c04214721483eb9483cb94836b9488a8d483e8d483c8d483e85483c85483685210251210a2d2e100d2e7c05214605007cb8008a8c00907c00907800906c00422c005c20004214005c04004604004204002804001004000604217d212e0d21210d212e0cf9487e8d453c8d45368d487c7d48527d3e527d3e407d48047d48047945047948046d45046d21322d19182d2e1821210c15488a092364050312052e0c05230c05210c05140a05090a05080a050090a4007ca4007e8c007c8400428000407c008a78008a6c005c30003230005c18004618004218002814001214001014008a080064044804b9487ca53e40a53e3ca53f648d48048d45048d3f048d4804853e04853e047d20047d3e027d3e4079481a79451a794504793e0479481a6d451a6d45046d45006d2e34311934311a1a312e1e212e0419230419210419143015093015081c151f54091e54091f52091e5209481a09451a09480e09450e09480c09450c09327e051f5405450e01070401007ec8007c80005c7c00547c00467c005c78005478005278004678004278005c6c00466c00426c005c3c003c34003634003434003014001c14005c0c007e08007c08005208003e08001a08000e08000c08003e04000400021b153f7cc93e04a548048d3e08854804853e58813e08813e047d2e047d2a047d23047d294079451a793e04792e04792a0479230479210479451a6d2e046d23046d21046d2e043d1a36351e1c351b1c35021c352e042100041d1804150e04152e040d487c09293c091f3c094836090e36090d36090e2e09081e09031e094808093f08093e0809070809060809327c051f3c051e0405022e01007cc8005880005280003c38003638003014007c10005c08004208003c08003608003008002e08001e08001c08001008000e08000808000608078921067f212e61211e1b211b1b21040d210403210d9115488f150d8f15078915068515067f15237b15488d11458d11067f094886fd4586fd4286fd040cf93f7cc93e6ec9487cc13e02a52344852c04812904812a527d2e447d23447d2a047d293e792a047923047923046d023861051661212651010e5121384d2e443d2e383d02383d22303d2e2a3d1e38391b38390238391c1e391e1a390516391e36351a3635192c31181e2d021e21010e2148062114101d040c1d480e19450e19420e19080c153e0a1148940d078609457a09437a093f72092954092154092e40092140091f40091e40091b40091840091740090f40090440090340091c3c091b3c09173c09060a09040a09488605487c05437c053e7005326e05295405024001203801173001005c080066b800121400120c001204007ce0007cdc007ccc007cc0007cb8007cb0002824002624002820007c14002814007c10007c040086fc0086f80086f400305000384c002e4c00383c00303c003638002e38003634003024008604000e04009114008d10008d0c0090f8004a7000486c004a6000485c00182000162000901c008a1c00881c00861c00841c00161c00161400911b009320004e94004c9000527c002a3c002c30002a2c00529f00509b009524009520009110008d10008b100090fc008afc0088fc0086fc0084fc007ce0007ca40054a40054a0008a8c007a8c00648c005484005c70003c70005c6c00466c00386c005c6800366800426400346400325800325400384c009034008e34003634002624009020001c2000182000162000881c00861c00841c007e18007c18007c14007e10000c1000900c004608007e04007c04006e0400540400300000972b0081120074fe0072e30056ab00448e003a73003a6f003a6b003a6700952400952000932000931c00911c009118009114008f14008d14009110008d10008b1000910c008d0c008b0c008d08008b080087080085040083000090fc008afc0088fc0086fc0084fc0090f80086f8007ef8008af40086f40084f4007cf4007af00078ec0080e80076e8007ee4007ce0007cdc007adc006ed8006cd4006ad0007ccc006ec80074c40068c40090c0007cc0006ebc0090b8007cb80066b80060b80062b4007cb0007ca40054a40054a0004e94004c90008a8c007a8c00648c005c88004688005484004684004484005c80005280004280005c7c00547c00527c00467c00447c00427c00407c005c78004678004278004078003e78005c70004a70004270004070003e70003c70005c6c00486c00466c00426c00406c003c6c00386c005c68003668004264003464004a6000446000406000386000485c00405c003c5c00305c003258005c54003254004250003050002e4c00284c00264800244400224000403c00383c00303c002a3c00283c003c38003638002e38001e38009034008e34008a34003434001c34003230002c30001a30002a2c001e2c001c2c00182c002028001628003024002824002624009020002820001e20001c2000182000162000901c008a1c00881c00861c00841c00161c00101c009018008a18008418007e18007c18001018000e18007c14001414001214001014000c14009010007e10007c10004210004010000e10000c10000a1000960c00940c00900c00400c001e0c00120c00100c008a08007e08007c08007a08007208006008005e08005c08005808005608005408005208004608004008003c08000c08000a08000808009004008804008604007e04007c04007204007004006e04006404005404005204000e04000c04000a04000804000604000404005a00004000003a00003800003600003000002e00000400 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R2_pos1 : ckA 12 1088 1 9 3 70 0xb921a921982179217821692159215821b421942184215421b321932183214321b311a311831143119211821142110931083109210421a930b830983079307830693068305930583094308430b820a820982079206920682059205820b420a4209420842054209320832043209310831043109210821042103210092004200320031002100822082303120313 [] [(2, 24, 27), (26, 2, 27)] [] (.LM 640 0x8020405821403e21403c214036212c1e211f1e211e1e211b1e212c02210080b000807c00807800806c00583c003e3c003c3c00363c0058041e03011b03014032b14030b14002b140327d40307d40027d40327940307940326d40306d2c023d1f023d1e023d1b023d1f02212c70051e3e051b3e050070b0008064008060005804003e04003c04003604001e040010041b71011e3f012c0d011e0d011b0d012c0ce140727d407065404a65384a65383465400465407061404861384861400461407c091f60052c0c051f0c051e0c051b0c050f0a05080a0500809400709400809000709000727c00706c003464004860005818003e18003c18003618001e14001014007c08006004244b0140709538349538309538349139607d40047d39047d40047940046d38046d3804651a0465380265244a613834613804612c18211f18212c04191f04191e04191b04190f24150816154070093e7009195009185009194a09184a09400e093e0e09400c093e0c093072051950050072c0007068005864005064003e64003c64005860005060004a60003e60003c6000366000583c003e3c005830003e30002414001614008008007208007008004a08003208000e08000c080032043970c138049538089138086d3854693808693804652c04652804651f04651e04652534613804612c04612804611f04611e04611b04612c043d1f043d2c04311f04312c04211f04211204150b04152404114070092530091930090b28090f22090b22090818094008093908093808090708090608093070051930051804050070c0005468004a68003c3c00282c002414007010005808003c08003608003008002808002408002208001808001608001008000e08000808088501077b010673012c5d01040d01040301077af90676f90672f9407ef53e7ef50672ed4078e53e78e53b78e53e66e1040ce13e6ecd3970c13866c14070b93802953802911f3a6d2a0469250469284a652c3a651f3a651e3a652804652532612804611f04611e0461022a490514491e2c3d1b1c3d111c3d010e3d1b2a392c3a312c2a31022a311d24312c2031142a2d022a2d15182d05142d1218290f1821021821010e214206214006210f101d040c1d400e193e0e193b0e19080c15380a1142880d0778093e6e093c6e09396a092550092450091e3e091e3a092c34091e34091d34091b34091934091834091434091234091134090f34090c3409043409153009143009113009060a09040a094078054070053c70053868053066052550050058080062b00070d00070cc0070c40070b80070b00070a8001e20007014001e140070100070040078e40078e00078dc00243c00223c002a38002238002a3000243000282c00222c007804000e040085000080f8007ef4007ef00080e000425400405000424800404400801c007c1c007a1c00781c00761c00141c0014140085030084ff00870800468400448000607c003a68004a64003e3000203000202800842000840c003e08004e97004c93004e8f004c8b003a7e00890c0089080087040085040080f4007ef4007cf4007eec0078ec0080e4007ce4007ae40078e40076e40072e00078dc0070d000509c005098007094005094007090005090003e78005874003e74003c74003a70005854003054002a50002640002c3c002a38001e3800182c001620007a1c00781c00761c007218007018007014007210000c10007204007004006604005004008b13007d060074f60074f20074ee006ce6006ce2006cde006ad30064ce0052a3003272002e5b002e57002e53002e4f001a3e001a3a00123200122e00890c0089080087080087040085040085000080fc0080f8007ef80080f4007ef4007cf40080f0007ef0007cf0007eec007cec0078ec0080e4007ce4007ae40078e40076e40080e0007ce00078e00072e0007cdc0078dc0076dc0074d80072d40070d0007ccc0070cc006ecc0070c40066c0006cbc0064bc0080b80070b80066b40080b00070b00062b0005cb0005eac0070a800509c005098007094005094007090005090004a9000468400448000607c003e78005874003e74003c74003a70003e6c003a6c005868004a68004868003c68003a68003668005864005064004a64003e64003c64003a64003664003464005860004860003e60003c60003660003460003260003c58005854004254003654003254003054004050003450003050002a50004248003a48003448002a4800404400344400304400584000264000363c00343c00243c00223c002238001e38003430002a30002430002030001e3000282c00222c00182c002028001828001628001a24001424008420008020001e2000182000162000801c007c1c007a1c00781c00761c00141c00101c008018007c18007618007218007018001018000e18007014001214001014000c14008010007210007010004810003610003410000e10000c10000a10008a0c00880c00840c00800c00100c007c08007208007008006e08006a08005c08005a08005808005408005208005008004a08004808003e08003c08003a08003408003008000c08000a08000808008004007a04007804007204007004006a04006804006604006004005004004a04004804000e04000c04000a04000804000404005600002e00 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R2_pos2 : ckA 12 1056 1 9 3 39 0xb921a9219821792159219421b32193214321b311a311831143119211821142110831092108210421b820982079207820682059209420932019809210098009200320031002100822082303120313 [] [(2, 14, 27), (15, 2, 27)] [] (.L 116 0x193021003220003020183e21192821190a21003e60003250003050003e20002820001014002808140a211f0221192a15142a150814151402090814050a0a05002a140014140004040a2015150215153e05022405003e54002014002804002404150c7d150c15100c15143005123005120c05002a18002418002018003004150419120419100419184005004060000c08203e61060809003e60002228002a080022080020080008081f3661012c51151e09111e09101e09041e09163805003858003254003e70003e6c003e64003e0400427c00448400468b00488c00304800240800224a004a90002240000c10004c97003c82003a7300346e001a4200407c003660003260003c5c00345c003658003050002c50002a50002e4c002a3c00223c00203c001a3000182c00202800162400142000121c003e18000c14001e10004c0c000e0c002c08001e08004004003a04003804000c04000a04002600 8 25) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R2_pos0 : ckA 13 2208 1 10 3 40 0xca21ba21a9218a215a21a421c321a3214321c311b31193114311a2119211421109310a2109210421c920a9208a207a20792069205a20a420a3201a90a2100a900a200320031002100922092303120313 [] [(2, 14, 30), (15, 2, 30)] [] (.L 116 0x1a32210034200032201940211a2a211a0a21004064003454003254004020002a20001014002a08150a212002211a2c15152c150814151502090814050a0a05002c140014140004040a2015160215164005022605004058002014002a04002604160c81160c15100c15153205133205130c05002c18002618002018003204160419130419100419194205004264000c08214065060809004064002428002c08002408002008000808203865012e55161e09121e09101e09041e09173a05003a5c00345800407400407000406800400400448000468800488f004a9000324c00260800244e004c94002444000c10004e9b003e86003c77003672001a46004280003864003464003e6000366000385c003254002e54002c54003050002c3c00243c00203c001a3000182c00202800162400142000121c004018000c14001e10004e0c000e0c002e08001e08004204003c04003a04000c04000a04002800 8 26) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R3_pos3 : ckA 11 512 1 8 3 12 0xa73087306830682058208420832082100820072207230312 [] [(7, 0, 17), (0, 8, 20)] [] (.L 16 0x90e01001200000e0009100107100100121c00142400162b00122000101c000e18000c14000a1000080c000608001604 0 9) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R3_pos1 : ckA 12 1088 1 9 3 13 0xb830983079306930692059209420932092100920082208230312 [] [(7, 0, 17), (0, 8, 20)] [] (.L 17 0x90e01001200000e0009100107100100121c00142700162800182f00122000101c000e18000c14000a1000080c000608001804 0 9) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R3_pos2 : ckA 12 1056 1 9 3 13 0xb830983079307920692059209420932092100920082208230312 [] [(8, 0, 20), (0, 9, 23)] [] (.L 17 0xa10010014000010000a120108120100142000162800182f000e22001424001220000e18000c14000a1000080c000608001804 0 10) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R3_pos0 : ckA 13 2208 1 10 3 14 0xc930a9308a307a307a206a205a20a420a320a2100a20092209230312 [] [(8, 0, 20), (0, 9, 23)] [] (.L 18 0xa10010014000010000a120108120100142000162b00182c001a33000e22001424001220000e18000c14000a1000080c000608001a04 0 10) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R4_pos3 : ckA 11 512 1 8 3 11 0xa7308730683068205820842083208210082007220723 [] [(6, 0, 17), (0, 7, 20)] [] (.L 16 0x80c01001000000c00080e01060e0100101800122000142700101c000e18000c14000a1000080c000608000404001400 0 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R4_pos1 : ckA 12 1088 1 9 3 12 0xb83098307930693069205920942093209210092008220823 [] [(6, 0, 17), (0, 7, 20)] [] (.L 17 0x80c01001000000c00080e01060e0100101800122300142400162b00101c000e18000c14000a1000080c000608000404001600 0 8) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R4_pos2 : ckA 12 1056 1 9 3 12 0xb83098307930792069205920942093209210092008220823 [] [(7, 0, 20), (0, 8, 23)] [] (.L 17 0x90e01001200000e0009100107100100121c00142400162b000c1e00122000101c000c14000a1000080c000608000404001600 0 9) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R4_pos0 : ckA 13 2208 1 10 3 13 0xc930a9308a307a307a206a205a20a420a320a2100a2009220923 [] [(7, 0, 20), (0, 8, 23)] [] (.L 18 0x90e01001200000e0009100107100100121c00142700162800182f000c1e00122000101c000c14000a1000080c000608000404001800 0 9) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R5_pos3 : ckA 11 512 1 8 3 82 0xa8219821a721972187216821672158215721a4218421742164215421a32183217321632153214321a4118411741164115411a31193117311631153114311421107310421a730873068306730583057308430743064305430a72097208720682067205820a4209420842074206420542083207320532043207410831073106310531043108210721062105210421032100820072004200320031002100722072303120313 [] [(74, 2, 33), (2, 76, 33)] [(3, 36, 9, 3, 37, 9)] (.R 434 0xa87291b1929040d290403292799250d99254f97254e97254c97250e97250d97250791254995212695191a95191795191787194a8f0d468f0d040d091a7905418ef11a7af1078ed94784d90784d94982d94782d94904d94602990304952858850244854a2e69492e69293a55293a4d29284d2750492838492928491c3a391d1e394b10394910394b06394906391b38351a18351a2e31295c29192c29191e294a16294b9e21499e210a161d040c1d4a0e19273611420a11243c0d1e1e0d0ea00903a0090e9a095098094f98094e98094d98094998090e98090d9809039809078e09498209478209285c09225c09044a09040a094a8e05468e054a8405478405468405426e050084dc0084d8008414008410008404008f0c008f08008f04003854003a4c00304c003848003a3c00323c003838003834008e0400992400952000951c00951800950800527400507000526400506000525000504c00943000942c00941c00921c00901c008e1c00161c00980800992b009d30009b30009d2c009d240056a40058a00054a0009c34009430002e3000942c002c2c002c28005aaf0058ab00a13800a13400a130009f30009f2c009f2400952000932000950c00910c008f0c008d0c0082f00084dc005cb4005cb0005ca4005ca0005c88003a7000386c008c68007a6800386800366800945c00925c00865c00345c003458003a54003a4c003848003c3c00a038009e38009c38009a38009838009e34009834009634003834003630008628005c28009e2000962000901c008e1c00841c00341c008418008414003810003610003410000c1000980c001c0c004a0800840400a343009b3e008922007d0e0072f60070df005ebb004696003e7b003e77003e73003e6f003e6b00a13800a134009d3400a130009f30009d30009b30009f2c009d2c009b2c00992c009f24009d2400992400972400952400952000932000951c009518009318008f18008d14008b1000950c00910c008f0c008d0c009508008f08008d08009304008f04008d040085040083000080fc0088f8007ef8008ef00082f0007af00078ec0076e80074e40084dc0092d80084d80082d8006cd4006ad00072cc0068cc007cc80066c8006cc40064c0005cb4005cb0005ca40056a4005ca00058a00054a00052a000989c00509c009498009298004e98005c88004688005884005084004484004480004878005274004074005070004270003a70004e6c00386c009468009268003868003668005264003a6400506000945c00925c00345c003458003258005254003a5400385400525000504c00304c002a4c00284c004e48002848002648002444002240003a3c00323c00283c00a038009e38009c38009a38009838009638009238003838002638001e38009e34009c34009834009634009234003634003434002434001c34009430003430002e30001a3000942c002c2c001c2c00182c009428008628005c28005228002a28002628002428002028001e28001628001e24009e20009620009220001c2000941c00921c00901c008e1c00841c00161c00141c009418008418000e18008414001414000c14009410008410004e10004a10004210003810003610003410000e10000c10000a1000a20c00a00c009e0c00980c00960c00920c001e0c001c0c00120c00100c009808009408009208008208006c08006208005e08005c08005008004e08004a08001408000a08000808009404009004008e04008c04008604008404007a04007004006e04004c04001404000e04000c04000a04000804000404006000003e00 3 36 9 3 37 9 (.LM 130 0x2408125009124e09121a09121409002428005008004e08001a080238a11238290d9e090d9c091c92092842091c42092736090d3609282609009270003828009e08009c080042080036080026084934710a16714904691c342d1a182d1c2a292792091a2e094f1c094e1c09131c091314092708092108091c08091b08091a080900929c009268004e48003430002a28002628003608003408002e08001c080014080008081a6d25494c9d491a71491a692750491a36311b1a311552291352291b94091a94091794090a94090494091792091a0e090a0e09040e090e06090a0209040209029405009298006c6800925c00525400504c005048003834003634003434005228009408000e08000608048529268d251a8d25178d251a83251a6d051a84d91a0ed9491a71462e6942086929265528524d2852492926491b38351a38351c1c351c1c2d2932294f92094e92094a92090e92090d9209079209034a090092d8008c98008268008c5c00524c003838003228006c1c008410004a0c009208000e08000608 2)) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R5_pos1 : ckA 12 1088 1 9 3 72 0xb921a921b821982179217821692159215821b421942184215421b321932183214321b41194115411b311a31183114311421108310421b8309830793078305930583094308430b820a8209820792078205920b420a42094208420542093208320532043201980941084109310831043109210821052104210321009200820042003200410031002100822082303120313 [] [(64, 2, 36), (2, 65, 36)] [(3, 35, 9, 3, 36, 9), (31, 1, 17, 33, 1, 23), (31, 2, 17, 33, 2, 23)] (.R 455 0xb7501077501040f010403010e84fd087cfd067cfd3f80f9407ae9040ee5357ac53d72c53d70c50f0491030491275281255281024281390071274a4d28384d26384d28284d284c452838452638452624453d063d4212393f12394206393f063926562d192c2d191e2d40182d0110293d06293a0629428a253f8a250b1821040e2140101d3d101d4010193f1019390a113d8c0d233a0d1d1e0d0f8c090e8c090a8c09038c090e88094686090e86090a86090386094682094482094382093f82090f82090e82090d82090a82090382093e7a09087a093f70093d7009275609255609215609224809154809044809070a09040a09407a054072053d7205356c05396405285605395e010072c80072c40072bc002828007214007210007204007ae8007ae4007ae000385000364c00384400304400383c00323c007a1c007a040010040087040082fc0080f80080f40080e4004c70004a6c004c64004a60004c50004a4c004c48004a44008234008034008030008020007e20007c20007a2000182000820800870700870300890c008b08008904008afc00529c005098005294004e9400507000505000483c008838008638008234008034002e34008030002c30002c2c008628008a2400860c0048080089160054a300529f004492008d10008d0c008b08008908008708008d040080f8007ef8008cf4007cf40080f00080e8007ce8007ae8007ae00072c8006ac40056a80056a40056a000569c00569800569400568400448400345c00345800384c00384400244400823c007a3c003a3c008c38008438007e3800742c00562c00282c007a28007428008424007c20007a2000741c00721c007c18007a18007214000e10007a0c00740c001c0c007404007204006c04005604008f1b007f0a0076fa0076f60076f2006eea006ee6006ee20068da0068d60066cb0060c60058af003e86003c77003c73003c6f003c6b00204a00204600163e00163a008d10008d0c00890c008b08008908008708008d04008904008704008afc0084fc0082fc0080fc0080f8007ef8008cf40080f4007cf40080f0007ef00080e8007ce8007ae80080e4007ae4007ee0007ae00078e00076dc0080d4007ad4006cd40072c80072c40070c4006ac40068c0006ebc0060bc0062b8005eb40056a80056a40056a000569c00529c00509c005698005098005694005294004e94004c94004888005684004484005280004e80004a8000428000507c004e7c004674005070004c70003e70004a6c004c64003864004a6000345c003458003258004854004454004254005050004c50003850004e4c004c4c004a4c00384c00364c00284c004c48002848004a44003044002644002444008c3c00823c007a3c00383c00323c00243c008c38008838008638008438008238007e38002238008234008034002e34002a34008030002c30001a3000802c00742c00562c004c2c00282c00262c00222c00202c001e2c00182c008c28008628008228007a28007428002828001e28008a24008424007e24001c24008020007e20007c20007a2000182000162000142000801c007a1c00741c00721c00161c00101c008018007e18007c18007a18001018007214001614000e14008010007210004810004410004210004010001010000e10000a10008e0c008c0c008a0c00860c00840c00820c007e0c007a0c00740c001e0c001c0c00140c00120c008208008008007e08007408007208007008006208005c08005808005608004e08004a08004808004408002a08001608000e08000a08000808008004007c04007a04007404007204006c04006a04006604006404006204005604005004001604001004000e04000c04000a04000804000604000404005e00005a00003c00003800 3 35 9 3 36 9 (.R 136 0x134a091f5005004a080050040138a10128a1274009254009252209147a051474051c6a05006a70007a50007450004008002208003804002804351e71011e713d14513a14510114513d0e513a0e513a7a2914161d111c091316091116092008090f7a050a7a05006a70004e4c007a3c006a3c00282c00262c00222c007a28007428007a08007208001c08001a08001608000e08000c08000808001e040014040004040a04f50a04e91c62d527504d284c4d3d043d35043d01043d144c2d134c2d114c2d021e293d04290104293d80093a80093980093580090d80090b80090780090480093a7c093562090162090f48090b10090710090610090410090f06090e06090a06093a02090b0209070209040209028005316a050f06050a0605030405006ac400627000504c004c4c004a4400483c004c2c008008007c08001008000c08000608047301357ac51c72c539088928224d26224d284c45254c4524063d26322d407e093e7e090e7e09087e09067e09034809007ac4007270004c4400322c00721000480c007e08001e08001a08001408001008000608 31 1 17 33 1 23 (.R 6 0x1f4e09004e08210219272609002608004204 31 2 17 33 2 23 (.LM 44 0x4218068085067a85008018008084007a84008054002a04401a853d0e85014455401a55400455227205220405150405007288008054004454004234002a3400421c004210004408002a08004404002a043904890104894004853d048540045501045521043515043521041d210419210219210411224209154209210405004254004208 6)))) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R5_pos2 : ckA 12 1056 1 9 3 68 0xb921a921b821a8219821792178216921682159215821942184215421b321932183214321b311a3118311421108310421b83098307930783059305830943084307430b820a8209820792078205920b420a420942084207420542093208320432093108310731043109210821072106210421032100920082004200320031002100822082303120313 [] [(60, 2, 36), (2, 62, 36)] [(3, 33, 9, 3, 34, 9)] (.R 347 0xa6af11818f1040cf10c04f10402f10d7ced417aed407aed3e7aed0e7aed0d7aed3c70d5040cd1030489245079023e792534492526491e22492348452432451e32452526451934391a1e393d10393b10393d06393b0639183235255429162829161e293c16293d82213b82213c0e19233011340a1121360d1b1e0d0e84090384090e7e09427c09417c09407c093f7c093b7c090e7c090d7c090c7c09037c093b66092454091f5409044409040a093c70053c68053868053460050068c00068140068100068040070d40070d0003448002a4800324400343c002c3c003238003234007004007cec0074e00078d0004a68004864004a58004854004a4c004848007c3000781c00161c007c08007cf3007ceb0082f80080f8007ef80082f40080f40082ec0080ec004e94005090004c90008238008038007e38007c38008234008034007c3400782c00282c002828008220007c0c004408007f0600529f00509b00408a0085000084fc0080fc0084f80082f80080f80082f40080f4007ef4007cf40074dc0078d40070d40068c00054a40054a000549400549000547c00407c003464003260002e5000344800264800324400264400244400363c008438007a38007638001e38008234008034007a34003234001c34007c30003030006a28005428007a20006818006814003010000c10001c0c00680400870b0072f60072ee006ce2006cde0064d60064d20062c30056ab003a7e00386f00386b00386700386300385f00204e00204a00204600143e00143a0014360014320085000084fc0080fc0084f80082f80080f8007ef80082f40080f4007ef4007cf40082ec0080ec007cec007aec0078ec0078e00074e00074dc0072dc0078d40070d40078d00070d00076cc006ecc006cc80068c00066bc0064b8005eb4005cb00054a40054a0005494004e94005490005090004c90004a9000488c00547c00407c005078004878003e7800426c004a68003a68004864003c64003464004660003260004a58003458004854002e50002c50004a4c004848003c48002a4800264800464400264400244400343c002c3c00263c008438008238008038007e38007c38007a38007638003238002438001e38008234008034007c34007a34007634003034002234001c34007c3000783000782c00282c007828006a28005428004a28002428002028001e28001628001e24008220007a20007620001c2000781c00161c007818006818000e18006814001414000c14007810006810004610004410003c10003010000c10000a1000860c00840c00820c007c0c007a0c00760c001e0c001c0c00120c00100c007c08007808007608006608005a08005608005408004808004608004408001408000a08000808007804007004006a04006804006204006004001404000e04000c04000a04000804000404005800003800 3 33 9 3 34 9 (.LM 70 0x2208022445114809114609123c09111a09003c48004808004608001a081e04490d82090d8009243c092330090d3009242409008208008008003c08003008002408411c09401c09121c091214092308091e0809180809004644002428003008001c08001408000808234845124a291878090a78090478090e06090a0209040209027805004848004844003034004a280078080006080468f1244a49244a45252445183235191c35252c294176094076093c76090e76090d7609034409004a48003238002c2800681000440c007608000608 2)) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_R5_pos0 : ckA 13 2208 1 10 3 78 0xca21ba21c921a9218a2189217a216a2169215a215921a421942184215421c321a321932183214321c411a4115411c311b311931183114311421109310421c930a9308a3089305a305930a4309430c920b920a9208a2089205a20c420b420a4209420742064205420a32093206320532043201a90a4109410a31093104310a21092106210421032100a20092004200320031002100922092303120313 [] [(70, 2, 39), (2, 71, 39)] [(3, 37, 9, 3, 38, 9), (33, 1, 17, 35, 1, 26), (33, 2, 17, 35, 2, 26)] (.R 603 0x67d1d0a7d19067d191c1919040d190403190d91150c8d01478b011a8901168901448301167d01067d012677011a0f014784f94684f94084f9040cf5478af14704f12678ed0c66ed3884d10784d1427ad1177ad1077ad14278d14078d14704d10c8ccd467acd0c7acd3d68cd0c04cd4704b54104b54004b54102b53d02b52248991c48991748990e04990304993c048d3c5a89345a892956892756892d46890246893d0079442c6926365d24365d23365d3d0c5d294e492a3c49283c492a26492a50412a3c41283c41282241420639481035451035480635450635285a29192a29191c29461629010e254206253e0625489621459621172a19460e19420e19400e192d0a194704191736113d0a1142980d253e0d1f1c0d0e98090d98090998090398090d94094c92090d92090992090392094c8e094a8e09498e09458e090e8e090d8e090c8e09098e09038e09457809427809417809407809295a09275a09235a09244c09144c09044c09060a09040a09468405418405408405467a05427a05417a05407a053872053d6a052a5a053d6201007ad4007ad0007ac4002624007a14007a10007a040084f80084f40084f0003c4c003a48003c40003040003c38003238008418008404000e0400931c008f14008908008904008f00008d00008900008cf4008ef0008cec005078004e74005064004e6000504c004e48005044004e40008e30008c1c00841c00801c00161c008e0800931f00931b00931300952400972000951c0097140056a40054a000569c00529c00809800789800769800488800547800487000486c00485c00544c004c38009434009234008c2c002a2c002a28009224009620002a1800920c004c0800952e0058ab0056a700489a00992800992400972000952000932000991c009908008904008504008f00008d00008b00008900008500008300008ef8008cf80084f80080f8008ef00084f0008cec0078ec007ad40070d00068cc007ab4005ab0005aac005aa8005aa4005aa0005a9c007898004c90005a8c00488c004c70004870004670004c6c00486c00466c00386800465c008858007c58003458003454003c48003c40002240008e38008438003e38009834009034008a34008e30008030007a30007630003830007c28005a28002628008424007c2400902000841c00801c007a1c00341c007c18007a18005a18007a14003810003610003410000c1000840c007c0c001a0c007608006608007c04007a04007204005a04009b33008722008716007f0a007f06007f020074fa0074f60074f20074ee006ee6006ee2006cd70064d20064ce005cb700428e00407f00407b00407700407300406f00406b001e46001e4200143a00143600143200992800992400952400972000952000932000991c00951c00931c009714009114008f14008d14009908008f08008d08008908008904008704008504008f00008d00008b00008900008500008300008ef8008cf80084f80080f8008cf40084f40082f40080f4008ef0008af00084f00082f00080f0008cec0080ec0078ec007ee8008ce00084e00072e0007ad40080d0007ad00078d00070d00080cc007acc0076cc0068cc006ec80074c40064c40068c00062bc0082b40080b4007ab40078b40068b4005ab0005aac005aa8005aa40056a40054a4005aa00054a0005a9c00569c00529c00509c008098007898007698004c9000768c005a8c00488c007688006688005688005288004e88004c88004888004688005484005284004a7c005478005078004278004e74008e70004c70004870004670004c6c00486c00466c008868003868005064003c64004e60008e5c008c5c004c5c00485c00465c00365c008858003458003454003254002e54004c5000485000465000544c00504c003c4c005248005048004e48003c48003a48002648005044002644004e40003040002440002240009838008e38008438003c38003238002238009834009434009234009034008e34008a34002034008e30008c30008030007a30007630002830008c2c002a2c008c28007c28005a28005028002628002428002028001e28001c28001628009824009224008e24008424007c24002624001c24009620009020008a20001a20008c1c00841c00801c007a1c00161c00121c008e18008c18008418008018007c18007a18005a18001418000e18007a14005a14001414000c14008c10007a10004c10004810004610004410003810003610003410002e10000c10000a10009a0c00980c00960c00920c00900c008e0c008a0c00840c007c0c001c0c001a0c00120c00100c008e08008c08008a08008208008008007c08007a08007808007608006808006608006008005c08005a08005208004e08004c08004808002808001408000c08000a08000808008c04008404008204008004007c04007a04007204007004006c04006a04006804005a04005404001404000e04000c04000a04000804000604000404006200005e00004000003c00 3 37 9 3 38 9 (.R 206 0x3b4c89404c7147047147045d124e09224c091c4c09174c09215405004c88004c70004c5c004e08005404013ca90126a926048926047126045d294409274409272009138405137c051e7005007078008070008e5c00844c007c4c004408003808002e08002008003c040026041c691d17691d1c69011c6701381c79011c7940347147047147045d42124d3e124d01124d420c4d3e0c4d3e8425131419470419064c09101a091214091014092208091c08091708090e8405098405008d00008cec00768800707800687000667000806800685c005248008438007038008030007630002628002428002028008424007c24004c18007a08003808002e08001a08001808001408000c08000808001c040012040004040905091a69014605011c05010c05010904f92266ed4604ed0c04ed1e68e11c04d11704d12268cd1c04cd2954492a5049420439380439010439135029125029105029021c25420425010425260419428c093e8c093d8c09388c091c8c09178c090c8c090a8c09068c09048c093868090168090e4c090e06090d06090906093e02090a0209060209040209028c053470050e06050906050304050070d00080b4006888006878006868005448005048004e40004c38008c30005028008c08000608047b192d83012378ed2278ed3884d1227ad11e7ad11c7ad11a7ad1177ad14778d11a0ed11c7acd4704b53d08913d088d3d08893d0871402c693d08693d085d2a20492820492a5041275041260639283229478a09468a090d8a09477809034c09008ef0008ed00084d00082b400788c007888007a7800805800504000322800681c007a10004c0c008a08001c08001808001208000608 33 1 17 35 1 26 (.R 5 0x215209005208292409002408004604 33 2 17 35 2 26 (.L 100 0x4780b54738b54004b5408e09008f000080ec008eb400768c005a70473901470d011c7ab5470cb53b8c8d408c71464671405a19400219473809408c05405a05462805000c04001418002a28002e57007ab4008c8c008e70005a70008e5c008c50008e18005a18005a040028043d46b50146b546188d3b188d2d46714618714018714704712d047147045d0148514618514604511c46313b44312d46194704191c4609174609064609247a05237a05240405140405003830007a90007a8c00467000465c008c50004850008c300080300076300046300044300028300046180046100048080028080048040028043d049101049146048d3d048d2d048d23047123045d46045101045123043122043114043123041923041124460922460914460923040500768c004650004608 45 71)))) = true := by decide +kernel
private theorem cert_L1_R2_pm3012_BASE : ckA 11 544 1 8 3 81 0xa8219821a72187216821672158215721842174215421a321832173214321a4119411841174115411a311931173114311421108310731072104219830a73097308730683067305830573084307430a720972087206820672058205720a4209420842074206420542083207320532043208410741064108310731063104310821072106210421032100830073008200720042003200410031002100722072303120313 [] [] [(3, 40, 9, 3, 41, 9), (3, 60, 0, 3, 59, 0), (36, 1, 17, 38, 1, 20), (36, 2, 17, 38, 2, 20), (2, 35, 24, 2, 37, 24), (2, 76, 33, 2, 74, 33)] (.R 706 0xf9921336f211d951d1a951d1a8b1d479115040f114a8f0d4490fd1d82fd4a8ef94874f90774f94190e93f90e90890e90790e94f88e94888e91188e90a88e90888e90788e90388e94886e94786e93b88e14474e13b72e13a72e14888dd3f76d91d4ed54402b53b02b53360ad4502ad4402ad3b02ad294e994e2099024c954e20952950853362812d5681314e811934814e20814b20814400814a3475336271314e71332271312271051c71450e71440e71440071203a692b38652d56612c545d2d405d2b405d1c405d2d305d2a3e592d56512d40512b40512b2a512a3e4d2b2a4d3362452138454506454406452640412540412340411f4041202241251e41231e41051c414b12414a12414812414b06414a0641480641253e3d233e3d1e3e3d20223d1c22392d60352b60351c32351c22354506311006312b402d20282d2b182d4806294506294406294b9c254a9c25489c252640252536252020251814251814211c321d15141d11141d48101d3e101d3e0a1d2d0a1d2b0a1d2a0a1d11061d2d60152b6015090e153e02150b02151c4011440a114a9e0d489e0d449e0d3c8a0d3c820d28420d21220d1c220d07100d05020d0890094b86094886094786092d60092b60092660094476052d60052b60054470011138010076d800181400180c0018040016040088ec0088e80088e00088dc0088cc005630002a30002830009c2c00282c003028002a28002e24008814003014002a1400281400881000880400911400911000910c004060003e5c003e58003854004050003650003e4c004044003844004040003e40003e3c00383000362400901c00380c00100c001004009f28009d2800992000952000951c00951000950c00950400568000547c00567000546c00566000545c00565400545000944000563000542c009424009420009020007e20007c20001c20001c1400940c00992b009b30009d2c009d28009d20005aac0058a8005a80004e74005a60005244009c40009c3c00983c003238003234009c2400321c009c0c005208009b3a005eb7005cb3004ea6009f34009d2c009b2c00992c009f28009f20009d2000951c00911c009114008f14009f1000950c00910c009504009104009efc0082fc0088ec007eec0082e8007ee80076e80076d80066c00060bc0060b80088b40060b4008aac0088ac0060ac0052a0006a9c00629c00529c00509c006098004e98004a8000468000407c003e78008e74008274006a74004e74004c74004a74009468008a68003a68004864004064003a6400405c003e58004050003050002a50003e4c002a4c008a44008844006244004244009640009040004040003040002240009c3c00903c003e3c002e3c00223c00203c006034003034002830002030009028008a28008828009624009024009020008820003a20008a1c00881c00741c008218007e18008814006014004010003a10000e1000900c008a0c00880c00820c00200c00100c008a0400880400820400600400380000220000a13f00932e008d22008d1e00851600851200850e007b06007b02007afe007afa0078ef0072ea0064c70064c300489a00448700448300447f00447b00447700245600245200244e001a46001a42001a3e009f34009b30009d2c009b2c00992c009f28009d28009f20009d2000992000952000951c00931c00911c009114008f14009f1000951000911000970c00950c00910c008f0c008d080095040091040090fc0088fc0082fc0080fc0090f8008ef8008af00082f00088ec0080ec007eec008ee80088e80086e80082e8007ee8007ce80076e8007ae40076e40074e40084e00076e00074e00072e00090dc0088dc0086d80076d80074d8006cd40070d00090cc0088cc007ecc006ecc0066c40066c00060bc0060b80088b40076b40060b40076b0005ab0008aac0088ac0076ac0066ac0060ac005aac0058a80056a80052a0006a9c00629c00529c00509c006098005298004e98009c94004c94005a9000588c005284005084005a80005680004e80004c80004a8000488000468000547c004a7c00467c00407c003e78009474006a74004e74004c74004a74004074005670004e7000427000407000546c004a6c009468004068003a68004864004064003a64003864003464005a6000566000406000585c00565c00545c00405c003e5c00385c00305c005458003e58003c58005654003854003054005450003650003050002e50002a50002c4c002a4c00284c008a44008844004044003844002a44009c40009640009440009040004a40004640003e40003040002840002240009c3c00983c00903c003c3c002e3c002c3c00263c00223c00203c003238002238002038006034005a34005634003034002e34002a34002834002434002234001c34005630003830002a30002830002030009c2c00542c00282c00182c009028008a28008828003028002a28002228001828009c24009624009424009024004a24003624002e24002024001424009420009020008820007e20007c20002020001e20001c2000182000162000142000122000901c008a1c00881c007c1c00741c005a1c00561c00541c00221c00201c001e1c001a1c00181c00161c00141c00121c00101c008218007e18001018008814007c14006014005a14005614005414001a14001814001614001214000e14000c14008810004610004010003a10003810000e10000a1000a00c009e0c009c0c00960c00940c00900c008a0c00880c00380c00220c00200c00180c00160c00140c00120c00100c000a0c009608008e08008608007c08007408006e08006c08006a08006608006408006008005a08005608005208009c04008a04008804008204007c04007804007604006004005a04005604005404001004000e04000c04000a04000604007000006800004400004200004000003800 3 40 9 3 41 9 (.R 296 0x8a44005a1c00201c001e1c005a1400401400201400780c005604003804050eb5452aad0110ad085681452a71011071082e6108565d4402553b0255011051452a454402313b0231480e2d440e2d2d401d2d2e1d1f2e1d0f2e1d2a281d10281d101815200e15180e15140e150b0e1510061505180d3c020d031805150a050c0a05008a5400562000402000382000282000401c00301c002e1c00281c00161c004014002a14001814000a0c4514552b0e21200e211c0e21140e2120561d1c561d18561d17561d14561d0b561d24321d2056151856151556151456150c56150b56151538150c381505380d1c0a05004864008a2800561c0056140038144518ad050ead451871245a654518554514454518292b381d1c0e150c8a05009480005a64008a3000381c207d291177110a77110377111180ed0a80ed0380ed2d40652d1a65201a65400645205a35480e31450e31440e314006292a3e1d103e1d1c221d007c80006c74004064008044005a34008028003e1c00221c00181c00800c2077111c7711117f010a7f01037f011d7ed9440eb5450ead440ead3e0e813b4071450e71205665480e61440e61480e5d450e5d440e5d480e51450e513f06453b06452d40352d2e35050e313f06293b06291712212d2e1d1f2e1d1c2e1d2b2a1d1c2a1d112a1d0c2a1d2b281d201a1d181a1d171a1d141a1d150e153f9e0d009efc0094f8007ed8007e80007680008e7400767000566400585c005458002e3c004034003034002e34002834007e28007628002e24002a1c007e0c00760c1d751d4f74fd2074fd1174fd0a74fd0374fd4a90f90790f92074ed1c74ed0a74ed0374ed3b7ee93f74d92b1a652c5a5d2d565d2a2659450e55440e55203e3d173e3d205635185635175635145635173025151a1d4174090090f80082e8007ee8007480007474007470005a5c00565c00545000544c007644003040003e3c003c3c005634002a3400542c0030244874f91100ed4190e93f90e92088e91d88e91c88e91d10e94e20994e209544088d4e20814b20814734754408754408712d285d2b285d2d56512a56512a564d2b284d2942451840411e3e3d1f203d2b38351538352a562d1840252620252520252020253b7001114201009ee80090e80076e0008880008e68005650007444004244004c40004a40004640004040003e4000383400203000562c007428007420007c1c00381400881000740c00520c001008 3 60 0 3 59 0 (.R 100 0x3b227145565d45285d4414553b14554556514476454888312a0a1d2a0a19099c05245a05175a052a28052a1605240a05008aac008a50007644008830008828007628005414004814009c04005a040028040016044538ad4418ad3b18ad3b02ad4418713b18714402613b02614418553b18554502513b02514414453b144544763144063144022d3b022d4476293b18292a2815240e154e40052d40051440050b40054e16052b1605180a05140a050b0a05090a05008a7000763000481c00481400301400281400161400121400880c0040044502ad4522714502714406453b06453b06314406293b0629200e21180e21170e21245a1d205a1d185a1d175a1d245a15185a151840151440150b4015092015100e1544760d2056051c56051756051456050b5605200a0500760c 36 1 17 38 1 20 (.R 246 0x44948d337e8d4a588d3f588d023c3d1e6609245a090094b0007eb0006678009c08005a080012084a54b13f0cb13390794e40094b40092d40090940090094a80090780058180040083f76b14a3ea93f768d3b588d480e791e2c1d2c10192056090076b000948c00947c005820002c1c0056084a2eb13b2eb14a28a94a16a94a10a94a208d4a2e7d4a207d2c54212a262116541d2b380900907800945c00765c00945000944000942c00542000262000541c002c1c003808001e084a10b14a10a94a107d481e794a885d445a5d4a105d3b025d071e594a40514a10514a30414a124107903d4a402d4a102d4a30252a3e21133e21131e212a3e1d0f40091c22090088b400948000946000903c005820005420003e20002e20002820001e20001620003e1c004008003808002208002e044440b5082eb10828a90816a94a8881082e7d07207d0240714a106108905d3b885d3b5a5d08905108165102404507904108903d482e3d08902d1440210b40211f20212066091152091788050076b400888000668000946000905c00885c00905000524400904000902c0040200030200020203b40b54430b53b30b5337e814456813356814438814430810830814456714a9061449061089061447661442e6144286148885d44565d48285d44285d488851447651445651441651290645089041087e413f404148304148882d44762d44562d0088ac0066ac009c94007e8000768000906000766000765000762c004a2400581800520c0654b14438ad3338ad034ca54e4c954e12953b56813f38813b38813f88713388713f76713b56713b2e613b28614814613b565d3b285d3b56513f06413b562d254c252056211856211756211456210b56212a8219269c0d0076ac0082a8009c98008870009028004c24005620007e0c3b38ad442aad3b2aad0818ad4102a94e0299442a714422714818414806410890314818294806292602253f900d48180d178a05007670008a5c008854007654008844009030005418005404004c04 36 2 17 38 2 20 (.R 7 0x23660900668c33888d254c0900888c00668c004c08 2 35 24 2 37 24 (.R 23 0x98084c96094c1e09006a74009608001e081d04d91d6cd51d04994b9c090f9c094b1209004c94006c74009c08003a080012081d04d92604954e4a091d4a09094a09004a08 2 76 33 2 74 33 (.L 30 0x1d94091d4c09009474004c74003a081d6d291d6b291d05294a86d91d04991d8e094a86091d82094a7c091d100900950c0094d80094d4008e08008208007c080010084a050d4a04d94a04d54794094194093e9409089409009408 2 29))))))) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm1012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 1 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 2, 1 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {1 + 2 - 1, 1 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 1 0 1 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 1 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k → Wc n (b p₂) false (1) (2) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k₁ → Wc n (b p₂) false (1) (2) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (3) k → Wc n (b p₂) false (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (0) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (0) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (0) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (0) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2592) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (3) k₁ → Wc n (b p₂) false (1) (3) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (0) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (0) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k → Wc n (b p₂) false (1) (2) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (4) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (4) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (4) + 3) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (4) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k₁ → Wc n (b p₂) false (1) (2) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (4) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (4) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k → Wc n (b p₂) false (1) (2) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm1012_R3_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (5) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm1012_R3_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (5) (6) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm1012_R3_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (k) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm1012_R3_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (k) (k + 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR3 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k₁ → Wc n (b p₂) false (1) (2) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm1012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 3) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 0) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (5) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (5) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 1) (v := 2) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR3 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm2012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 1 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 2, 1 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {1 + 2 - 1, 1 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 0 1 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 2 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k → Wc n (b p₂) true (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2592) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k → Wc n (b p₂) false (2) (e - 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (2) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (2) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2592) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm2012_R1_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k₁ → Wc n (b p₂) false (2) (e - 1) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (2) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e) k → Wc n (b p₂) false (2) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e) k₁ → Wc n (b p₂) false (2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (2) (e) k → Wc n (b p₂) true (2) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm2012_R3_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm2012_R3_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm2012_R3_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm2012_R3_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR3 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (2) (e) k₁ → Wc n (b p₂) true (2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (5) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm3012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 1 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 2, 1 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {1 + 2 - 1, 1 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 1 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 3 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k → Wc n (b p₂) true (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2592) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k → Wc n (b p₂) false (2) (e - 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (2) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (2) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2592) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm3012_R1_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k₁ → Wc n (b p₂) false (2) (e - 1) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (2) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k → Wc n (b p₂) false (2) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k₁ → Wc n (b p₂) false (2) (e - 1) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e) k → Wc n (b p₂) false (2) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R3_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R3_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R3_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR3 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e) k₁ → Wc n (b p₂) false (2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e) k → Wc n (b p₂) false (2) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R4_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R4_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R4_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm3012_R4_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR4 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e) k₁ → Wc n (b p₂) false (2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (2) (e) k → Wc n (b p₂) true (2) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm3012_R5_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm3012_R5_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm3012_R5_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_R2_pm3012_R5_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR5 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (2) (e) k₁ → Wc n (b p₂) true (2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 7) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR3 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR4 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 7) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR2 (5) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (5) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
set_option maxHeartbeats 800000 in
private lemma solve_L1_R2_1 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 1 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 2, 1 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {1 + 2 - 1, 1 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hbit : b x' (2 * e + 1) ≠ b x' (2 * e)) : False := by
  have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) < 4 := by have := lt_lt (b x) (2 * 1 + 2); have := lt_lt (b x) (2 * (1 + 2) + 2); omega
  have my_lt : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) < 4 := by have := lt_lt (b y) (2 * 1 + 2); have := lt_lt (b y) (2 * (1 + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b x') (2 * (1 + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b y') (2 * (1 + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hlt_e : lt (b x') (2 * (e - 1) + 2) = 0 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega]
    cases h1 : b x' (2 * e + 1) <;> cases h2 : b x' (2 * e) <;> first | exact absurd (h1.trans h2.symm) hbit | rfl
  have hm2 : lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨ lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_c2_13
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0xa8219821a72187216821672158215721a421842174215421a321832173214321a41154114311821172114211321108210721042103210411a8209820a72087206820672058205720a42084207420a320832073204320a41084105410a31083107310431082104210321008300730082004200320041003100722072303120313 2) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721a421842174215421a321832173214321a41154114311821172114211321108210721042103210411a8209820a72087206820672058205720a42084207420a320832073204320a41084105410a31083107310431082104210321008300730082004200320041003100722072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa8219821a72187216821672158215721a421842174215421a321832173214321a41154114311821172114211321108210721042103210411a8209820a72087206820672058205720a42084207420a320832073204320a41084105410a31083107310431082104210321008300730082004200320041003100722072303120313 2) 0 = true := by decide
    have heq8 : ei (cd 0xa8219821a72187216821672158215721a421842174215421a321832173214321a41154114311821172114211321108210721042103210411a8209820a72087206820672058205720a42084207420a320832073204320a41084105410a31083107310431082104210321008300730082004200320041003100722072303120313 2) 8 = 8 - 1 := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm2_1 : lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by have := lt_lt (b x') (2 * (1 + 1) + 2); omega
  have hm1 : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_1_c1_0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 2) 1 = true ∧ ei (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 2) 0 = true := by decide
      have heq8 : ei (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 2) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 1) 1 = true ∧ ei (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 1) 4 = 1 ∧ b1 (cd 0xa7318731673157317431a8219821a72187216821672158215721a421842174215421a321832173214321a4118411541173114311421132110731042103210411a7308730683058308430a32083204320a4105410a310831043104210321008300420032004100722072303120313 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) ≠ 0 := by
    intro h0
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_1_c0_nz
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa310431032100310072303120313 2) 1 = true ∧ ei (cd 0xa310431032100310072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa310431032100310072303120313 2) 0 = true := by decide
      have heq8 : ei (cd 0xa310431032100310072303120313 2) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa310431032100310072303120313 1) 1 = true ∧ ei (cd 0xa310431032100310072303120313 1) 4 = 1 ∧ b1 (cd 0xa310431032100310072303120313 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa310431032100310072303120313 0) 1 = true ∧ ei (cd 0xa310431032100310072303120313 0) 4 = 1 ∧ b1 (cd 0xa310431032100310072303120313 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [h0]; decide
  have hm3 : lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_1_c3_2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 1) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 1) 4 ≠ 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 1) 0 = true := by decide
      have heq8 : ei (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 1) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 0) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 0) 4 = 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 0) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 2) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 2) 4 ≠ 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 2) 0 = false := by decide
      have heq8 : ei (cd 0xa7318731673157317431a7218721672157217421732173110731a7308730683058308430832083100830072207230312 2) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
  rcases (show lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) = 1 ∨ lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) = 2 ∨ lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) = 3 by omega) with hm0_1 | hm0_2 | hm0_3
  · exact branch_L1_R2_pm1012 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_1, hm1, hm2_1, hm3⟩
  · exact branch_L1_R2_pm2012 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_2, hm1, hm2_1, hm3⟩
  · exact branch_L1_R2_pm3012 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_3, hm1, hm2_1, hm3⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near e hce hr2 hem full x y x' y' hxy hbit hxy'
  exact solve_L1_R2_1 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' hbit
