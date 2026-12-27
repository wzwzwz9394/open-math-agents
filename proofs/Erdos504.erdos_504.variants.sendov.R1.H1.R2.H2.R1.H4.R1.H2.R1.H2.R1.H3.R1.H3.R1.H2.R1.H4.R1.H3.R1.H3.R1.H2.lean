import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Layout L2_R1 early branch (2 <= a, c = a + 2, c + 4 < e, e = n - 3, b x' (2 * e + 1) != b x' (2 * e)).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2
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



private theorem cert_pm_L2_R1_c2_13 : ckA 11 65 2 9 0 74 0xa931a83198317931783169316831a531953185316531a431943184315431a5216521542193218321532143211931183115311431152109310831053104310521a930a83098307930783069306830a53095308530a430943084305430a52095206520a420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 [(2, 10)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.M 0 0x0 2 1 (.L 50 0x213c59213a59004274003c58003a58002c4000124200120c00140c00222b002e44002a5a003c5c002a4800242c00082e00427800920c00900c00080400931c00911c008f18004884008404007c0400740400891a007f0a0076fa0072ea004c930089040082f4007eec0072e0007adc0076d40070d4006ecc006ac4004e98005cce0058c600529c004484005c08005208005800004400 22 33) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400900c00911c008f14004884004680008716004c93004a8f0087000080f00078d8006cc8004e98004e94005aca00509c005a08005008 3)) (.M 0 0x0 1 1 (.M 0 0x0 2 1 (.LM 54 0x4258213c59213a59213459004274003c58003a58002c4000124200345800120c002a5a002a4800243400140c00222b000c36002e44000c04003c5c000e04001c1f00427800263800920c00900c00931c00911c008f18004884002a4c00740400891a0072ea004c930089040082f40072e0007adc0070d4006ecc006abc004e98003254005cce0054be00346700529c004268003668005c08005208005400003600 22) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400900c00911c008f14004884004680008716004c93004a8f0087000080f00078d8006cc8004e98004e94005aca00509c005a08005008 3)) (.M 0 0x0 2 1 (.LM 41 0x4258213c59213a59213459004274003c58003a58002c4000124200120c00140c00222b002e44003c5c00427800920c00900c00931c00911c008f1800488400345800891a004c93002a5a0089040082f4007adc006ecc004e98002a4800242c005cce00082e00529c004268003668005c08005208000804003600 22) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400900c00911c008f14004884004680008716004c93004a8f0087000080f00078d8006cc8004e98004e94005aca00509c005a08005008 3)))) (.M 0 0x0 1 1 (.M 0 0x0 2 1 (.LM 44 0x120c002027002c4000140c002a5a00222b002a4c002e44002630000a32003c5c003c58000a0400427800920c00900c000e04001c1f00931c00911c008f18004884002638007c0400891a0076fa004c930089040082f4007adc0076d0006ecc0068c0004e9800384c005cce0056c2003c7300529c003e78005c08005208005600003e00 3) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400900c00911c008f14004884004680008716004c93004a8f0087000080f00078d8006cc8004e98004e94005aca00509c005a08005008 3)) (.M 0 0x0 2 1 (.LM 33 0x140c00120c00222b002027002e44002c40003c5c003c5800427800920c00900c00931c00911c008f1800488400891a004c93002a5a0089040082f4007adc006ecc004e98002a4800242c005cce00082e00529c003e78005c08005208000804003e00 3) (.LM 32 0x140c00120c00100c00222b002027001e23002e44002c4000283c003c5c003a58003c5000427800407400900c00911c008f14004884004680008716004c93004a8f0087000080f00078d8006cc8004e98004e94005aca00509c005a08005008 3)))) (.LM 17 0xe04000c04000a04000804001c1f001a1b00181700161300263800243400263000242c002a4c002a48002e5700305c003000 1)) = true := by decide +kernel
private theorem cert_pm_L2_R1_1_c1_0 : ckA 11 65 2 9 0 63 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 [(2, 253), (1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 13 0x6404005c04005404005eca0056ba0050aa005eac005098005694004c94004a88003c8a003c00 1) (.LM 51 0x720c000e0c00161f0072dc006ed8001e2c0068da0068c40062b4005cb4002a3c005c04000c0400141b002e54001a28007c0c00700c007cf4007af00070dc006ed4005a9c00305c001c340054040076f20066d60050aa004c9e0032630076e80066c00074b00060b000589c005098004c94004e8c004a80003464002238003e8e003882002447003668002648003e08003608003800002600 3)) (.LM 57 0x629c315a9d31589d31529d005a9c0062b40062b00068c4006cd3006ed80072dc00720c000e0c00161f001e2c00529c002a3c0054a4002e54007c0c00700c005404000c0400141b007cf4007af00070dc006ed400305c001a28005c040076f20066d60056ba004c9e0032630076e80066c00074b00060b000589c005690004c90004e8c004884003464002834003e8e003a86002a530062a4003668002c54003e08003608003a00002c00 39)) (.LM 14 0xc04000a0400080400141b001217001013001a28001824001a20001c34001c30001e3b00203c002000 1)) = true := by decide +kernel
private theorem cert_pm_L2_R1_1_c0_nz : ckA 11 65 2 9 0 9 0xa42094205420432014200420083304220423 [(2, 253), (1, 254), (0, 254)] [] [] (.LM 7 0xc14000a10000e1b00061200101c000604001000 5) = true := by decide +kernel
private theorem cert_pm_L2_R1_1_c3_2 : ckA 11 65 2 9 0 26 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 [(1, 253), (0, 254), (2, 4)] [] [] (.LM 26 0xa10000612000c14000608000e1800320800280800326000305c00284c00264800101c002c5e00224a001223002c54002240002a3c00203c001e38001c34001424001836001628001804001604 4) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R0_pos3 : ckA 11 64 2 9 10 15 0xa43094305430932043201930143014201320093004200320083204220423 [] [(3, 0, 15), (0, 6, 15)] [] (.LM 28 0xe0007140107100100140000100000062108080d0a18010a160100101000142000141c001828001600001a33001c3400162800162400141c00101c001214000e1000080c000a08000804001c00001800000600 0) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R0_pos1 : ckA 12 130 3 10 10 24 0xb950a9508a507a50a650b540a5406540b5306530a43054302a4025402530154014300a40053004300942094305320533 [] [(4, 0, 18), (0, 7, 18)] [] (.LM 50 0x1a000d1e010d1001080e01001e34001a2000101c0f24350d002108001d002434001000122235001421000821080a110a200100223400264400101400142300284c001828001e00001a00002a53001c3e001836002c54002030001c30001a2c002028001824001424002243000c2e000a26002e5800244400243c001420000a10000c0c002e08000a04002400002000000e00000800 0) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R0_pos2 : ckA 12 129 3 10 10 16 0xb540a5406540a43054302a40254025302430153014300a400530094205320533 [] [(5, 0, 18), (0, 7, 18)] [] (.LM 29 0x1000081601081201001600001200000a25090c150b1a010b1801001218001624001620001800001a2c001828001620001220001c3700082a00062200061a001e3800182c000c14000808000604001e00001a00000a00 0) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R0_pos0 : ckA 13 261 4 11 10 25 0xca60ba609b608b60b760c650b6507650c6407640b54065403b503650364026502540164015400b5006400a520a5306420643 [] [(6, 0, 21), (0, 8, 21)] [] (.LM 51 0x1c000e20010e1201091001002038001c240012201026390e0025090021002638001200132439001625000c25090e190b220100243800284800121c001627002a50001a2c002000001c00002c57001e42001a3a002e58002234001e34001c3000222c001a28001628002447000a3200082a00081e00305c002648002640001624000e18000a0c003008000804002600002200001000000c00 0) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R1_pos3 : ckA 11 64 2 9 10 66 0xa941a93198317931783169316831a53195318531a4319431843154319521a4218421542193218321432119411841193114310941084109310431a8409840794078406940684095408540a8309830793069309530a43094308430543094208420542093205320432019401930153014301420094009300530043004200832083304220423 [] [(40, 3, 0), (3, 44, 0)] [] (.LM 396 0x5cb00058082c66b92c0e090066b0005eb0006ccc006ebc0066b8005cb000581c000e083674cd3702bd3374b92e6cb10754b12a741d2a6e1d2c6c1d36101d075e090750090074d80074cc006ebc0074b8006cb80074a8006ea8006c2000741c005e1c00541c00501c005e08005e042e02e90882d9416ed93a02d93a64cd3a02cd376cbd3702bd365eb9015eb9376ca93a02a93702a92f6e1d2a6e1d280c1d3a021d28021d070c092f02090702092f6c052a6c052e0a050082dc0074c80066c80066c4006cbc006ca8006c20006e1c005018005c14005e08005808000c080074040050040004042a6ee9416cdd2f6ed92a6ed93a72c93372c53372b93a62b93962b92e6cb136062137021d280e192806192e6c152c06090606092f02093a72052e6c05396405280e052806050206050082d80072c80074c40072c4006ebc006cb8006ea800501c006c0c00500c000e08000c08000608000e040006042a5ee94180dd4072dd2a5edd4180d93a72d93672cd3a6ec9396ec9396cc93a72c53372c53a6cc5396cc5396ac53a64bd3764bd3a72b93372b93a6cb9396cb93662b90562b9022e1d17201d3a061d37061d36061d2f061d2c061d2a061d28061d01061d280619020619316c1536021531021536580d2f580d2a580d28580d022e0d17200d067209396a090350092f4c09173809396c053664052f6405035805070a0500822000100c004c0800549b001a230064b0005ea8002634002434006cc8006cc4006cbc006cb0006ca8002c4c002a48000c0c006c040074e40072dc0072d80072d4003c58003a5400741c007218000e18006c14006214000e14000c1400740c000c0c007204000a040072ea00161b0014170080e40078e4004078003e74001e2c001c28003808007cf300448300427f007ef8007ef4007cf40082dc0080dc0074dc0072dc0080d80074d8006ed80072d4006cc80066c40064bc0066b8005eb8005cb000468800468400386c00366800385c002e4000283c002838002434006e1c006c14006214006e0c006c0c006e04006c04006204005e04005c040076f60068de0068da0068d60060c6005abe005aba00326a002c57002c5300224e00224a001c420083000080fc007ef8007ef4007cf40080e40078e40074e40076e00082dc0080dc0074dc0072dc0080d80074d80072d8006ed80072d40070d40074cc0072cc006ccc0074c80072c8006ec8006cc80066c8006cc4006ac40066c4006cbc0064bc0066b80062b8005eb80068b40060b4006cb00066b00064b0005eb0005cb00062ac006ca8005ea80058a8005aa40058a000569c005e9800529400488c004688004684004078003e7400386c00366800326000385c003c58003058002e58003a54002c4c002a48002c4000264000283c002238001e38002634002434002030001e2c001c28001628001c2400142400822000741c006e1c00201c00181c00101c007218000e18006c14006214000e14000c1400121000820c00800c00740c006e0c006c0c00580c00500c00200c00100c000e0c000c0c006a08005e08005808005008004e08004c08004808003808007404007204006e04006c04006604006404006204005e04005c04005804005004000c04000a04000804000604000404004a00002e00 44) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R1_pos1 : ckA 12 130 3 10 10 65 0xba51ba41a9418a417a41b641a641b541a54195416541a631b53195316531a431943154312a5129512a4125411a511a410a5109510a410541b950a9508a5089507a507950a6509650b940a9408a407a40a640b540a54095406540a53095306530a430643054302a502a402640254025300a500a400640054005300942094305320533 [] [(40, 3, 0), (3, 42, 0)] [] (.LM 414 0x54ba0060b80054082e6ac12a0e09006ab80062b80070d40072c4006ac00060b800541c000e083876d53902c53576c13070b90752a929761d29721d2a701d38101d0762090750090076e00076d40072c40076c00070c00076a40072a400702000761c00621c00521c00501c0062080062043002ed0880e14072e13b02e13b68d53b02d53970c53902c53862c10162c13970a53b02a53902a531721d29721d280c1d3b021d28021d070c09310209070209317005297005300a050080e40076d0006ad0006acc0070c40070a400702000721c005018006014006208005408000c080076040050040004042972ed4070e53172e12972e13b74d13574cd3574c13b66c13a66c13070b938062139021d280e192806193070152a06090606093102093b74053070053a6805280e052806050206050080e00074d00076cc0074cc0072c40070c00072a400501c00700c00500c000e08000c08000608000e040006042962ed407ee53f74e52962e5407ee13b74e13874d53b72d13a72d13a70d13b74cd3574cd3b70cd3a70cd3a6ecd3b68c53968c53b74c13574c13b70c13a70c13866c10566c1022e1d17201d3b061d39061d38061d31061d2a061d29061d28061d01061d28061902061933701538021533021538540d31540d29540d28540d022e0d17200d0674093a6e09035009314c091738093a7005386805316805035405070a0500802000100c004c080058a700589b001a230068b80062b00062a40026340024340070d00070cc0070c40070b80070a80070a4002c4c002a48000c0c0070040076e80074e40074e00074dc003c58003a5400761c007418000e18007014006614000e14000c1400760c000c0c003808007404000a040074ee00161b001417007ee80078e80080e4007ee40076e40074e4007ee00076e00072e00074dc0070d0006acc0068c4006ac00062c00060b8004078003e7400386c00366800385c002e40002434001e2c001c2800721c00701400661400720c00700c007204007004006604006204006004007af3006ce6006ce2006cde0064ce005ec6005ec200448300427f00326a00224e00224a001c42007cf40070cc006ecc006cbc0064bc0066b4005eac004688004684003260003c58003058002844002c4000264000283c002838002238001e38002030001628001c24001424004eb6004aae002c57002c53000e320008260080fc007ef8007cf4007ee80078e80076e80080e4007ee40076e40074e4007ee00076e00074e00072e00074dc0076d40074d40070d40076d00074d00072d00070d0006ad00070cc006ecc006acc0070c40068c4006ac00066c00062c00064bc0070b8006ab80068b80062b80060b80066b40062b0005eac0070a80062a80070a40062a40054a40054a000629800488c004688004684004078003e7400386c00366800326000385c003c58003058002e58003a54002c4c002a48002844002c4000264000283c002238001e38002634002434002030001e2c001c28001628001c2400142400802000761c00721c00201c00101c007418000e18007014006614000e14000c1400800c007e0c00760c00720c00700c00540c00500c00200c00100c000e0c000c0c006e08006208005408005008004e08004c08004808003808007604007404007204007004006a04006804006604006204006004005404005004000c04000a04000804000604000404004a00002e00 46) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R1_pos2 : ckA 12 129 3 10 10 71 0xba51ba41a9418a4189417a417941b641a6419641b541a54195416541b631a631b53195316531b431a431943154312a5129512a4125411a5109510541b950a9508a5089507a507950a6509650b940a9408a407a40a640b540a54095406540b530a53095306530a430643054302a502a4026402540253024301a400a500a4006400540053004300942094305320533 [] [(43, 3, 0), (3, 47, 0)] [(0, 11, 18, 0, 4, 18)] (.R 498 0x8cf00070dc007ed8006ed8006ed40076c80076b4002e4c002e2800762400782000561c006218001014001410001010007c0c007e040056040018000016002d77052d78fd4676f13278ed2d78ed3f7cd9377cd5377cc53f6ac53e6ac5417cbd3176bd17364d04024d1736291b26290402293b06253c02213602212b061d3176190802150866113e6c0d3e5e0d3f7c053176053e6c051310050a10052b06050806051336010730011824010c22010b2201008cec007cd8007ed4007cd40078c80076c4007cbc0078b400364c00304800222c005628006c2000662000301c00760c006c0c00560c0010040006040022000887050387053679052d5f052d64fd468af1457cf1417cf12d64f1468aed3f7ced3b6ee13b6ce12d64e13b7cdd4178d93f78d93e78d94176d93e76d93f7cd5377cd54176d53f76d53e76d53e74d53f6cc93c6cc9386cc93f7cc5377cc53f76c53e76c53b6ac5066ac53e78bd4176bd3e76bd3c6cbd1b005d1b344d01064d18224900223111182d1b26292f06292b0629010629040c214306214106213f06213c06213b06213606213306212f06212d06212b06210106213302210a101d180c1d2b061d0a061d3576190a10190c0a190a06193b0219350219080215070215133011438a0d3e8a0d36780d336c0d3b5e0d365e0d335e0d2d5e0d2b5e0d33020d3e76053b6c05326c05035e05080c050b4001044001113001063001122601112601008c2400120c002027006cbc0064b4002c40002a400076d80076d40076c80076bc0076b400345800325400344c000e0c007604007ef8007cf0007cec007ce8004468004264008620007e20007e1c00701c00101c007618006a18003018001018000e18000c1000860c007e0c007c0c000e0c000c0c007c04000e04000c04004000007cfe001c1f001a1b008b0c0087080087040082fc008af80082f8008cf0008af00082f0007ef0007cf0008aec0082ec007eec0078ec007ce80076e00076d8006ed40070c8006cc8006ec40064c40062bc00488800468400407c003e7800364c002e4c002a40002438002234002230007820007618006a1800661000780c00760c00660c007804007604006a04006604006404006204002e0000260000870700810a0072f20072ee0072ea0068d60060ce0060ca0060c6004c93004a8f003a7a00285e00285a00285600224e00890c0080f4007ae80076d40074d40072c00068c0006ab80060b0004e98004e94003a7000446800386800305000344c00304c002c4c00304800264800304400284400264400244400263c001c34002230001a3000301c0030100054ba0052b200346700346300103e00102a000a32008d14008b10008b0c00890c0087080087040082fc008af80082f8007ef80080f4008cf0008af00082f0007ef0007cf0008aec0082ec007eec007cec0078ec007ce8007ae80076e0007edc007cdc0076dc0070dc0082d8007ed8007cd80078d80076d80070d8006ed80076d40074d4006ed4006cd4006ccc0076c80070c8006cc8006ec4006ac40064c40068c00082bc007cbc0078bc0076bc006ebc006cbc0066bc0064bc0062bc006ab80082b40076b40064b4005eb40060b0005eac00509c004e98004e9400488800468400407c003e78003a7000446800386800366800426400365c00345800325400305000344c00304c002e4c002c4c003048002648002844002644002444002c40002a4000263c002438002234001c34002230001a3000402c00182c002628008c24008620008220007e20007820002620001420001220007e1c00701c00301c00141c00101c007618006a18001818001418001018000e18005614001814001014000e14000c14006610005610004010003010001010000c10000a10008c0c008a0c00860c00820c007e0c007c0c00780c00760c005e0c00560c00260c00140c00120c00100c000e0c000c0c005408005008004008007e04007c04007804007604007004006e04006c04006a04006604006404006204005e04005604000e04000c04000a04000804000604005200004000003600003000002e00001600000800 0 11 18 0 4 18 (.LM 130 0x5e282f56292f0e292f5a1d005eac005eaf0062bc005628005a1c2f6ec50764b52f10292b02292b00292f822132701d2d701d0a0e050a0c052b0a012b08010070c8006ebc0064bc0076e00076dc0078c8006ec40062bc008220005e2000701c00141c0014180056140056103b6ee13b7edd3c02c9377ec53176bd416cbd415abd085abd417eb54178b52d7e212d78212f7621416c213b122141062138021d32021d2f021d2d021d0a001d0a00192b10150802152b14112b1011416c0d080e050a2601070a01060a010082fc007eec007edc0082d80082d40078c8007ec40076c4007eb40078b4007624007e20006c20005a20005620000e14001410006404000e04002600000a00356d053102fd098ced4678ed3f02ed3f6cdd3f02dd417ed9366ed53c76c93c02c93b64c50164c54176b53c76b53f02b53c02b50026293678212d78212b0e213f02212b022138021d2d021d0702150a26111300110a0011367e0d367c0d077e053276052d7605310c05132e010a2e01061801051801050801007004000800 10)) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R1_pos0 : ckA 13 261 4 11 10 73 0xcb61cb51ba519b519a518b518a51c751b751a751c651b651a6517651c741b741c641a6417641c541b541a54165413b613a613b5136512b612b511b610a610651ca60ba609b609a608b608a60b760a760ca50ba509b508b50b750c650b650a6507650c640b640a6407640b540754065403b603b5037503650364035401b500b600b5007500650064005400a520a5306420643 [] [(43, 3, 0), (3, 45, 0)] [(0, 11, 21, 0, 4, 21)] (.R 514 0x90f80074e40082e00072e00072dc007ad0007ab0002e4c002e28007a24007c2000561c00661800101400141000101000800c0082040056040018000016002c7b0d2c7d05487af9347cf52c7cf54180e13980dd3980cd416ecd406ecd337ac54380b517364d04024d1736291b26290402293d06253e02213802212b061d337a19080215086a1140700d40620d405a0d418005337a054070051310050a10052b06050806051336010730011824010c22010b22010090f40080e00082dc0080dc007cd0007acc0080c40080b4007cb000364c00304800222c005628007020006a2000301c007a0c00700c00620c00560c001004000604002200088b0d038b0d387d0d2c5b0d2c6905488ef94780f94380f92c68f9488ef54180f53d72e93d70e92c68e93d80e5437ce1417ce1407ce1437ae1407ae14180dd3980dd437add417add407add4078dd4170d13e70d13a70d14180cd3980cd417acd407acd3d6ecd066ecd407cc5407ac53e70c5407cb5437ab5407ab53e70b51b005d1b344d01064d18224900223111182d1b26292d06292b0629010629040c214506214306214106213e06213d06213806213506212d06212c06212b06210106213502210a101d180c1d2b061d0a061d377a190a10190c0a190a06193d0219370219080215070215133011458e0d408e0d387c0d35700d3d5a0d385a0d355a0d315a0d2c5a0d2b5a0d35020d407a053d7005347005035a05080c050b400104400111300106300112260111260100902400120c005eb30020270070c40068bc0068b0002c40002a40007ae0007adc007ad0007ac4007ab4007ab000345800325400344c000e0c007a040083000080f80080f40080f0004468004264008a2000822000821c00741c00101c007a18006e18003018001018000e18000c10008a0c00820c00800c000e0c000c0c008004000e04000c04004000008106001c1f001a1b008f14008b10008b0c008704008f000087000090f8008ef80086f80082f80080f8008ef40086f40082f4007cf40080f0007ae8007ae00072dc0074d00070d00072cc0068cc0066c400488800468400407c003e7800364c002e4c002a40002438002234002230007c20007a18006e18006a10007c0c007a0c006a0c007c04007a04006e04006a04006804006604002e00002600008b0f0085120076fa0076f60076f2006cde0064d60064d20064ce004c93004a8f003a7a00285e00285a00285600224e008d140084fc007ef0007adc0078dc0076c8006cc8006ec00064b8004e98004e94003a7000446800386800305000344c00304c002c4c00304800264800304400284400264400244400263c001c34002230001a3000301c0030100054c20052ba00346700346300103e00102a000a3200911c008f18008f14008d14008b10008b0c008704008f000087000083000084fc0090f8008ef80086f80082f80080f8008ef40086f40082f40080f4007cf40080f0007ef0007ae80082e40080e4007ae40074e40086e00082e00080e0007ce0007ae00074e00072e0007adc0078dc0072dc0070dc0070d4007ad00074d00070d00072cc006ecc0068cc006cc80080c4007cc4007ac40072c40070c40068c40066c4006ec00068bc0064b80086b40080b4007cb4007ab40070b4006ab40062b40086b0007ab00068b0005ab0005aac00509c004e98004e9400488800468400407c003e78003a7000446800386800366800426400365c00345800325400305000344c00304c002e4c002c4c003048002648002844002644002444002c40002a4000263c002438002234001c34002230001a3000402c00182c002628009024008a20008620008220007c2000262000142000122000821c00741c00301c00141c00101c007a18006e18001818001418001018000e18005614001814001014000e14000c14006a10005610004010003010001010000c10000a1000900c008e0c008a0c00860c00820c00800c007c0c007a0c005a0c00560c00260c00140c00120c00100c000e0c000c0c005408005008004008008204008004007c04007a04007404007204007004006e04006a04006804006604005a04005604000e04000c04000a04000804000604005200004000003600003000002e00001600000800 0 11 21 0 4 21 (.LM 131 0x5a282d56292d0e292d581d005aac0062b70062af0066c400562800581c3172cd0768b12d10292b02292b00292d862134741d2c741d0a0e050a0c052b0a012b08010074d00072c40068c4007ae8007ae4007cd00072cc0066c4008620005a2000741c00141c0014180056140056103d72e93d82e53e02d13982cd337ac54370b54358b50858b54382b1437cb12c82212c7c212d7a214370213d12214306213a021d34021d2d021d2c021d0a001d0a00192b10150802152b14112b101143700d080e050a2601070a01060a010087040082f40082e40086e00086dc007cd00082cc007acc0082b0007cb0007a24008220007020005820005620000e14001410006804000e04002600000a0037710d3303050990f5487cf54102f54170e54102e54382e13872dd3e7ad13e02d13d68cd0168cd437ab13e7ab14102b13e02b1002629387c212c7c212b0e214102212b02213a021d2c021d0702150a26111300110a001138820d38800d078205347a052c7a05330c05132e010a2e01061801051801050801007404000800 10)) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R2_pos3 : ckA 11 1 2 9 10 27 0x79316931a8409840794069409540a4309430843074306430543093208320732063205320432019301420093004200832083304220423 [] [(25, 2, 33), (2, 26, 33)] [] (.L 42 0x101e2910162900202c001e2810222d11182d0f12290f1c25002230001c24112431121a310e1025002434002848002a50002c57002e5800244400224000203c001e38001a3000182c001628001424001c20001220001a1c00101800244700244300243f00243b000a1e00081a00305c002648000a0c003008000804002600 10 16) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R2_pos1 : ckA 12 129 2 10 10 56 0xba31a9318a317a316a316931b531a5319531b431a43194315431b521a521b42194215421a321432119411a3114310a4109410a310431ba40b940a940ba30b930a9308a306a30a530b430a43064305430a3206320532043201a301530143014200a300530043004200932093304220423 [] [(51, 2, 36), (2, 52, 36)] [] (.L 451 0x342c39162239006858002c44343859160c45160a45163619160a19163615006870003860003618003614343271346265345c651c5a612d04613430391822393404391b30191b02191b30151804151b02151b3005006264005c64005a60003044003018003014005a08003208001c08000a08003004000c042d327106106d345a652e5a65025a653102652e02652d32610132612d0461010461181c45180c45180a45081a191804191b0219080219183215110c151804151902152d66090e66090566091962090554092a4e092d3c09050c09050209026605336205186205066205026205195a050054140066c40054a400549c00529c005a78005a64006260006638002238001a20003018002218006608006208000c080062041658d1194ed11c40d1195cc51e5cb5195cb5344eb52a609d29609d195c9d34589d346081343e8134587d3404713404613104611c3659111a391120350d20211120191804193464093364093164090664093458093160053050050068b00060a000689c00609c00688000608000687c005c78005c64005858003658003038002034002020002018006408001c08000c080662c93466c53266c5194ac53460b91e4ab9194ab93464b13404b1305ca1305aa12a609d29609d305a9d2e5a9d30589d34049d3150952e5095305c81345a81305a812e508134048134047d340471274a65340465112e613404611c04610e04611c36591b34591b2e593404592c04591018350d1821101221100a190802193360151120151b08153302153002152a02153268090e6809316009066009325809305809163409050809336005335a05305a052d5005003c0800447b004a88004a78004a64005aa0005a9c005a94005a80005a78005a70005a64005a040062c00060b80060b40060b00060a8002e44006418006218006018002218006614006014005414002014000c14003208003008006004000c04000a040060c600141b0012170068c80068c40066c40064c40066c00068b80062b80060b80066b4005cb40068b00060b0005aa000549c00529c005094004a6400365c00325c00305c003458002e58002c44006838001a28001824001a20001820001a18006808005c04005a04006ad3006acf0056ba0056b60056b2004c9e004896002a5a006cd40064bc0064b0005eb0005c9c005a9c00589c005690004c90004e8c004884002a50002848003044002e44002c4400224000243c006838002234002034001c34002030001a30001e2c002024001424003620001820001220002018003e8e003a86002447002443000e2e000822006ed8006cd40068cc0068c80066c80068c40066c40064c40068c00066c00062c00064bc0068b80062b80060b80068b40066b40060b4005cb40068b00064b00060b0005eb00060a80060a40054a40062a00060a0005ca0005aa0005c9c005a9c00589c00549c00529c005a94005094004e94004c90004e8c004a88004884006880006080005c80005a8000508000587c00407c005a78004a78006870005a7000407000386c003668006864005a64004e64004a6400386400386000366000326000365c00325c00305c003458002e58002a50002848002648003044002e44002c4400224000243c006838006638002238002034001c34001a30001e2c001a28001824001424003620001820001220006418006218006018002018001a18001018006614006014005414003614000c14003610000a10006e0c000e0c006808006608006408005a08005808004e08004008003e08003c08003808003608003408003208003008000a08000808006604006204006004005c04005a04005404005004003604001004000c04000a04000804000404003a00002600 14 52) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R2_pos2 : ckA 12 65 2 10 10 61 0xba31b931a9318a3189317a3179316a316931b531a5319531b431a43194315431b4219421b32143211941143109410431b940a9408a4089406a406940a5409540b930a9308a306a30a530b430a430943084305430842074205420a3209320532043201a30143014200a3009300430042003200932093304220423 [] [(55, 2, 36), (2, 57, 36)] [] (.LM 367 0x2408122809142009121809140809002430002808002408002008001808000808021a41122a31146e09106e090d6e090c6e09046e09121c091012090d12091002090d02090c0209090209040209026e053766051012050d1205002034002a30002024001a24006e08001c08006604001a040454dd375ea9122a39151c311026250d2625376c090e6c090e06093364053258050d26050064b0005ea8002a38002634002624006c080006080020040d66dd2a5edd040cdd0402dd0e70d9376acd2a60bd3260b1325eb13702a92f02a9372251142a49142241152c39161e39380e39360e39380639360639131835152631371231370c311018250d182513142537022538761d36761d376419370219320219022e0d171e0d0e78090378090e74093c72093a72093672090e7209037209365c09173809043809040a09376405375e05325e052f58051026050c1205005eb0005ea8002a48002c3c002a38005e040064c00064bc003c58003a5400743800723800663400761c006e18006418000c1000720c003808006404000c040064ce00141b0076e80078e40076e00074e00072e00072d8006ecc006acc006ac80066c00064c0006ebc0060bc0064b8005eb00060a8004078003e7400386c00366800385c002a48002844002e3c007838007038006c38001e38001828002024001a2400182400701c001818005410001c0c007208005e040054040018040072df0072d70068e20068da005ac2005abe005aba0052aa00448300427f00326a00204a00204600183e00183a0074e40076e00074e00076d80068c4006cb80062b8005cac005aa40056a000529c004688004684003260003c58003058002c54002a4c002a48002844006e40002840002640002c3c006e34006634002634006e30002630002430002030001c30001a30001e2c002628001824001424002810001208002604004ca2004a9e002c57002c53002c4f00102e000a260078ec0078e80076e80078e40074e40076e00074e00072e00076d80072d80070d8006ed8006ed4006ecc006acc006ec8006ac80066c80068c40066c00064c0006ebc0064bc0060bc006cb80064b80062b80064b00060b0005eb0005cac006ea80060a8005ea80056a000529c00488c004688004684004078003e7400386c00366800326000385c003c58003058002e58003a54002c54002a50002a4c002a48002848006e44002844006e40002840002640002240002c3c007838007438007238007038006c38002a38002438001e38006e34006634002634002034006e30002430002030001c30001a30001e2c001828006e2400182400142400761c00701c006c1c001c1c006e18006418001818006e10005410003810002810000c10000a1000780c00760c00720c00700c006c0c001e0c001c0c00100c000e0c007208006e08006c08005c08004c08004808003808001808001208000a08000808006e04006604006404006004005e04005804005404001804001204000c04000a04000804000404004a00002e00 2) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_R2_pos0 : ckA 13 321 2 11 10 64 0xcb31ba319b318b317b317a316b316a31c531b531a531c431b431a4315431c521b521c421a4215421c321b32143211a411b3114310b410a410b310431cb40ca40ba40cb30ca30ba309b306b30b530c430b43084307430543074205420b3205320432015401b3015301430142005400b3005300430042003200a320a3304220423 [] [(59, 2, 39), (2, 60, 39)] [] (.LM 609 0x365415766d3b406d3b2c553b26551b26553b784d1b784d3b044d13780900768000786c00765800784c3b66813b666d3c426d33406d3b78593b04591b0c551b1c4d3c044d1b4039201239206625200e251b401916780900788400668000427400785800662400401c004018002c080026081364f1165af13c3c85333a813c6e793c68792166753304753c04593c044d32044d201239330e25200e25330225200225203a1d1d041d33021d20021d203a191d0419200219162409132409160809203a051d0405006e78006878006674005a5800644c00662400661c003a1c00121c003a18006608003c08002c08002608002408000e08000c08000808003a04001204000e040004041304c91604b5333c85333a810714813c6679346679026679370279340279333c75013c753304750104750220492014390e20292014250a0e253302252002250a02250a201d1d041d33021d20021d0a021d1d3c191d04191e02193376091e7609167609137609127609107609077609067609047609066009305a09015a093346091214091014091202091002090a02090702090602090402090276053b6e05096e05076e051e66052d60051214051014050060180060040060bc0060b4005eb400668c006678002440002428002028006e24007608006e040020041b64f11e5af1214af11e66ed0456ed1e68dd2368cd1e68cd3c5acd306cb52f6cb51e68b53c64b53b66ad3c6c953c48953c64913c048521406d1228291028293c74093b74093c6409376c05365c051028050078c8006cb80078b4006cb40066ac007894006c9400789000688c00687800646c00406c002840002828007408000e08002404106eed076eed2b66ed1e4aed040ced0402ed3c72dd3b72dd1e54dd3c6cd12354d11e54d1076ccd2b68cd3c74c93c04c93668b93666b9306cb52f6cb53666b53466b53664b53c04b53b02ad3302ad375ca9345ca93668953c66953b6695366695345c953c04953c04913c04853b04812d54792546793c047921047520047521406d203e6d20386d3c046d32046d3b26592d0c59162649141e41121e29101e291416290e16290a02250a021d3b6c192d6619162819152819200a193b02193602193302193002192d02193a7809076c093a64093664091b3e09043a09060a09040a093b6c053b6605366605335c05122805004678004608004e8f00549c00548c0054780066b80066b40066ac0066a800669400668c006684006678006604006cd0006ccc006cc8006cc0006e40006e24001c2400761c006e1c006c1c007618006c18006618006018005a18002818001218000e18000c10003c08003a08006c04001204000e04000c04006cde001c2700181f00161b0078ec0078e80078dc0076dc0072dc0072d80078d0006ed0006cd00076cc0068cc0078c8006cc80066b80060b4005eb40068ac005ca8005478004678004070003c70003a70003e6c00386c003654002c4c002438002030001e2c002428002028001e2800661c00201c006618005a18005610007808006804006604005a04005604007af3007aef007ae70070ea0062d20062ce0062ca0058b60052ae0052aa00346e00244e007cf40070d40074c8006ac80068b40066b40064b40062a40058a4005aa000529800346400325c003654002c50002a50002c4c007648002c48002848002e44007640006e4000284000283c00243c00203c00223400282c001c2c00182c004028001e28001628002c100014080028040048a200449a002e5b002e57002e53001036000a2a007ef8007cf40078ec0078e80076e80078e40076e40078dc0076dc0072dc0078d80076d80072d8006ed80070d40078d0006ed0006cd00078cc0076cc006ccc0068cc0078c80074c8006cc8006ac8006cc0006cbc0060bc006eb8006cb80068b80066b80068b40066b40064b40060b4005eb40076ac0068ac0066ac0066a8005ca8005aa80058a4005aa000549c005298007894007694006c94006894006694005c94006490004a9000668c00548c004a8c007884006684004a8400668000428000407c007878007678006678005a78005478004a78004678004278004274004074003c74004070003c70003a70003e6c00386c00346400325c00305c007858007654003654002c54002c50002a5000784c00764c002c4c002a4c007648002c48002848002648002e44007640006e4000284000244000243c00203c002638002438002038002234002030001e2c001c2c00182c004028001e28001c28001628006e24001c2400142400761c006e1c006c1c00661c00201c00141c00121c007618006c18006618006018005a18004018001218000e18004014000c14007610005610003a10002c10000c10000a10007e0c00100c007808007608007408006608006408005a08004a08004808004608004208004008003e08003c08003a08001408000c08000a08000808007604006e04006c04006804006604006004005c04005a04005604004004001404000e04000c04000a04000804000404004400003000 21) = true := by decide +kernel
private theorem cert_L2_R1_pm1012_BASE : ckA 11 65 2 9 10 86 0xa941a931a83198317931783169316831a53195318531a431943184315431a5219521a42184215421a321932183214321194118411541193114310941084109310431a940a84098407940784069406840954085406540a930a8309830793069309530a43094308430743064305430a420942084207420542093208320732053204320194018401930183015301430152014201320094009300830053004300520042003200832083304220423 [] [] [(0, 12, 15, 0, 4, 15), (79, 2, 33, 81, 2, 33), (3, 61, 0, 3, 56, 0)] (.R 1063 0xab28008d14009b10008b10008d0c008b0c008b08009300009af80098f80092e80092d80092a8006c64003c64003a6000445c00425c004658004458004058004454003854003c48003a44004634002c34003a2400aa1c007e1c00820c00800c003c0c004608003808009a04002c00001a0000180040934540933d3a933d36933d4095353a95353695353693315593294095253a95253695252a95254d991108991146990d45990d4599094f9305038301037f014598fd4d86fd4c86fd4d98f94498f94c88f94f98f50898f53f92f54f98e102328d0d2a890d00790232710d2a713648651e48653604652946612446611e46611d466129446121445d22305d233e59223e59213e59203e592230591c46552230550d464d1e48492432491d4645233045213045163e35232a351d462523302555921d3f921d41a80d3a800d36800d1e480d24320d36040d4d98055592053f92054c88054c8801447c01194801184601163e01083e011f2c010d2a010c2a0100ab24009910009b0c00990c00990800a9040093040095000092fc009af80098f80088f80098f40094e80098e00094d80094a8005274004864003864004660004460004260003e58004654003e34002a30003e2000821c00860c00800c007e0c003208002408001008000608002a0041075140894553a33d17a33d11a33d03a33d44953d41933d40893d3a7b3d36713d55a93554a335519f353a813536813555a93136713155a9295499295199294f99293a81293681292a812955a9254d9925089925419525068b25498b194989193a81193681192a81194999155195114f95114d95114c95115193114f93114c93114d990d46990d45990d4f930d4d930d4c930d4c910d030f0d4599094c93094c91094987094887094589055403054f03054903054d89014a89014689010389014d98fd4598fd4d92fd4c92fd0392fd4986fd0786fd4d98f94c92f94492f94c94f54f92f54c92f54a88f54478ed4378ed4c94e14f92e14c92e14a88e14188e15004c94480a92250a51f50a53652912b588d29508d2b448d0d2a8d2b5889233a792400792948753466713350712846711f34713432713332713466653650650248653646652846652446651c4665363e65244661224661214661293261233261212e6150126150066121445d23325d2332591f2a59233e55223e5523325519464d23384d0248491e3a492432492144452330451e24451d24455112455012454f12454c12451120391e2a351c2a35162a35002a351f1e35131e35111e35151a314d062d4a062d51a62550a6254fa6254ca6252330251914211214211f0e211906211206210d022155a81d54981d43921d19141d12141d0d0a1d19061d12061d54021d4c021d49021d46021d44021d43021d41021d38021d4f101949021940021908021551a80d4ca80d49a80d44940d02480d24320d0898095090094c9009418809406c092d6409245209070a0955a8055498054f98055492054f92054c92054988054088050a0e05019201497c013a6c01386c010c5201045201153e01073e0118320117320116320115320100aa2c00262400160c006c08001604006c000074db00282f0088f40088f00080e80080d80080a8003a5000385000a64c00384c00364c003a48003844003834003a2c00931000930c0093040093000092f80092f40092e80092e00092d80092a800467800467400467000447000446c00466400466000446000445c00444c00444400462c00100c009204009b30009928009924009920009918005a8c00588c00588800508800507c00526400a66000a25c00a64400a24400984400a62400a22400982400a620009e20009a20009820008c20008a2000142000122000aa1c00a81c00a61c00981c00941c00921c008c1c00861c003e1c00161c00141c00101c00a60c00a20c009a0c00980c00100c000e0c005408005208009804001004000e04005200009936002023001e1f00a74800a94400a74400a74000a54000a34000a33c00ab3400a93400a73400a334009f3400a93000a730009f3000ab2800a92800a328009f28009b2800992800a924009f24009b24009524009920009318009310008d0c008b0c009504008d00008900008300008afc0080fc007ef4005eb4005cb00080a8007ea4006ca4006ca00066a00054a00052a000509c00529000aa78004874003c74004670003a7000446c006664004864003c6400a060004660003c60003a6000326000445c00385c00325c00305c00385000364c002e4c002c4c003c4800a044002c44002c40002a3c002c38003c34002c34002a3400a024009220002c2000941c00921c00861c002a1c00921800801800940c00920c00820c00300c009404009204008604008204008004007e04003c0000320000a33f009d42008f2a008f26008f2200850e007d06007d02007cfe0062bf0060bb004c9e00347a00347600347200346e002a66002a62002a5e00a74400a54400a74000a54000a73c00a73400a730009d2c00a12000972000930c00910c008b08008708008ef80088f80084f80088f00086f0007ce40064c40064c00064b4004c94005a8c00588c00568c00508c004a8c005288005088004688004684004484006c7c00527c00507c00467c00447c00427c00407c004670003e7000446c003e68003868004664003e64003a64003864004058003e58003858003258003058002e58003e54003c54003854003454003254003054002c5400464c003248002240003e3c00263c00223c00203c006834005634002a34001e34003e20006ef2006ae600468b00468700468300467f00144a000a3600ab5000a94c00a94800a74800a94400a74400a54400a74000a54000a34000a73c00a33c00ab3400a93400a73400a334009f3400a93000a73000a330009f30009b30009d2c00ab2800a92800a328009f28009b2800992800a92400a324009f24009b2400992400952400a120009920009720009918009318009b14009914009314008d1400a310009f10009b10009910009510009310008d10008b1000930c00910c008d0c008b0c00890c009308009108008b0800870800a904009f04009504009304008b0400890400a300009f00009300008d00008b00008900008300008afc0086fc0080fc008af80088f80084f8009ef40098f40094f40092f4008af40088f40080f4007ef40088f00086f00088ec0086ec0084ec0078ec009ee80092e80080e8007ae8007ce4007ae40076e4009ee00098e00094e00092e0008ae00088e00082e0007ae0009ed80098d80092d80080d80074d80070d80088d0007ad00068cc00a0c80066c80064c40064c00064b4005eb4005cb00058ac0092a80080a80068a8007ea4006ca40054a4006ca00066a00054a00052a000509c004c94006c90005290006c8c005a8c00588c00568c00528c00508c004a8c00488c005888005688005288005088004688005684004684004484005680006c7c00527c00507c00467c00447c00427c00407c00aa78004878004678004874004674003c74004670004470003e70003a7000446c003e68003868004664003e64003c64003a6400386400a66000a060004460004260003c60003a6000326000a25c009e5c00425c00385c00325c00305c003e58003858003258003058002e58003c54003854003454003254003054002c54003a5000385000a64c00464c00444c00384c00364c00324c002e4c002c4c003a4800324800a64400a24400a044009e44009844004444004244003844003044002c44002644002444002c40002240002a3c00263c00223c00203c002c38002238002038006834005634002a34002634002234001e34001c34005230001a3000aa2c00462c003a2c00322800242800a62400a22400a024009e2400982400302400262400222400a620009e20009a20009820009220008c20008a20003e20003220002e20002c20002420002220001a2000142000122000aa1c00a81c00a61c00981c00941c00921c008c1c00861c00321c002a1c00241c00221c001a1c00161c00141c00101c009e18009218008c18008a18008818008018001c18001018006814001a14001014000e14005210000a1000aa0c00a80c00a60c00a20c00a00c009e0c009a0c00980c00940c00920c00320c00300c00240c00220c00160c00140c00120c00100c000e0c00a008009008008808008608008208008008007a08007008006e08006c08006808006608006408005a08005608005408005208000e08000a0800aa0400a80400a604009e04009a04009804009404009204008c04008a04008804008604008204008004007e04007a04007004006804001a04001004000e04000c04000a04000604000404007c00007400007200006c00006a00005200004800004600004400003e00003c00001800000800000400 0 12 15 0 4 15 (.R 187 0x9f3400ab3000ab24009b24009b14009f10009f0c009b00009500009afc0092fc008af8008aec009ae80094e8009ad80094d800a27000526000486000385c005658004258003844004238002c38004434003c3400383400263400223400942c009220006c1400101400920c008a0c00880c009e08008004005404005204001404001004000604003200001c00000a0043893d02893d3f03355595310b95310bab290bab255595254d03254d89153e89150389150387154d03154f9b11038711448b0d5193014f93014a93014d03014a03014980fd0180fd449af94598f94588ed4586ed4584ed4f92e94a92e94d02e94a02e94f92d94c92d94a92d94d02d94a02d9081ad10154a50e2c85512e71340471016c65293a61243a6123445d1c445d2b4059212e592b1a5917444d003249010649293a45243a451e3a451c3a45161a39001a391c4635134635114635232c35222c351c2c35132c35112c35222a351e0035113a2d010629243a251d22250d2c214902214602214502214402214002213a02213602213402210d022119381d1c2a1d40021d36021d498c19448c19408c193602150802151e0015449a0d49800d3a800d36800d01800d36320d36000d078c09448a09418a09468609458609018609559a05539a054f9a050b9a05089a05039a054092053a92053692052a9205458c05438c05194605231a05550e053f0e05019201496c01174401193c01123c01033c010d2c01071a01051a01050801008b04008c1c008c18008a18008c04000800 79 2 33 81 2 33 (.R 478 0x7a0c00a6083d220d53a009532209502209032209531009111009031009530e09110e09030e09007a4400a008002208001008000e083d8a453d70453d68453838453438450238454510453d10453810453d0045539e21119e2102802153022153981d11981d02801d53021d38240d50a20940a2091c6809505a09539e053d9e014f2e0100a73c00a73000a30000a0b4007070006870009e5c007048009e44009844008a44007a44008a20007a2000801c00a60800a208005a0800220800a604007a0053133d53013d531331530131513901512f010004f55064b54088713888713488714026714410714010713810713410713804713404714f885d40885d44385d4f265d44265d40265d44105d40105d51045d4f045d44045d40045d4f884d40884d44104d40104d382249381049380e493804493800494f88454c88453888454552454426454f16454c16454510454410453d1045381045440e45380e45450c454f00454c00454400453800454f88254c88254426254410254f00254c00254400253888214580213d7421386c21173821380e2117022144821d38821d386c1d44101d40101d36101d111c190782094470093d70090854095146092d46091c46091746095300095000091200091100090300091738055326051726055300054f88014c88013888013d74013d7201386c010246015330015030011130010930014410013a10013610013804010088e00082e0007ae0007ad0007008007ae3007ef4007ae40088d000a0c800a0b400887000884c005244002238009e2c00982c008820008020007420006c2000682000542000382000262000222000821c00221c00460800380400260400880000300000100000020032a3412da3410011113d8afd0880e93d8ae50880d94454d10854d15164b50888a90880a9457ea5512e8d44107102425d01165d4f0c5d440c5d400c5d44104d293e454f3c454c3c45443c451f38451142391100394f822d17462d4f062d4c062d01062d441025448c21408c213a8c21368c212a8c211c3221133221110a2141941d110a1d4f9219174219211c19113c151e02151100153d9e0d389e0d089e0d07980d3d8a0d388a0d4f6c09235609215609039e050b92051c32051332051e2405191005121005001005190e05120e05000e054f6c014c6c01174601533c01503c01183c01113c01093c01083201073201008ae4008d10008b10008d00008900008af40080f4008ae0009318009314009504009500008afc007ef4008ae4009ed80098d800a2c800a2b40088a800568c00568400a67800a078009e78009878008878003e70003c6000465c003c4400423800922c00822c003c24008c2000542000322000242000321c00241c009218003c14009e0c00980c001c002d05450bab310bab25498b19499b150bab055593054f81054a8105550305519b014f9b015195014f95014a0301459afd3f92f54f88f54f74f50374f54f9ae94f94e9457ce54576e54f88e14f6ce1036ce14f9ad94f94d94c94d95104c94402a9512e8d2b2c8d2b2c854caa795322795022794f02794c02794402791f1a714402711e486123385d4f025d44024d40024d1e48452930452430454f02454c0245212c3941802d410e2d49062d41062d40062d41022d1e4825243025360a21340a211c0a21170a21130a21110a214f02214602214502214402214002213d02213a02213802213602212a02211c02211902211302210002211900211200210b941d110a1d40021d19001d12001d4f88194910194f02191726151e1a151c1a15131a15111a151e0015409a0d3a9a0d369a0d40940d3a940d36940d41920d40920d3a920d36920d3d8a0d388a0d4f880d4c880d080a090802090b94055592054f8805174405192605172605221a051e1a051c1a05131a05111a051914051214050a1005448a014f8801457c010152011848011232010332010e2c01080a01070a01009e20009e1800a208009e04 3 61 0 3 56 0 (.LM 4 0x60803a60903700900700c 2)))) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R0_pos3 : ckA 11 64 2 9 11 25 0xa8409840794069409540a5309530653094305430942093205320432019301530142013200930042003200832083304220423 [] [(4, 0, 15), (0, 7, 15)] [] (.L 50 0xe1615001c2c0016140e202d0b001500202c001c14001600051239101e2d001e2d101a2d0e14250e00150f20010b1a01050801001c28002038002034001214002840001824002a50001e30001e2c002c57002e5800223c002000001c00001a0000244700305c00264800203c002034001c34001a2c001a28001424001620001418001014000a10000c0c003008000a04002600000800 5 14) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R0_pos1 : ckA 12 130 3 10 11 36 0xba41a9418a417a41a641a541643126410641b950a9508a507a50a650b640a6407640a5406540b430a430643054302a4026402530164014300a400640053004300942094305320533 [] [(4, 0, 18), (0, 8, 18)] [] (.L 67 0x101201091001002024001220100025090021001200090e01002000000e00001e410f2a01070201002a3c00020015243d000825010c1d090a11013c011e3a01010801003c7400243c00121c001214003c04000c0400162700161b003e78002c48001c2c00407c002e5800223800428300305f001a42001a3e004484003a70003260002644001e30001a2800367200284f000e32000a2a004688003464002a50002a4800203c000e18000a1000460c000e0c003408000a04000804003a00003600002a00001000000800 0 16) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R0_pos2 : ckA 12 129 3 10 11 26 0xb950a9508a507a50a650b640a6407640a5406540a530a430643054302a40264025302430153014300a4005300942094305320533 [] [(6, 0, 18), (0, 8, 18)] [] (.L 51 0xf181d001e3000181c0f22310c001d002230001e1c00180007143d112031002031111c310f16290f001d1022010c1c01070c01001e2c00223c00223800141c002a44001a28002c54002034002030002200001e00001c00002e5b00305c002440002238001e38001c30001c2c00182400264b000a2e00082600081e00326000284c002240001628000e18000a0c003208000804002800000c00 7 15) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R0_pos0 : ckA 13 261 4 11 11 31 0xca60ba609b608b60b760c750b7508750b6507650c540b540754065403b50375036503640275025401b5017501650164015400b5006400a520a5306420643 [] [(6, 0, 21), (0, 11, 21)] [] (.L 65 0x1418010c160100283000182c1400310c002d0018000012310014250a2c01002c280028000026511600291332010a100100324c001000192c4d000c31002a21151c210c0e19152c01080c01002c4c00182400181c001e3300345800243c003668002a48002a38002c0000386f00225200224e003a70002e54002c4c002640002234001c3400305f000a42000a2a00083600081e003c74003260003258002c5400284c001424001c20001420001018000e18000a0c003c08000804003200001600000c00 0 20) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R1_pos3 : ckA 11 64 2 9 11 44 0xa941a931983179316931a53195316531a4319431843154319521a421842154215321194118411531094108410531a8409840794069409540a530953065309430543094205320194015300940093005300832083304220423 [] [(23, 3, 0), (3, 26, 0)] [] (.LM 112 0x3a680034081a3e751a0a09003e6800447c003414000a08224c7d1a4415220c15052e09004c88004c7c004418002e140656892b4689260289263c7d17021500568c004c78003e74004c04002e042b448d264a791f4a75220619264a05253c05170605005688004a78004a7400440c002e0c0006042b54892546792544752542750108151a061517061522340d17340d033405000c0c00101b003c68001420004478004474001828004404000804000e13004a88004a8400203000121c004e9400224000162400509f0024470052a0004a8c005488002648001a2c00489a00408e00408a003876001c370056a80054a4004c94004688004880004a7c004678003e7800427400406c00386c004468003a6400366000345c00325800305400284c001e38005618000c14000a1000540c00340c002e0c000a0c002e08002c08002808004604003c04003404002a00001e00 26) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R1_pos1 : ckA 12 130 3 10 11 45 0xba51ba41a9418a417a41b641a6417641b541a54195416541a631b5319531653164312a51295126411a510a5109510641b950a9508a507a50a650b640a6407640a5406540a53064302a5026400a500a4006400942094305320533 [] [(23, 3, 0), (3, 24, 0)] [] (.LM 113 0x306e003c6c0030081b4079180a0900406c004680003014000a08234e81184615230c15052e09004e8c004e80004618002e1406588d2c488d27028d273e81170215005890004e7c004078004e04002e042c4691274c7d204c79230619274c05263e0517060500588c004c7c004c7800460c002e0c0006042c568d26487d26467926447901081518061517061523300d17300d033005000c0c00101b003e6c00142000467c004678001828004604000804000e13004c8c004c8800203000121c005098004c9000568c0022400016240052a3004a9e00429200428e003a7a0024470054a4004a84004478004270003a70003c68003864002648001a2c002c6a002a66001c370058ac0056a8004e9800488c004c8000487c00407c00466000305c00284c001e38005818000c14000a1000560c00300c002e0c000a0c002e08002c08002808004804003e04003004002a00001e00 27) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R1_pos2 : ckA 12 129 3 10 11 79 0xba51ba41a9418a417a41b641a64196417641b541a54195416541b631a6317631b53195316531b431a431943164312a5129512a4126411a510a5109510a410641b950a9508a5089507a507950a6509650b940a9408a407a40b640a64096407640a540954065403a90b630a6309630a53095306530b430a430643054302a502a4026402540253024301a400a500a4006400540053004300942094305320533 [] [(51, 3, 0), (3, 55, 0)] [(0, 11, 18, 0, 4, 18)] (.R 818 0x76e80074e4007c6c00766c007c64006e2800801c007c180016001b72f91972f91b72ed3a88e53e80e53b80e50a66dd3b486d39366539801d407c1d397c1d377c1d39021d398019407c19397c193e0e19390219000a113980050560010b1a01006ecc006628006ecf0088e80080e4007adc00769000726c007c1c006014001a003a93113780f5247ced2402ed4088e51b88e53710293794213792213790213e821d14001d306415300215308805244c05074c010d2601070a01040a010080dc0089000092e80088e40092dc0088c0007c90002634009420009020006e2000821c004c1c006414004c04000a00378125300d11449301244cf91b02f94980e94092e54988e5447ce53b7ce54902e51b02e53e729939049939046d133035132e351822353788214a7c214812214412214a062141021d40021d3e021d39021d37021d26021d00021d4402194002193e02193902193210150802154a7c0d4a6e0d397c09267205080e050588010180014070010d2e014412010093100093000094f8007ce40080e00094dc00886c003044002e34009024008824009220007c20006420004c1c00101c006018000e18000e14007208007204003604000e04000c04098b21099d15099d114e8b11490311060311497d01387d014903014a92f93e8ae53e92e14090e14a92dd497cdd4404c13e04993e049144046d3e046d1850451a263d1722351a26291a1e294806253e8a21320e2149022132022141021d40021d3e021d26021d3004190702153e920d3e900d37900d440209390209079205069205398a052604052404051b0405009d140092f80080f4008ae40092e00090e000506000344c005044002e4400343c003428008824008a2000641c00101400900c008808007c08000c08009204006404000404002800000e004e89154990f90790f90690f94090f54090e54588e53e88e5497ae5487ae54994e14990e1487ce14978e14878e14078e14a90dd4990dd282c610026511a444d283c45173c451a443d22263d1a44292226294406254806214502213e022132101d32061d080215487c0d486e0d0606094402093e0209499005398805487c05321005320605080605020605079001487c013e7001134401009d100090f80092f40090f40092f00090f00080f00088e40094e0007ce00090dc00505800444c003c44006628007c2000642000880c007c0c00640c0006080010040006043e8b294e9b154d91154a91154e9b114991114491014a8af9498af9488af94a88f94888f90602f94990f54090f54988f54888f54886f54990f14090f14988f14888f14886f1447af1437af14470f1407ced4990e54090e54988e54888e54588e5447ae5407ae53e7ae54990e14090e14a88e14988e14888e13e88e1447ae14078e13e78e13d78e1488add4a88dd4888dd457cdd264a91284261284259282e5918424d223c4d285a451e38451e26451b2e3d1a2e3d22263d19263d17263d003835171e35131e35222629370629330629050e21010e214a06214906214806214506214406213e062137062132062101062114101d0a101d32061d0f061d0a061d08061d498a19488a19490e19480e194402150702154a9a0d489a0d07920d3e8a0d3e820d446e0d3e6e0d326e0d32660d02440d22260d060e0d036609245a09224c09060a09488805408205447c05397a05036e050188014470010b4c01044c011c42011c3c01133c01009c2400120c006008001200006ac3002027007cdc0074d4002e40002c4000323c002e3c0088f80088f40088ec0088e80088e00088dc0088c0004264004060003c5c004258003a5800424c003c4c00921c00901c00821c00801c008814000e0c008804000e04001c1f00911400911000910c0090f0005084004e80005078004e7400505c00243800942000940c00920c004c08009004004c00009b28009524009b2000952000932000951c009d14009b14009514009314009114009b10009510009310008b1000910c0088f80080f80080f4007cf4007adc0054a000529c007298004c94005a90004a9000427000345c004258002e5800444c00344c003848003844002c40003834001a2c009220009020008a2000921c00901c008a1800881800881400920c00900c008a0c00880c00820c008a04008804008204007a04003c00002e0000280000260000972b008d26008d22008d1e00851600851200850e007f06007f020078f60058ab0056a7004692002a5e002a5a00225200224e00992c008f0c008d080088f40086f40080f0007ef0007cf0007af00084e00078e0007ad80070d0005ab0005aac005aa0004684005078004278003e7000426000505c00365c00325c00424c003c4c00324c002e4c005a44002e44002a4400264400244400263c001e34001c34002230001a300062da005ed200428300427f00103e00102a000a32009d34009b3000992c009b28009524009b2000952000932000951c009d14009b14009514009314009114009b10009510009310009110008b1000910c008f0c008d080093000091000089000083000094f80092f80090f8008af80088f80082f80080f80088f40086f40080f4007cf40088f00086f00080f0007ef0007cf0007af00088ec0080ec007cec0088e80080e80076e80080e4007ce4007ae40076e40074e40084e00080e0007ce0007ae00078e00094dc0090dc008adc0088dc0080dc007cdc007adc007ad80074d40070d0006ecc006ec80066c80088c00064c0005cb4005ab0005aac005aa00054a000529c007298004c94007690005a90004c90004a90004c88005084004684004484004e80005078004478004278004e74004270003e70003c7000726c00486c00446800426400366400346400506000426000406000505c003c5c00365c00345c00325c003a58003058002e5800345000424c003c4c00344c00324c00304c002e4c00284c003848005a44005044003044002e44002a44002644002444002e40002c4000323c002e3c00263c002438002634002234001e34001c34002230001a30004c2c001a2c002628001e28009c24009420009220009020008a2000282000142000122000921c00901c00821c00801c00281c001e1c00141c00101c009218009018008a18008818007c18000e18008814006414001014000e14000c14004c10000a10009c0c009a0c00940c00920c00900c008a0c00880c006e0c00660c00260c001e0c00140c00120c00100c000e0c008808007c08007208006608006408006208006008005c08005a08004c08003608000c08000a08009204009004008a04008804008204008004007c04007a04007604007204006e04006404000e04000c04000a04000604000404007000006000005e00004c00004400004200003c00003800003400001600000800 0 11 18 0 4 18 (.LM 30 0x281c14341d1a141d14001d070a0100341c00141c000a00073269071e69073665071e6507363d07143d076e2937801d1b7c1d197c1d1b721d19721d1b0c1d1b021d1b7c191b72191b02191b760505080100766c007604000800 7)) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R1_pos0 : ckA 13 261 4 11 11 80 0xcb61cb51ba519b518b51c751b751a7518751c651b651a6517651c741b7418741c641a6417641c541b541a54175413b613a613b5137512b611b610b610a610b510751ca60ba609b609a608b608a60b760a760ca50ba509b508b50c750b750a7508750b650a65076504ba0c740b740a740b640a6407640c540b540754065403b603b5037503650364035401b500b600b5007500650064005400a520a5306420643 [] [(51, 3, 0), (3, 52, 0)] [(0, 11, 21, 0, 4, 21)] (.R 843 0x78ec0076e8007e6c00786c007e6400682800821c007e180016001b74fd1974fd1b74f13b8ae93f82e93c82e90a66d13c486d3a36653a821d417e1d3a7e1d347e1d3a021d3a8219417e193a7e193f0e193a0219000a113a82050560010b1a010068cc0066280070d30070cf008aec0082e8007ce000789000746c007e1c006014001a003b95153882f9247ef12402f1418ae91b8ae93410293496213494213492213f841d14001d306415300215308a05244c05074c010d2601070a01040a010082e00082d0008b040094ec008ae80094d0008ac0007e9000263400962000922000682000841c004c1c006414004c04000a00348329300d15459505244cfd1b02fd4a82ed4194e94a8ae9457ee93c7ee94a02e91b02e93f74993a04993a046d133035132e35182235348a214b7e214912214512214b062142021d41021d3f021d3a021d34021d26021d00021d4502194102193f02193a02193210150802154b7e0d4b700d4b680d3a7e09267405080e05058a010182014172010d2e014512010095140095040096fc007ee80082e40096e00096d0008a6c003044002e34009224008a24009420007e20006420004c1c00101c006018000e18000e14007408007404003604000e04000c04098d25099f19099f154f8d154a03150603154a7f05397f054a03054b94fd3f8ce93f94e54192e54b94e14a7ee14b94d14a7ed14504c13f04993f049145046d3f046d1850451a263d1722351a26291a1e294906253f8c21320e214a022132022142021d41021d3f021d26021d3004190702153f940d3f920d38920d34920d4502093a02090794050694053a8c052604052404051b0405009f180094fc0082f8008ce80094e40092e400506000344c005044002e4400343c003428008a24008c2000641c00101400920c008a08007e08000c08009404006404000404002800000e004f8b194a92fd0792fd0692fd4192f94192e9468ae93f8ae94a7ce9497ce94a96e54a92e5497ee54a7ae5497ae5417ae54b92e14a92e14b92d14a92d1282c610026511a444d283c45173c451a443d22263d1a44292226294506254906214602213f022132101d32061d080215497e0d49700d49680d0606094502093f02094a92053a8a05497e05321005320605080605020605079201497e013f7201134401009f140092fc0094f80092f80094f40092f40082f4008ae80096e4007ee40092e00092d000505800444c003c44006628007e20006420008a0c007e0c00700c00640c0006080010040006043f8d2d4f9d194e93194b93194f9d154a93154593054b8cfd4a8cfd498cfd4b8afd498afd0602fd4a92f94192f94a8af9498af94988f94a92f54192f54a8af5498af54988f5457cf5447cf54572f5417ef14a92e94192e94a8ae9498ae9468ae9457ce9417ce93f7ce94a92e54192e54b8ae54a8ae5498ae53f8ae5457ce5417ae53f7ae53e7ae5498ce14b8ae1498ae1467ee1498cd14b8ad1498ad1467ed1264a91284261284259282e5918424d223c4d285a451e38451e26451b2e3d1a2e3d22263d19263d17263d003835171e35131e35222629340629330629050e21010e214b06214a06214906214606214506213f062134062132062101062114101d0a101d32061d0f061d0a061d08061d4a8c19498c194a0e19490e194502150702154b9c0d499c0d07940d3f8c0d3f840d45680d3f680d38680d32680d32660d02440d22260d060e0d036609245a09224c09060a09498a05418405457e053a7c05036805018a014572010b4c01044c011c42011c3c01133c01009e2400120c006008001200006cc3002027007ee00076d8002e40002c4000323c002e3c008afc008af8008af0008aec008ae4008ae0008ad0008ac0004264004060003c5c004258003a5800424c003c4c00941c00921c00841c00821c008a14000e0c008a04000e04001c1f0093180093140093100092f4005084004e80005078004e7400505c00243800962000960c00940c004c08009204004c00009d2c009728009d24009724009524009720009f18009d18009718009518009318009d14009714009514008d14009310008afc0082fc0082f8007ef8007ce00054a000529c007498004c94005a90004a9000427000345c004258002e5800444c00344c003848003844002c40003834001a2c009420009220008c2000941c00921c008c18008a18008a1400940c00920c008c0c008a0c00840c008c04008a04008404007c04003c00002e0000280000260000992f008f2a008f26008f2200871a00871600871200810a008106007afa0058ab0056a7004692002a5e002a5a00225200224e009b30009110008f0c008af80088f80082f40080f4007ef4007cf40086e4007ae4007cdc0072d4005ab0005aac005aa0004684005078004278003e7000426000505c00365c00325c00424c003c4c00324c002e4c005a44002e44002a4400264400244400263c001e34001c34002230001a300062de005ed600428300427f00103e00102a000a32009f38009d34009b30009d2c009728009d24009724009524009720009f18009d18009718009518009318009d14009714009514009314008d14009310009110008f0c009504009304008b040085040096fc0094fc0092fc008cfc008afc0084fc0082fc008af80088f80082f8007ef8008af40088f40082f40080f4007ef4007cf4008af00082f0007ef0008aec0082ec0078ec0082e8007ee8007ce80078e80076e80086e40082e4007ee4007ce4007ae40096e00092e0008ce0008ae00082e0007ee0007ce0007cdc0076d80072d40096d00092d0008cd0008ad00082d0007ed00070d00068cc0068c80066c8008ac00064c0005cb4005ab0005aac005aa00054a000529c007498004c94007890005a90004c90004a90004c88005084004684004484004e80005078004478004278004e74004270003e70003c7000746c00486c00446800426400366400346400506000426000406000505c003c5c00365c00345c00325c003a58003058002e5800345000424c003c4c00344c00324c00304c002e4c00284c003848005a44005044003044002e44002a44002644002444002e40002c4000323c002e3c00263c002438002634002234001e34001c34002230001a30004c2c001a2c002628001e28009e24009620009420009220008c2000282000142000122000941c00921c00841c00821c00281c001e1c00141c00101c009418009218008c18008a18007e18000e18008a14006414001014000e14000c14004c10000a10009e0c009c0c00960c00940c00920c008c0c008a0c00680c00660c00260c001e0c00140c00120c00100c000e0c008a08007e08007408006608006408006208006008005c08005a08004c08003608000c08000a08009404009204008c04008a04008404008204007e04007c04007804007404006804006404000e04000c04000a04000604000404007200006000005e00004c00004400004200003c00003800003400001600000800 0 11 21 0 4 21 (.LM 30 0x281c14341d1a141d14001d070a0100341c00141c000a00073269071e69073665071e6507363d07143d07682934821d1b7e1d197e1d1b741d19741d1b0c1d1b021d1b7e191b74191b02191b780505080100786c007804000800 7)) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R2_pos3 : ckA 11 1 2 9 11 76 0xa931a83198317931783169316831a5319531853175316531a43194318431743164315431a421842174216421542153211841153108410531a84098407940784069406840954085407540a830983079306930a5309530853075306530943084306430543094208420742064205420932083207320632053204320154019301530143014200540093008300530042003200832083304220423 [] [(70, 2, 33), (2, 72, 33)] [] (.L 408 0x272e09004e08002e08272c09172409002c08002408129409272c09171209161209270809004e5c004e58009408002c0800120800080827505d275059282e59168c09048c090988090488094a2609090c09090209040209028c0546880509880502880500505c005058008824008c08008808002608000c08008804047d1928525d29305d2852592930594a8a09468a09448a09138a09128a09068a091306094486054372050086e4005260007c10008a08001208000c08000608047d190403191291154a8f15488f15138f15128f15068915458d11047f11047ef90402f9437ee5437ce529426129326127505d28405d29325d273e59293259470e4d450e4d47064d45064d47941d45941d458819273e1102440d22280d1396090396091392094b90094a9009499009459009139009129009039009448609098609068609457a09437a09224c09044c09040a09468605467c05437c053e7205007ce400426000386000405c008824008624008a18008818008618007c10007c04001c2700181b0086fc0086f80086f4005284005080005070005264002a38002030008604009114008d10008d0c008cf8007ce40056a40054a0008c5800365800345400944c00924c00904c009448009048008e4800344000941c008e1c008818008618007e1000900c00260c009008004c08007c0400911b005aaf0058ab00952400972000952000932000951c00931c00911c009514008f14008d10008b1000890c008d08008b080087080085040083000088fc0086fc007ef8008af40086f40084f4007cf4007af00078ec0080e80076e8007ce0007ae00070dc006ed8006cd40074d0006ad00070cc0068c8005cb4005cb0004c94004a9000488c004684004274003c6c003c6800526400426000326000405c00325c00305c003e58003258002e58002c54004450003a5000325000964c008e4c008a4c00284c009448002648002444002240002a3c00203c002834001c2c00182c001e28001628003e100062ce0060ca00428300427f00427b001036000a2a00972800972400952400972000952000932000951c00931c00911c009514009114008f14008d14008d10008b10008d0c00890c008d08008b080087080085040083000088fc0086fc008cf80086f8007ef8008af40086f40084f4007cf4007af00078ec0080e80076e80086e4007ee4007ce4007ce0007ae00070dc006ed8006cd40074d0006ad00070cc0068c8005eb8005cb4005cb00056a40054a00052a000509c004c94004a9000488c004c88005284004684004484005080004e7c004274005070003c6c003c68005264003860003260004e5c00325c00305c008c58003658003258003058002e58003454002c54003a5000325000964c00944c00924c00904c008e4c008a4c00284c009448009048008e48008a48002e48002648002444003440002240002a3c00203c002a38002834002030001c2c00182c001e28001628008824008624002e24002c2400941c008e1c008a1c00261c008a18008818008618001218008c10008810007e10007c10004e10004c10003e10000a1000960c00940c00900c008e0c008a0c00280c00260c00100c000e0c009008008c08008a08007a08006208005e08004e08004c08000a08000808008c04008804008604007e04007c04007204000c04000a04000804000404006000004400 2 39) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R2_pos1 : ckA 12 129 2 10 11 61 0xb541ba31a9318a317a316a316931b531a53195316531b431a43194315431b521a5216521b42194215421932153211a41194115310a4109410531b940a940b930a9308a306a30b530a5306530a4306430543064205420a32063205320432015401a3015301430142005400a300530043004200932093304220423 [] [(55, 2, 36), (2, 56, 36)] [] (.L 548 0x38364d1b2a4d38204d383e41380441103a0900707c00706c00365400704c003e40003a4010547d38447d103a7d10547538446d223e6d153e6d220c6d1f6a551f0c551f0a551b0a55383a4d1d2a4d38044d1f0a41225a191b3e191510191b0a191502191b3e15150215006a7c00547c00447c005474006a54003e54003a54005440002a20005a18003e18003e14002608002a04135ee1106ea92d5489353a7d2a3a7d223a7d153a7d2a62752262752a4e753104752204753578551d78551d045538044d2f044d380441152e211f3a191f08192d02192202191f3a151d0415131009157805004a8b006ea800549c006288005488007874006a74006274004474007854005e4c005440002e20003e18003a18002a18001018003a14001014000c14000c10006208004a08004408002a08002608002008001008000a08000c04000a041f54d51304bd376aa91004a92a629d2a047d35027d314e753c04753504753104752a04752204751004753c2e553c28553c6a511d04192d02191f02191d0415060211316e092a6e09256e09226e09156e09136e09106e09056e093c6a09316a092a6a09156a09086a09056a093158092a58092c5209080c09050c093c0209310209080209050209026e053c6a05376a05086a05066a05056a05026a0500785c0078d4006aa80058a400629c006a74006a54006a50006a20003a18006e08006a08000c08006a041b5ee13568a92c68a531609d2a609d37689537688938047d3804753504751d0419386c09376c09356c09066c09385e093568053454050070bc0068a80068a400609c006894007088006888006a7c005e6c003e6c003a40006c08002008001008000c082a62dd0562dd066ad9366ed53768c5386cbd3804bd3154b13762a93562a93462a93760a93460a92c68a53460a5345ea531609d30529d2a529d34629537609534609531549534628938608937608934608931548938048938047d35047d1538753804751f04751004751f3c6d1f386d38046d2f046d1d2e551c2e551b2e55171a21366a19376215356215151415370c15350c151f08150602113670091070093c6809356809086809066809365e09345e093154091b3c090508093768053760053460053054050054940060a80060a4006094006088006a20006820001a20006e18006c18006a18006818005a18006004000c04001a2300161b0068c40068c00068bc00785c00385c003854006e40002434001e2c003a080068040070d8006ed4006cd4006ed0006ad0006ecc0078c4006ec4006ac40068c4006ec00062c00070bc0068bc0060a80058a80058a40054a4004e74003e70003a70003c6c00386c00365c00365400704c006e4c002a4c002848007040006e40002a4000283c002a28006a18006818006214007008006204006004005a040072e30072df0064d60064d20064ce005cc6005cc2005cbe0056b60056b20050a600346e0074e4006ccc006cbc0066bc0064b80060a4005ea40056a0005c98005098005290004c8c003460003a5c00385c00365c003058006e54002e54007850006a50002e50002648002c4400704000203c002438001e38002e34002230001a28001628001c2400142400429200408e00305f000e320008260076e80074e40070d8006ed80078d4006ed4006cd40078d0006ed0006ad0006ecc006ccc0078c4006ec4006ac40068c40070c0006ec00068c00062c00070bc006cbc0068bc0066bc0064b80068b00062b0006ea8006aa80068a80062a80060a8005aa80058a80060a4005ea40058a40054a40056a000549c00529c005c98005098006e94006894006294006094005494005290004c8c007088006e8800688800628800608800548800547c00447c003e78004e74003e74003e70003a70003c6c00386c003460003260003a5c00385c00365c003058007854006e54003a54003854003654002e54007850006a50002e50002a5000704c006e4c002a4c002848002648002c44007040006e40002a4000264000283c00203c002438001e38002434002230001e2c001a28001628001c24001424006a20006820002a20002620001a20006e18006c18006a18006818005a18001018006e14006a14006214003e14002014001414001014000c14003e10000c10000a1000760c000e0c007008006e08006c08006208005e08005408005208004a08004408004208003e08003c08003a08000a08000808006e04006a04006804006204006004005a04005404004404003e04000c04000a04000804000404004000003200 19 56) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R2_pos2 : ckA 12 65 2 10 11 79 0xb541ba31b931a9318a3189317a3179316a316931b531a53195316531b431a43194315431a5216521b4219421542153211941153109410531b940a9408a4089406a406940a54095408540b930a9308a306a30b530a530953085306530a43094305430a4209420842074205420a32093208320532043201a40194015401a301530143014200a40094005400a30093005300430042003200932093304220423 [] [(72, 2, 36), (2, 74, 36)] [] (.L 483 0x2a36090054080036082a34091b2c09003408002c080214a92a34291b9c091a9c090a9c091698090a0e092a080900546c00546800542800141c001418000e18009c08009808003408000e08000808000e04000c040287390275394e890d2a566d2a56692b36692a56292b36292a02294e90094390091a90090a90090790090490093a78094e74093c72094c2e094e02090a02090702090402090290054e88054888050a8805078805068805009d10009ce80078e400566c005668008828005628009008002e08008804047f214e86e93c86e52b586d2c386d2b58692c38692b58292c16294c8e09488e09178e09168e091706094486054374050086e80086e400587000582c007e10008e08001408000e08000608078921047f2104032116951d4c931d4a931d17931d16931d488d110480fd0402fd4e80e94380e9437ee93c86e5437ee5437ce52c48712c3a712a566d2b466d2c3a6d2a44692c3a6949105d47105d49065d47065d2c482d24382d2c182d2c182949982147982148881d448019440e192a4411024a0d25300d179a09039a091796094d94094c94094b94094794091794091694090394094e86090a8609078609477c09437c09255209045209040a09488605487e05437e053f740500583000263300242f003a4c00384c00384800382c007ee8007ee4004074004870003e7000466c009c2800902800882800862800901c00881c00861c007e10007e04000e0400222b001e1f0087000086fc0086f800589000568c00588000567c00587400985c00965c00945c009858009458003244002a3c00583000982000940c00520800860400992c009b2800992800992400972400952400951c009110008d10008d0c00890c008d08009d000089000087000090fc0080fc0086f8007ee80078e80078e4005cb0005aac0052a000509c004870003a7000466c003a6c004468003a68003c64004a60009a5c00925c008e5c009858009258003c5400384c00922000881c00861c008018008010002e0c009408007e0400952300951b008b26008b1e00831200830e00830a007b02007afe007afa0076f20070e60060bb005eb7004c9e00327600327200326e00326a00286200285e00285a00992800972800992400972400991c008b08008ef80084f80082f4007ee4007ce40076e0007adc0070dc0072d8006ed40062c00062bc004c90005880004880004278005874004060003a60003250002a50003040002238001e38002834001c340044100068da0066d600488f00488b004887001242000a36009b30009b2c00992c009b28009928009728009924009724009524009d2000991c00951c00931c00911c009118009d10009110008d10009d0c00910c008d0c00890c008d08008b08009d000089000087000090fc0086fc0080fc008ef80086f80084f80082f40086f0009ce80086e80080e8007ee80078e8007ee4007ce40078e40076e0007adc0070dc0072d8006ed40064c40062c00062bc005cb0005aac0058ac0056a80052a000509c005294005890004c90004a9000568c00548800588000488000567c004278005874004074003e70003a70009c6c00546c003a6c00386c009c68009068003a68003868003668003c64004060003a60009a5c00985c00965c00945c00925c008e5c009858009458009258008e58003658003c54003250002a50003a4c00384c003848003244003040002a3c002238001e38002834001c3400583000382c00182c009c28009028008828008628003628003428001828001628009820009220008e20002e2000901c00881c00861c00141c008818008018001418000e18009010008010007e10005410005210004410000a10009a0c00980c00940c00920c008e0c00300c002e0c00180c00160c00120c00100c009408009008008e08007c08007408007208006808006408005408005208000a08000808009004008804008604008004007e04007404005404000e04000c04000a04000804000404006600004a00 2 42) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_R2_pos0 : ckA 13 321 2 11 11 62 0xc541cb31ba319b318b317b317a316b316a31c531b531a5316531c431b431a4315431c521b5216521c421a4215421a32153211b411a4115310b410a410531ca40ba40ca30ba309b306b30c530b5306530b43054302ba074205420b3205320432015401b3015301430142005400b300530043004200a320a3304220423 [] [(56, 2, 39), (2, 57, 39)] [] (.L 614 0x1e2649003c4800264800261405364d1e72491372491e38491e10491e04491c04491e5e211b60151336151b02151272091238091b56051b52051b48051b4205007278005e7800606c00566c00526c00486c00426c00724c00284c0072480038480036140036043942792f3879303c6d2b3c6d293c6d243c6d213c6d2b386d24386d21386d30346d2b346d29346d24346d21346d290c6d240c6d210c6d303c692b3c69293c69243c69213c69290c69240c69210c6939424d213c4d210c4d140a4d3904491c04491e0c212958192458192158191b3c191a3c19133c191b0a191a0a19130a191b3c151a3c15133c151b3c05005eac006078005678005278004878004278005e7000567000487000427000606c00526c006068005e20005818003c18003c14002814002408003c04125ce51b38c11a38c12f68ad1b38a52c52912c52853038792f38792b3879293879243879213879010a792b68712960712460712160713052712f5271294c713404713004712f04712b04712904712404712104713904492e04491c04492f0c211e0c211e08212f02211e38191e08191c04192f02192c02192902192402192102191e38151c0415140215127a090048870068bc0068ac005298006090005290006084005284006870006070005e70005670005270004870004270005c48005e20003c20005e18003c18003818001018003814001014000c14001010000c10007a08006808006008005e08005608005208004808004208002408000c08000a08002804001004000c04000a040266f50252f50252d13d68cd3402bd1204b93452ad1c52ad0252ad3402ad0268a52960993004792b0479290479296871304c713404713004712f04712b04712904712404712104712f02211e02211c04192f02192c02191e02191c04150802110602113d70093470093370093070092f70092b70092970092470092170091270090670090570093056092956093d52093452092b50093d02093402093002090602090502090270053d6805386805146805086805066805056805007ad0007aa40068a40056a0006098006850006820007008006804135ce53d66a53466a52b66a1305e99295e99386691386685390479396e09386e09395c093466053352050072b80066a40066a0005e98006690007284006684003c6800724c006e08000c080668e12960e10560e1386cd13866c13466bd0666bd396eb93904b92f66ad3052ad3d60a53860a53460a53360a5385ea5335ea52b66a1335ea1335ca1305e992f5099295099336091385e91335e91305291336085395e85385e85335e853052853904853904793002791e04711e3a691e36691c36691e364d14364d39044d386819386015346015141415380c15340c151e08150802110602113772093d6609346609066609375c09335c09305209133809050809386605385e05335e052b58052f5205005290005ea4005ea0005e90005e84006820007018006818006618005818005e04001004000c04001a2300161b0066c00066bc0066b8003650002234001e2c0038080066040072dc0070d0006cd0006ccc0068cc006cc8007ac00070c00068c00066c00070bc0068bc0060bc0072b80066b8005ea40056a40056a00052a0006078004c70003c6c00386c003a68003668005c4c00284400283c002828006818006618005e18006014007208006004005e040058040074e70074e30074db006ade0062d20062ce0062ca005ac2005abe005aba0054b20054ae004ea200326a00224a0076e8006ac8006eb80064b80062b4005ea0005ca000549c005a94004e9400508c004a8800325c002e54006850002c50002a40002238001e38002030001a28001628001c24001424003c0400408e003e8a002e5b000e320008260078ec0076e8007ae00072dc0070dc0070d8007ad00070d0006cd0007acc0070cc006ccc0068cc006cc8006ac8007ac00070c00068c00066c00072bc0070bc0068bc0066bc0060bc0072b8006eb80066b80064b80062b40070ac0068ac0066ac0060ac005eac0058ac007aa40070a40068a40066a40060a4005ea40058a40056a4005ea0005ca00056a00052a000549c005298005098005a94004e94007090006690006090005e9000529000508c004a88007284007084006684006084005e84005284006078005e78005278004878004278003c74004c70003c70003c6c00386c003a6800386800366800325c00305c002e54006850003650002c50005c4c003c4c00384c00364c00284c007a48007248007048002648002844002a4000283c002238001e38002234002030001e2c001a28001628001c24001424006820002420007018006818006618005e18005818001018007014006814006014003c14001414001014000c14003c10001010000c10000a1000780c000e0c007208007008006e08006008005e08005c08005208005008004808004208004008003c08003808002608000a08000808007004006804006604006004005e04005804005604005204004804004204003c04000c04000a04000804000404003e00003000 18 30) = true := by decide +kernel
private theorem cert_L2_R1_pm3012_BASE : ckA 11 65 2 9 11 87 0xa941a931a83198317931783169316831a531953185316531a431943184315431a52195216521a42184215421a3219321832153211941184115411931183115310941084109310531a940a84098407940784069406840a54095408540a930a830983079306930a530953085306530943084305430a52095208520a420942084205420a320932083205320432019401930153014301420132009400930083005300430042003200832083304220423 [] [] [(80, 2, 33, 82, 2, 33), (0, 11, 15, 0, 4, 15), (54, 3, 0, 60, 3, 0)] (.R 1024 0xad24009d2400ab14009d1400a10c0086f8008af400a0f0008aec00a0d8004644004444003844003444002e44008a3c003034009428008a2400862400641c00121c000e18000e14000e10000c10008a0c00860c00a008007c04000e04000c040287410aad290aad255695254e03255587154e87153d87150387155585150f85150985150385154e0315559d0d509d0d09850d03850d438b094394f9439cf5459af5509cf14e86f14584ed4574dd509cd94e86d91a46552354452254451c54451a54451754451c283d1822354306293f062546021d45021d43021d32021d1922190a02150702150f16113faa0d439c0d05020d509c09438a094e8609458409569c05509c050a9c05079c05069c05039c055694053e940500ad28009d0c008b0800aafc0094f8009cf4009af4008ae800a0c000546800566400865400465400385000544400324400304400383c001e2c007e0c009c04002a00000e003099453099415693294e9b0d079b0d069b0d459b09557cfd097cfd037cfd459af94a92f94392f94e84f94d84f94ea0f54e9af54d86f54e82f54d82f54582f5509af14e9af1079af1069af14582e9509ad94e9ad9069ad94d02c12a2e693230652b30653256612328550028554302551c46512a3e45183e451900451c463d23283d0f262d4e9a055692053e92054d8605079a014d8601437a0114460100ad24009b0c00ab08009d08009b08009d04009b04008b0400aaf80092f800a0f40086f4009af0009ad80098c000566000545c004650003e4400564000843c00262c005628008424007c2400840c007c0c000608002a040022004395553f935530115130114d4395413f934156ab3955a1393f933556ab29559b29509b2956ab254e9b25499b1555950d50950d4e950d4d950d55930d50930d4d930d06030d4e9b09459b095593094e93094d93090f93090993090393094d91094e9b05459b054e93054d93054d9105498505488505497b05558afd4e9af9459af95592f94e92f94d92f94a92f90992f90392f94984f94584f94384f94e9af5459af55092f54e92f54d92f54392f54984f54582f54382f54282f54d94f15092f14d92f14a86f14586ed4586e94376e94586e14376e1457edd4d94d95092d94d92d94a86d93450c91804c95104c14c04c14d02c14c02c14902c13f4e8d3e4e8d384e8d2d36711136710c36710c34712a30712d546d2a44691f44692d36693230652b30653200652b54613246612b4661024661321e612a445d2a305d2328550428552300551a4451233e510b284d0b244d2a60451f3a45003a451f28450028452b54412b46412a304123304132623d1c303d31283d23283d0b1a3d50063d4d063d49063d1f3a35003a35181e35141e352d18352a18352d60312a6031234c2d14442d143a2d12182d2b54292b46292330294e06294a0629430629010e255006254e06254a0625490625302621509c1d15121d0f121d0f061d09061d4e94194d9419003a191d1a191512190f12194e0e194d0e19360a190f06192b6215490215070215144411143a110c0a1150aa0d4daa0d49aa0d43940d438c0d02460d23280d060e0d05020d4e9a095190094d90094c9009234e0956aa05559a05509a054c9a055592055092054d92054c9205159205458c054986053e8405019201497a013262010b4e01044e01314c012644011d44011d3e01143e011128013204013104010068a000ac2800542800141400141000140c0014040014000072d300202b0086f00086ec007ee4007edc007ed0007ea0003040002e4000303c00363000343000302800930c0093080093000092fc0092f40092f00092e40092d80092d00092a000447000446c004268003e6000445c003c5c004450003e5000a01c009c1c009a1c008c1c008a1c009214000e0c009204000e04001c1f009b28009b24009b20009b0400548c004c8c00548800528400547c00527800547000546c00546000544000a03c00243800243000542800a02400a82000a62000a80c00a00c009c0c004e08009a04004e0000ab4c00a94c00a74400a54400ab4000ad3800ab3800a13800ab3400a134009d3400a130009b3000ad2800ab2800a128009d28009b2800ab2400a124009d24009524009b2000ab1400930c008b0c008b080087080084f00092c0005aa80058a4007ea00068a0007e9c007c9c00709c006298005098004e98004c94005a88004474005a6c00ac6400466000386000326000445c00305c009254006250004650003a50003850002a5000604c00284c003a48003a44003644002e40009a3c00923c00263c003a34001a2c009c24009424009224009c1c009a1c009418009214009c0c009a0c00940c00920c008c0c009404009204008c04008404003e00003200003000002a0000280000a543009f4600973a009736009732008f2a008f26008f2200891a00891600830a005eb7005cb3004896002c66002c62002c5e00225600225200224e00a74800a74400a74000a73400a330009f3000a72400a32000992000971c009308009108008b04008904008704008504008ef40082f40086ec0084ec007edc007adc0060bc0060b80060b40060a8005a88004c8800488800547c00447c004074005a6c004468005460003660004450003e50003a50003050002648006044003244003044002e44002c4400284400244400283c001e34001c34006030005a30005430002230001a3000442c004410006004006aee0066de00448700448300123e000a3200ad5400ab5000ab4c00a94c00a74800a74400a54400ab4000a74000ad3800ab3800a13800ab3400a73400a134009d3400a33000a130009f30009b3000ad2800ab2800a128009d28009b2800ab2400a72400a124009d24009b2400992400952400a320009b2000992000971c009d14009b14009314008d1400ab0c00a10c009d0c009b0c00950c00930c008d0c008b0c009308009108008b08008708009304009104008b0400890400870400850400930000870000a0fc009afc0092fc008afc0086fc0080fc008af80086f80084f8007ef8008ef4008af40086f40084f40082f400a0f0009af00094f00092f0008af00086f00084f00086ec0084ec0086e80082e80076e80092e4007ee40078e4007ce00078e00076e0007edc007adc0078dc0074dc00a0d8009ad80094d80092d8008ad80086d80092d0007ed0006cd00086c80078c8006cc80068c80064c400aac000a2c00098c00092c00062c00060bc0060b80060b40064ac0062ac0060a8005aa80056a80058a40092a0007ea00068a00064a0007e9c007c9c00709c006298005098004e98004c94007e8c007c8c00708c00648c00568c00548c004e8c004c8c005a88005488004c8800488800468800528400547c00467c00447c005278004474004074003e74005a70005470004670004470005a6c00546c00446c00386c005468004668004468004268003e6800386800366800ac64006464005664005460003e60003860003660003260003c5c00345c00305c009254004654003854003454004450003e50003a50003850003450003050002a5000284c003a48002648006044005444003844003644003444003244003044002e44002c44002844002444005440003040002e4000a03c009a3c00923c00303c00283c00263c00203c002438005a34005434002834002234001e34001c34006030005a30005430002230001a30004e2c004c2c00462c00442c003a2c001e2c001a2c00182c00ac2800542800322800302800202800aa2400a024009c24009424009224002a24001e2400142400a82000a62000262000a01c009c1c009a1c008c1c008a1c002a1c001e1c00121c009c18009a18009418008618007818006c18006418002a18002218001e18001a18001218000e18009214006c14006214005614001814001414000e14000c14007e10004e10004610004410003a10001810001610001410000e10000c10000a1000ac0c00aa0c00a80c00a00c009c0c009a0c00940c00920c00600c00280c001e0c00140c00120c00100c000e0c000a0c00a208009808009008008608008408006c08006a08006808006408006208006008005008004e0800ac0400aa0400a004009c04009a04009804009404009204008c04008a04008604008404008004007e04007c04007804006c04006404006004000e04000c04000a04000804000604007a00006e00006600006400006200004e00004c00004600004400003e00003a00003800003200001600000800000400 80 2 33 82 2 33 (.R 256 0x9cfc0086fc0080fc007ef8008ae000a6c0005434005430008a1c00681c008618006c18003214002014001414002010007e04005004001404001600000a0030a34d326d0d28690d5092fd4e92fd4d92fd4e02fd3f92f9457ce1436cd1076cd10c1aa9457c8d3c008d40866505146505144104144145123d3f123d2a3e354392290402293f9225450e2509a01d45861d3c861d36861d32861d19861d3f021d34021d23001d15001d3c8619368619328619198619158619430e19000e193f02193902193402190a02153f92053992053492052892050a92050592010786013c6e010b1a014914010086d80078c8006cc8006c080078db0092fc008af80084f00092e40078dc0092d000a2c00092a0008664008064003e3400922800a024009224008a24007e2400861c001a0030a5453f93413f93353f9d25399d25349d25289d253c8b094592f93c8add43026540026504025550123d4d123d04023d1f2835490629430629050629010629459c253f9c255086254d86254986254e14254e0225438c1d15021d43a00d3ca00d36a00d3c9c0d369c0d3c9a0d369a0d3c8a0d368a0d05020d03a0051546051512050f12050d2801008af0008ad8009314009cfc0092f8009cf0009ce4008adc009cd8009cd000a4c0009ca0002834009c28008624008c1c00461c00321c00a00c009a0c00920c0046040032040012040a93393c8b39368b39397f39347f39287f390aad25499d154e8afd459cf94e92f94986f94e02f94576e1457add5204c15002c145008d43005550063d4d063d45063d3f063d01063d1f34351434352a30351f30351430352a2e352322352222351c22351a22351722354394294394254a14255006254d06254906254506254306253f062501062550021d46021d45021d43021d3c021d36021d23021d19021d00021d1534192322191a22194d02194302193c02193602192302190002190a02153f8a0d3c8a0d368a0d50860d4d860d49860d05020d19ac0509aa050a9405569205558a05038a05508605038605237c05090e05230005438a01018a01457a010d300100a408 0 11 15 0 4 15 (.R 198 0x783c006c0c0f30f13c64613232613c8a3d450e3d3c0e3d3c0c3d0fa01d0f9a1936040d00646400a03c009a3c008a3c00783c001e1c001e18000608328665320065507e3d4d7e3d45463d3f463d3c463d450e3d3f0c3d3c0c3d0f461d0f081d0f021d0f4619230e190f08192302190f02190f38110f20111c1811100a110360090f4605327801320c01008a8c007e8c00788c00866400383000461c00201400381000600c004604007800000c00000ef1000cf1450e8d3f0e8d3c0e8d430e65320e65430c65320c651c5a311c4431232a1d23081d230819105615232a111c2a11231811150e11150c1130a80d232a05150e05150c05072a01062a0100a8c0005a3000463000443000321c002a1c007818003218002a18005614000e10000c1030ab5130a75130ab4d30934d4350c90c1ab53c708d4314652d44352d3435231a31221a311c1a3123163123442d197e1d047e1d040c1d190a1d15001d197e19047e193c72193c0e19190a191500192b321530a00d309a0d30920d070a01060a01008b0c00a0fc009afc0086fc0078e000aac000a0c0009ac00092c00086a0007e6400463400443400383400343400443000462c00442c008628007e1c00781c007e18007218003214000a0030a75530a74130a73530a725509cfd4d9cfd067ee53c8ae14302a10b1a8d0b1a893f86653f80653f02652354352254351c54351a54352354312254311c54314302293c8a1d32681d3f0c1d320c1d190a1d3f021d3f8619326c19326819340e19190a193f02192b1415190015100a111500113f8605070a01060a01050801007e10007e04000800 54 3 0 60 3 0 (.L 2 0x3c1e0d00780c 3 60)))) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R0_pos3 : ckA 11 64 2 9 4 25 0xa84098407940694095409430a520952065209420542093205320432019301530142013200930042003200832083304220423 [] [(4, 0, 15), (0, 7, 15)] [] (.L 40 0xf1615001e1400161405123d0f1c2d0f14250b08150f00150b1c110e00110e1e01050801001e2800263c00121400284c001824002a50001c30001c2c002c57002e58002038001e0000224300305c002444001e38001e34001a28001424001620001418001014000a10000c0c003008000a04002400000800 5 15) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R0_pos1 : ckA 12 130 3 10 4 19 0xb630a6307630a5306530a430643054302a4026302530163014300a4005300430094205320533 [] [(3, 0, 18), (0, 6, 18)] [] (.L 39 0xe0e01070801001c1c0008000e001d041601001610000e00001c2d00061d0b06110b1c0d07080d0e000d0e1e01070c01040601000e1000121f001824001c30001c2c001e00002038001e34001a28001620002243000a2a000822002444001e38000e1800080c000a08000804002400000c00000600 0 14) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R0_pos2 : ckA 12 129 3 10 4 26 0xb950a9508a507a50a650a540b630a6307630a5306530a430643054302a40264025302430153014300a4005300942094305320533 [] [(6, 0, 18), (0, 8, 18)] [] (.L 41 0x10181d00201c00181c071441101e311016290c0c1d10001d0c1e190f00190f2001070c0100202c00284000141c002a50001a28002c54001e34001e30002000002e5b00305c00223c002038001c2c001824002447000a2e00082600081e00326000264800203c001628000e18000a0c003208000804002600000c00 7 16) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R0_pos0 : ckA 13 261 4 11 4 20 0xc740b7408740b6407640b540754065403b503740364027402540164015400b5006400a5206420643 [] [(5, 0, 21), (0, 7, 21)] [] (.L 40 0xf1001080c01001e20000c000f0021061801001818001000001e31000a210c0a190c1e15080c150f00150f2001080e01060a01001018001423001a28001e34001e3000200000223c002038001c2c00182400244700082e00062600061a00264800203c00101c000c14000808000604002600000e00000a00 0 15) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R1_pos3 : ckA 11 1 2 9 4 37 0xa931983179316931a5319531a43194318431a421842174216421542153211841152108410521a52095207520652064205420732063205320432015301420053004200832083304220423 [] [(1, 10, 15), (11, 1, 15)] [] (.L 72 0xf16050b0a05001614001e04000a040b02150540050f1a05004004001a04203e051f36050d100500407c003e6c003e680016040010041f3c6d1f3a691f38690d14050814050b1205003e78003a68003a7a000e17003e74003e7000121c00120400427c001824001a20004487004688003a6800386800346400326000305c002e58003454002c50001e34001c34001c30001a3000182000101800265600245200203f00203b00081a00488c003c6c002240001e2c001a2800162400142000401400480c002608003c04003604001404000804002400002200 1 15) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R1_pos1 : ckA 12 129 2 10 4 35 0xba31a9318a316a31b531a531b431a4319431b4219421542153211941152109410521b520a5207520652064205420732063205320432015301420053004200932093304220423 [] [(1, 10, 15), (11, 1, 15)] [] (.L 70 0xf16050b0a05001614001e04000a040b0215053c050f1a05003c04001a041e3a051d32050d1005003c74003a64003a600016040010041d38651d36611d34610d14050814050b1205003a70003660003672000e17003a6c003a6800121c001204003e74003660001824001a2000407f002e62004280003460002e58003054002c50001e34001c34001c30001a3000182000101800265600245200203f00203b00081a004484003864002240001e2c001a28001624001420003c1400440c002608003804003204001404000804002400002200 1 15) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R1_pos2 : ckA 12 65 2 10 4 35 0xba31a9318a316a31b531a531b431a4319431b4219421542153211941152109410521b520a5208520652074205420832073205320432015301420053004200932093304220423 [] [(1, 10, 15), (11, 1, 15)] [] (.L 71 0xf16050b0a05001614001e04000a040b0215053c050f1a05003c04001a041e3a051d32050d1005003c74003a64003a600016040010041d38651d36611d34610d18210d14050814050b1205003a70003660003672000e17003a6c003a6800121c001204003e74003660001e3400182400182000407f002e62001836004280003460002e58003054002c50001c3000182000101800265600245200203f00203b00081a004484003864002240001a30001e2c001a28001624001420003c1400440c002608003804003204001404000804002400002200 1 15) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_R1_pos0 : ckA 13 321 2 11 4 35 0xcb31ba319b316b31c531b531c431b431a431c421a421542153211a4115210a410521c520b5208520652074205420832073205320432015301420053004200a320a3304220423 [] [(1, 10, 15), (11, 1, 15)] [] (.L 71 0xf16050b0a05001614001e04000a040b0215053c050f1a05003c04001a041e3a051d32050d1005003c74003a64003a600016040010041d38651d36611d34610d18210d14050814050b1205003a70003660003672000e17003a6c003a6800121c001204003e74003660001e3400182400182000407f002e62001836004280003460002e58003054002c50001c3000182000101800265600245200203f00203b00081a004484003864002240001a30001e2c001a28001624001420003c1400440c002608003804003204001404000804002400002200 1 15) = true := by decide +kernel
private theorem cert_L2_R1_pm2012_BASE : ckA 11 65 2 9 4 76 0xa541a931983179316931a5319531a43194318431a52195216521a4218421542153211841152108410521a84098407940784069406840a54095408540a83098307930693095308530a43094308430a5209520852075206520a42094208420742064205420a3209320832073206320532043201940184015401930183015301430152014201320093005300520042003200832083304220423 [] [] [(0, 9, 15, 0, 4, 15), (1, 21, 15, 1, 22, 15)] (.R 669 0x9718008cf80080f4006c9c00608c006a88005e8800607c004e78004e74008c68005e4c004230004030003830003430002230002030007a18004e08008c04001200468af9408af5024c9d36309d02309d303c8d303a8d303c89353a892f3a893038892f38892f3a852f3885303c7d273079270079355e75303c75273075272e75270075303c712f3a712f4c692640694b0e552f4c4d2f3a4d302445273e3d224639273e39303c312f3c312f3a312128312028311c28311a28311128311028314b8c1d3d0e19265a09468a05457c050d1405091801008c54008c34008c1c008a04008d14008af8008af4005a98004c80006078005e74004c68004e60004e5c004c4c006048003e3c004638003e38003e34003c30002830001a28007a1c003008004e000018003e891d478b114788f94688f94588f94786f94586f9408af5078af5068af54786f54586f50786f54584f5366abd364c9d17309d36049d3658992d3c993630992d009930488d3048892f3c892f3c85263c81263081303c7d355e79305e79304879024879224679214679204679353a792d0079355e75305e753658752c52752f46752c46752946752144752f3c75305e712f3c712f3c69263069462869274c61024861273e61203461273e5d1f305d3e02552140511c34512f6a4d26344d1d344d26304d305e493048492f3c49243c49305e452f46452f3c45233a4514204514344122463d273e3d1f3c3d1c3a3d1f323d1f303d1d303d1c303d1c1c3d273e39233a391c3a391f32391f3039232e39231e39191e39181e391f32351f3035191e35181e351e34311d34311c34310034311e1e31001e31461a313014312f1431141431306c292f6a290d28290d18293e82192f6a09275a09245a09478a05478605458605437c05306c05273e051f3005182805162805095a01045a01094c01044c011e48011d46011c44011a4001273e01263c011d3c011c3c011a3c010f3c010f3201009680003c48003a48003a4400463c00443c003c3c003a3c004438003a38008f18009710008f10008d10008b100086f80086f400528c005088004c78004a74004c60008c1c008a1c00861c008e18008218001a18008604000c04004c00008712001a1f00161b008b0c008b08005ea4005ca0005e98005c94005a90005e8c005e78005e4800323c008c3400283400282c002828005a08008a04002a04002804005a00008f14008f0c0080f80086f40080f40064bc0062b8006cb0005ab00058ac005a9000607c004878003e78006a74004674003c74004470003c70003a70003e64006c60004e60004860003e6000346000465c003e5c00305c008e54003654008c5000345000344c003a48002844003430001824008218007a18008204004c00003e00003c00003a0000380000340000320000911f007f06007f020078f60068cb0066c70054ae00347e00347a00347600347200266600266200265e00265a0093200086f40084f4007ef00078ec007ae80076e4006ad0006acc006abc0058a40054a4005e9800589800529800588c004688004684004484004680006a78005e7800467800406c004068003c68003a68003868003668004c60004060003c60003a60003860003460004054004250004050003850003050002c50002a50006a4c00344c00304c00284c00404000224000323c00303c001e34008c30002230002030001e30001a30006a28006028005e28002628001828006c04006a040070ea006ee600468b00468700468300103e000a2a009524009320009718008f18008f14008d14009710008f10008d10008b10008f0c008b0c008b08008b00008ef8008cf8008af80088f80086f80082f80080f80086f40084f40080f4007cf4007ef00078ec007ae80076e4006cd4006ad0006acc006cc0006cbc006abc0064bc0060bc0062b8006cb0005ab00058ac005ea40058a40054a4005ca0006c9c00609c005a9c005e98005a98005898005298004e98005c94006090005a9000608c005e8c00588c00528c00488c006088005e88005088004888004688005e84004684004484004c8000468000428000607c004e7c006a78005e78004e78004c78004878004678004478004278004078003e78004e74004a74004674004474004274003c74004470004270003c70003a7000966c00406c009668008c68004c68004068003c68003a68003868003668003e64004c60004860004060003e60003c60003a6000386000346000465c003e5c003a5c00305c004258003858009654008e54008c54004054003654008c50004250004050003850003450003050002c50002a50006a4c005e4c00444c00344c00304c00284c005e48003c48003a48003c44003a4400284400244400344000284000224000463c00443c003c3c003a3c00383c00323c00303c004438003a38003838003238003038002e38002238001e38008c34003234003034002c34002a34002834002034001e34008c30006030005e30002830002630002230002030001e30001a3000282c006c28006a28006028005e28002628001a28001828005a24004c2400182400961c008c1c008a1c00861c002a1c008e18008a18008218007c18007a18001a18000e18005a10004c10000c1000940c00100c007a08007008006c08006a08005e08005a08008e04008c04008a04008804008604008204007c04006c04006a04006004001804001404000e04000c04000a04000404006e00006000005a00004e00004c00004800004600004400004000003e00003c00003a00003800003400003200 0 9 15 0 4 15 (.R 158 0x607000427000383c004230003808006004002a043044710f4471301e7122603d1c603d215e311c6c091c6a091c5e09158c051582053018051c1805300005006088005e84006c70006a70006060008c5400825400603c005e08003808001804000200157d050c3ac1013ac1303a89303889301c893000892f3885013c75366a71365e71355e71353c71023c71303a71301e71300071301e614696553e8e554b3655470c55410c553e0c55470255460255304e3d304e391c5e311d4431222631302231477c19151a194702191e6a092f4c092f3c09477c051d6c051e6a05303c05301a05161a05151a050c1a050d0c05020c05013c01010c01001a18008e54002034008e18008e04008ef8008ef4006cbc00609c006a78006c74006074005e7000966c00606000965400444c006044004040004e3c004e38005e30004c08003c08000c08003c04001a04006000000c003d7d1d478cf93e80f5363cbd023cbd303c9d0e1e9d023c99356c79364e79014e79364e75304675355e713544712f44714b406d4b346d4b8c69303e61301e614b40554b0255460255225e4d304645301c45201841303e3d273c3d303e39303e352f34310d0219067a09264e091e4e094b8c05478c050d8c050c8c05276c05303e01060801009680000800 1 21 15 1 22 15 (.LM 10 0x38041c60051c4205212c051c2c052118051c0405004230006004002c04 1))) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L2_R1_pm1012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (he : e = n - 3)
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
    (hpm : PmAt 1 0 1 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 10 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k → Wc n (b p₂) false (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 64) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 130) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 261) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 5) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 5) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k → Wc n (b p₂) true (a + 2) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 64) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 130) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 5) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 5) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm1012_R1_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 261) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm1012_R1_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 6) (v := 11) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 6) (v := 11) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 5) (k := 3) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 4) (v := 5) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR1 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k₁ → Wc n (b p₂) true (a + 2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k → Wc n (b p₂) true (a + 1) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm1012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 11) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 11) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k₁ → Wc n (b p₂) true (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R1_pm1012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 4) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_R1_pm3012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (he : e = n - 3)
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
    (hpm : PmAt 3 0 1 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 11 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k → Wc n (b p₂) false (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 64) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 130) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 261) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 5) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 5) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k → Wc n (b p₂) true (a + 2) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 64) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 130) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 5) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 5) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm3012_R1_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 5) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 261) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm3012_R1_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 6) (v := 11) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 6) (v := 11) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 5) (k := 3) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 4) (v := 5) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR1 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k₁ → Wc n (b p₂) true (a + 2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k → Wc n (b p₂) true (a + 1) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm3012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 11) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 11) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k₁ → Wc n (b p₂) true (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R1_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 4) (v := 9) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_R1_pm2012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (he : e = n - 3)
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
    (hpm : PmAt 2 0 1 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 4 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k → Wc n (b p₂) false (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 64) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 130) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 261) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 5) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 5) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k → Wc n (b p₂) false (a) (a + 1) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R1_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
set_option maxHeartbeats 2400000 in
private lemma solve_L2_R1_early {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (ha2 : 2 ≤ a) (hce : a + 2 + 4 < e) (he : e = n - 3)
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
    (hbit : b x' (2 * e + 1) ≠ b x' (2 * e)) : False := by
  have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b x) (2 * a + 2); have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have my_lt : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b y) (2 * a + 2); have := lt_lt (b y) (2 * (a + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b x') (2 * (a + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b y') (2 * (a + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hlt_e : lt (b x') (2 * (e - 1) + 2) = 0 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega]
    cases h1 : b x' (2 * e + 1) <;> cases h2 : b x' (2 * e) <;> simp only [h1, h2] at hbit ⊢ <;> first | exact absurd rfl hbit | rfl
  have hm2 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨ lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_c2_13
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0xa931a83198317931783169316831a531953185316531a431943184315431a5216521542193218321532143211931183115311431152109310831053104310521a930a83098307930783069306830a53095308530a430943084305430a52095206520a420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xa931a83198317931783169316831a531953185316531a431943184315431a5216521542193218321532143211931183115311431152109310831053104310521a930a83098307930783069306830a53095308530a430943084305430a52095206520a420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa931a83198317931783169316831a531953185316531a431943184315431a5216521542193218321532143211931183115311431152109310831053104310521a930a83098307930783069306830a53095308530a430943084305430a52095206520a420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 0 = true := by decide
    have heq8 : ei (cd 0xa931a83198317931783169316831a531953185316531a431943184315431a5216521542193218321532143211931183115311431152109310831053104310521a930a83098307930783069306830a53095308530a430943084305430a52095206520a420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm2_1 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by have := lt_lt (b x') (2 * (a + 1) + 2); omega
  have hm1 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_1_c1_0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 2) 1 = true ∧ ei (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 1) 1 = true ∧ ei (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 1) 4 = 2 ∧ b1 (cd 0xa8419841784168418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521842154215321432118411531143115210841053104310521a8409840794069409540a43094305430a52095206520a4209420542053204320194015301430152009400530043005200832083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) ≠ 0 := by
    intro h0
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_1_c0_nz
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa42094205420432014200420083304220423 2) 1 = true ∧ ei (cd 0xa42094205420432014200420083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa42094205420432014200420083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xa42094205420432014200420083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa42094205420432014200420083304220423 1) 1 = true ∧ ei (cd 0xa42094205420432014200420083304220423 1) 4 = 2 ∧ b1 (cd 0xa42094205420432014200420083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa42094205420432014200420083304220423 0) 1 = true ∧ ei (cd 0xa42094205420432014200420083304220423 0) 4 = 2 ∧ b1 (cd 0xa42094205420432014200420083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [h0]; decide
  have hm3 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_1_c3_2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 1) 1 = true ∧ ei (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 1) 4 ≠ 2 ∧ b1 (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 1) 0 = true := by decide
      have heq8 : ei (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 1) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 0) 1 = true ∧ ei (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 0) 4 = 2 ∧ b1 (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 0) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 2) 1 = true ∧ ei (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 2) 4 ≠ 2 ∧ b1 (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 2) 0 = false := by decide
      have heq8 : ei (cd 0xa8419841784168418541a83198317831683185318431842118410841a84098407940694095409430942019400940083208330422 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
  rcases (show lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 1 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 2 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 3 by omega) with hm0_1 | hm0_2 | hm0_3
  · exact branch_L2_R1_pm1012 hn d b bd rev tri anti isl fit ha2 hce he full hxy hxy' ⟨hm0_1, hm1, hm2_1, hm3⟩
  · exact branch_L2_R1_pm2012 hn d b bd rev tri anti isl fit ha2 hce he full hxy hxy' ⟨hm0_2, hm1, hm2_1, hm3⟩
  · exact branch_L2_R1_pm3012 hn d b bd rev tri anti isl fit ha2 hce he full hxy hxy' ⟨hm0_3, hm1, hm2_1, hm3⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a e ha2 hce he hem full x y x' y' hxy hbit hxy'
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
  exact solve_L2_R1_early hn d b bd rev tri anti isl fit ha2 hce he hfull hxy hxy'' hbit
