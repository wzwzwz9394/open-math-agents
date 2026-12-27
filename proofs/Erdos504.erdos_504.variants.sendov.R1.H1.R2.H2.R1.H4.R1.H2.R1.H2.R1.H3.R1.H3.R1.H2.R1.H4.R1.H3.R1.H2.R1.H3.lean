import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
Layout L1_R2 late branch (a = 1, c = 3, 7 < e, e + 1 < n - 2, b x' (2 * e + 1) = b x' (2 * e)).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3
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
private theorem cert_pm_L1_R2_3_c3_02 : ckA 11 544 1 8 0 57 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 [(2, 247), (3, 5)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 41 0x4e88004c88005a9c0058980064b40062b00068c80066c4006cd3006acf006ed8006ed40070df00700c00120c001e24002c3c00325800346400509f00366b00386c005004003a70006004005c04005404005ec20056ba0056b60052aa004a9a003c77005eac005294005690004a90004884004408003c08004200 34) (.LM 40 0xc04000804001418001410001828001c33002438123039182a39003054183255003254002a38001c2000100c00120c001e24003048002c3c003260003258000e0400346400161c00366b00386c00182c003a700022300054040052aa003c7700264b002647005294004a9000487c003c08003e00002600 1)) (.LM 32 0xa0400080400161400141000182c001828001a33001c34001c2000100c00120c001e24002c3c002c38003258003464000e0400366b00386c00161c003a7000282c005c040056ba003c77002e5b002e5300568c004680003c08004000002e00 1)) (.LM 12 0xe04000c04000a0400080400161c00141800161400141000182c001828002033002000 1)) = true := by decide +kernel
private theorem cert_pm_L1_R2_3_c0_12 : ckA 11 544 1 8 0 55 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 [(2, 247), (0, 6)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 3 1 (.M 0 0x0 3 2 (.L 50 0x253a65004a64003a642542652540651d2c651d3459004a80004264004064003258003458004268004a840050940054a30056a8005aac005cb7005c0c00100c001820001c30001e38003a6800203c00366b002243002444003604002648004c04004404003c0400469a003e8a003e8600387a00387600306600284f00467c004a74003860003e5c00305c002e54002c08002808002a00 25 37) (.LM 31 0x3458003258004268004064006084005e8000366b0064c00062bc0036040068cb0066c7006ad0006acc004c04004404003c04006cd700469a003e8a003e8600387a00306600467c003860003e5c00305c002e54006c0c002c08002a00 22)) (.LM 31 0x3458003258004268004064004a8400488000366b005094004e900036040054a300529f0056a80056a4004c04004404003c040058af00469a003e8a003e8600387a00306600467c003860003e5c00305c002e5400580c002c08002a00 22)) (.LM 12 0xe04000c04000a0400080400141c001218001414001210001628001624001a2f001a00 1)) = true := by decide +kernel
private theorem cert_pm_L1_R2_31_c1_2 : ckA 11 544 1 8 0 44 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 [(2, 247), (0, 253), (1, 4)] [] [] (.M 0 0x0 3 1 (.L 56 0x1d365d1d345d003a6c003a681d4669004668234069233e6900467c004068003e6800345c00365c00406c004680004a8c004e9700509c0054a00056ab00560c000e0c000c0c00181c001618001c30001c2c00142e00203800142000101000080400386f002240003804000a0400244700264800121400284c001a24004204003c86003c8200326a002a53001e3b001e37004674003c60003260003058002e08002a08002c00001e00 23 29) (.LM 30 0x365c00345c00406c003e6800386f00468000447c003804000a04004a8c004888001214004e97004c9300509c005098001a240042040052a3003c86003c8200326a001e37003c6000326000305800520c002e08002c00001e00 23)) = true := by decide +kernel
private theorem cert_pm_L1_R2_32_c1_01 : ckA 11 544 1 8 0 13 0xa4115411431142110411a4105410431042100420072303120313 [(2, 247), (0, 251), (1, 3)] [] [] (.LM 12 0xa1000080c000604000c14001804001632000e1b001628001424001220001000000e00 4) = true := by decide +kernel
private theorem cert_pm_L1_R2_320_c3_2 : ckA 11 544 1 8 0 41 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 [(2, 247), (0, 251), (1, 254), (3, 4)] [] [] (.M 0 0x0 3 1 (.LM 27 0x1e340f20350f12350f1625002034001a24001214000a0c000c0c001418001e2c001c2800203c00203800224000244700264800284c001624002a5300182f00102600101c000e10002a08000804001800 13) (.L 32 0x203e65004064003e64202e651f2e6520385d1f385d004070003e7000385c00365c00325c003c6c003e6400447c004278004888004684004c93004a8f004e98004e9400509f003a7300346e00407c00346000305800500c002e08003a04002c00 25 32)) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R0_pos3 : ckA 11 512 1 8 4 28 0x63115311a83098308730683058308430a3208320732063205320432073106310531043107210621052104210072004100722072303120313 [] [(26, 3, 0), (3, 27, 0)] [] (.L 53 0x10101d00202000201c102221101e1d002220001e1c1112210f0c1d002224001e18112425121a2511182110161d0f1c190f1419002434002848002a50002c57002e5800305c00223000202c001e28001c1800326300264b00264700264300263f00263b00244400224000203c001e38001a3000182c001628001a2400182000122000161c00101c001418000e18001214000c10000a0c003208000804002600 7 16) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R0_pos1 : ckA 12 1088 1 9 4 42 0xb8219821b411641154116311531143115211421132110431042103210211b930a9309830793069305930943084305920582094208420b32093208320b31083104310821042100830082004100822082303120313 [] [(35, 3, 0), (3, 36, 0)] [] (.LM 354 0x4814241415240c150048280048180a509124262924001900484c005028000c000a36a1134c910a4c91054c910a4a91054a9113249124184d26144d242231000a19261415251415063c01053c01004c4c004848004844002630004c28004a28003628004c14004a14003c14003c00134a990a46990546990a44950544951318950c4a911246911146911338910c38910a38910538790a446d251e4d1c144d25183d1328311c14312314152214151c14151e3801003c7000446c004c4c00384c004648004644004a300028300046280044280038280026281346990a46990f44950c44950a449513108d1e44711344710a447122386d242c4923104923104522183d22103d141a31141031132829261029251029231029221029231a21221a211e0a191c06151c440d005090004470002c48002440002834002034004430002828004c20004a20004620004420002820002420002220001e20001a20001820004818003c14133c950c3c950f3a95254c9113289128069112428d11428d13288d08008d0f3a890800892544792540752240752444711e4471224071223e71053e71033e711e0071130071242c51232a511c284d1c1e4d132a49242c451c003d2300352200352228311e2831240031220031132829141a290c1a291b1029280a29260a29250a29230a29220a29141a21121a21111a210f1a210c1a210d14212606212506212306212206212406191e06190a10152606152506152406152306152206151f06151e061526460d25460d22460d1f460d1e460d244401233e01223e011e3a01132801061601000c0c001418001414005028001a28001a20002840003a3c002834002830002828003a00002800004a74004074004070003850002c50002a50002a4c004248004244002c44002e5b002e5700468400448000467c00447c00305c004c94004c8c004a8c004a88004a8000506c003260004a3c001a30001a280016000010000052a3004e9b004e97003467001c37001c3300122e00122a004c94004c90004a90004c8c004a8c00488c004a88004888004688004684004a8000448000428000467c00447c00407c004678004478004474004074003c74004070003e70003c7000506c00386c00326000305c004858004654004850004650004450003c50003850002c50002a5000484c00464c00444c003c4c00384c002a4c00284c004648004248002c48002a4800264800464400424400284000244000443c003a3c00383c00263c00223c002834002434002234002034001e34003830002630002230001e30001a30005028003828003628002628001a28001828003620002620002220001e2000182000142000121c001618001418005014001414001014000c14000e1000520c00500c00480c00460c00100c000c0c000a0c003408004e04000804003e00003a00003800002800002600001e00001c00001a00001800001600000c00 5) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R0_pos2 : ckA 12 1056 1 9 4 76 0xb8219821792178215921582194218421932183214321b411a411941184117411541183117311631143119211821142113211093108310431092104210321b930a9309830793069305930943084307430b920a92098207920782059205820942084207420b3209320832073204320931083107310631043108210721062104210321008300430082004200320041003100822082303120313 [] [(56, 3, 0), (3, 57, 0)] [] (.LM 856 0x7c483e72493962493948493e04493e0249390249126209124a09394c05394a05252e05252605251405171205120a05007298007294007290006248002e24002414004a08004c04002e040026040014042678e52578e52478e51276e5265ae52d2899390295392091396249311e493978412422413912413c0a413978253c30253c0e25170a253c301d3c1e1d18121d122e151720153c061505140d252e09122e09252609250209027e05263005262e05252e05171e05261405251405181205131205180e05130e050f0e050a0e05180c05170a05130a050a0a05007ce4007898007894007890007860004a5c005a50007648006248004848004844007840004840002e4000623c00302400262400301c00261c001e1c00141c003018002e14002614001414000a0c007e08007c08002e080026080024080004042676f12576f12476f11870f11070f1126eed252eed242eed3e62e50162e5255ae5125ae5125ac53b2e993b36952d26953b34913b2e6d3b2e69254c5d244c5d02265d2d1e51254c49244c49244a49051849244a45252445244a4138304125244125184117184131063d254c31262e31122e31262631252631180a25130a2518261d13181d180a1d130a1d0f0a1d0a0a1d182619131619180a19180819124c151330150f30150a3015182015171815184c1105300d3f7c093e6209016209135a09171e09131e09121e09317c052630050f3005260a05180a05002e48007cc4007898005a98007894005a9400789000706000765c004c5c005a4c004a4c006e48005a48004c48004a48004a44004a4000304000783c005a3c00283c00243c002e3000263000262c004a28004c14003014004c1000301000620c001e082670f12570f12470f11870f11070f10f70f11b6eed1a6eed176eed126eed261ee1251ee1241ce13e64c50364c50164c50f00c5266eb5256eb5136eb5126eb50f6eb5382699051899041899372e6d371e6d372e69372c69371e693c1e61381e61040a6126305d261e5d05185d263051262651254c4d381e4d371e4d05184d254c49262649371e49261e493b1c49371c49254c45262645254c4126264138184126184118184138303d37303d2d303d14303d122e3d31103d31063d2d063d3b1e39263031133031171e31381a3113302d254c290530293164213206213106210f2e1d18181532940d2d6e0d31640d181e0d3f64092d62090f46090f0009327e05026201315a010f300100460800448e00448400428000302c003010003c820094c8007ec8007cc8006eb40062b4003c70004c60003860006e5c006e58004c4c00783c00763c00703c006e3c004c3c00463c00363c00343c00303c002e3c007038006e3800703400303000302c004c2800642000640c0064042660ed2560ed2460ed1760ed1b5ced1a5ced0e06ed3e7ae53b78e5254ce5244ce52404e5254ce1244ce10e06e10d06e10f00e10e00e10d00e11b5cdd1a5cdd0e06dd0f00dd0e00dd3f7cc93e74c90174c93e62c94a06c93e74c53974c53b6ec13b68b93768b93174b53a6eb5396eb5316eb5036eb53768b53766b53100b52600b52500b53952993850992d38992d4c952d36952d00712d006d3b3669051861041861380061370061374c5d304c5d37005d374c59262e59370059254c4d26304d17304d38104d37104d010e4d252e49242e492626493b1049371049242c452626451826411724413810413c0a41235e3d2d303d26303d1b303d1a303d17303d232a3d18263d2f103d14103d3c063d3b063d38063d37063d262e31182a31172a31132031122031181e31381031380e31182a2d181e2d15182d254c292630291826291826251724253c02252f6421142621122621131e21121e21100e213b0621380621370621320621182a1d172a1d0a121d13101d0f101d38061d3c021d182a19150e191320151220151218150f18150a02150c0a1132740d31740d3a720d32720d31720d3c700d3b700d37700d3e74093974093f64093a64093962093a7c05397a050a1205386e01376601254c010e1e010d1e0100140c0014040072c4005e8c004c28004a28002628002820002620002614006208006200007ec80074c80074c4006cbc006abc0074b400305000304c00303c00300c0074080084e80086d80084d4004c70005c6c005c68004c60004c5c004c50004c4c004c40004c00008b0c0089080076b80068b80068b4005a98005298005098004e98000e0c001204000e04000c040052a300529f008f14008d10006ed0006ecc0054a400782400202400202000182000781c00201c00181c00161800201400181400931f00911b0095240095200078ec007ce8007ce4007ae40074e40078e00076dc0076d00074c80072c80072c4006ec4006abc0056a800729000448400427c00407c00766c00345c00305c002e58004654003054002e5400304c00284c002e48002648002c44002644007840003040002e40002a40002a3c002a30002a2c00262c003028003024002e24002a1c00300c007408007208007404007204001e0000972b00830e00830a0080ff0080fb0080f70080f30080ef006eea006ee6006ee20066da0066d60058af003a7e00326300325f00325b00325700205200204e00204a002046009524009520008f14008d10008b0c008908007ef8007cf40078ec0084e8007ce8007ce4007ae40078e40076e40074e40078e00076e00076dc0074dc0072dc0070dc0086d80084d40076d0006ed00082cc006ecc0068cc0094c8007cc80074c80072c80074c40072c4006ec40064c4006ec0006cbc006abc0064bc006eb80068b80068b40066b40062b40056a80072a40054a40070a0007298007098006e98006098005a98005298005098004e98007294007094006e94006094005a94004c94007290007090006090004c90004a90005e8c00448400428000427c00407c005a70004c70003c70006e6c005c6c005a6c004a6c003a6c006e68005c68004868003668005a60004c60003860003660003460004a5c00485c00365c00345c00305c004858003458002e58004654003054002e54005a50004c50003050005a4c004a4c00304c002e4c00284c005a48004848002e48002648002c44002644002444007840003040002e40002a40002640002440002240004a3c00363c00343c002e3c002a3c00283c00263c00243c004838002438001e38001e34002a30002630002430002030001e30001a3000262c001e2c00182c004a28003028002628007824003024002e24002624002424002024001424002620002420002020001e2000182000781c002a1c00201c001e1c00181c00141c00121c00101c001618000e18007814002014001814001414001214000e14000c14004c10000c10000a1000960c00940c00720c00700c001e0c001c0c001a0c00140c00100c000e0c000a0c007c08007408007208006408006208005e08005808004a08004808004608008004007e04007c04007a04007804007404007204001204000e04000c04000a04000804006600005c00005a00004c00004a00003800003600003200003000002e00002c00 18) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R0_pos0 : ckA 13 2208 1 10 4 32 0xc4117411541173116311431142113211043104210321ca30ba30a9308a305a30a4309430c320a320932093104310921042100930092004100922092303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.LM 117 0x38141c14151c0c150038280038181c1c291c0019003838000c000e3c71000a19052e01003c38002e14002e000e3a790e16750a2a71052a5d0e1e2d151415172a01002e54003a2c001e2c002a28001c280e36790b34750e106d1734550a34550f102d0e1e291a102900345400342c001e28003620003420001e2000162008006d0800691c34551a32551a30551a1e2d1a002d0f18290f18210b18210c14211b06211a06211c06191706151a360d17360d1c34011b34011a3001172c01000c0c001418001414001828001e30001e2c002c0000325800325400203c002243003464003460002444003c6c003a68002648001000003e7b003e7700346e00284f001a3300122a003c74003c7000386800366800346000365c00345c002e5800305400343c001e3800182c001c2000162000142000121c001014000c14000e1000380c00360c00100c000a0c002808003e04000804003000002a00001a00001600 5) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R1_pos3 : ckA 11 32 1 8 4 62 0xa72197218721682167215821572184217421832173214321a4119411841174115411a311931173116311431142113211083107310321a83098308730683058308430a72097208720672057207420a3209320832073204320931083107310431092108210721042100830073004300720042004100722072303120313 [] [(43, 3, 0), (3, 44, 0)] [] (.LM 361 0x1208092a09151a09090609090209030209026005031005080a05090805080805002a34002a2c00101400121000101000120c006008001a0800060800040415183515163515163115202d080815092811082811141c1109200d100c0d305e09035e092f48090148090346090d2c090d18090c0009245e052456050254052452050c2a01005e90002838002a3000202c002018002810005e0c00460c00200c002c080018080056040054040052040018000106ad0106a90106a52f4a91014a9114143915163100163115282d10282d0410250428211028191416191414112f540d29540d23540d23500d10280d14160d304a092348090c16091600090b00092560050248012446010b2801006094005e9400548c00508c00488c00282c00282800560c00540c004a04305e952f54950154952f48952f54912954912b4a9124548d2a508d24508d03508d284e8d284c8d24008d023859041451141e3916223515203115282d141e2d100c2d142429141629152025141e21141e19101e190f1619080e150902110802112b580d2a580d2f560d2a560d29560d28560d035609304a092a4a092b62052a5e05295c05090e05080e0500120c00100c001204001004005290002024001e24001e20002018001e180048080056040048000062ac0058ac00609400569400549400549000548c00284000283c00282c00282400280c0054080068ac0066a8003a50006cd0006acc004e8c003c74000e04000a04003e7b0070d8006ed400509c00509800407c001c1c001414001c100014100038080074e30072df0076e80076e40068ac005ea80058a80056a8005ca40056a40054a4005aa000549400529000509000428000386c003668003464002848002c44002a4000283c00203c002838002438002428002a24001e2400282000280c0054080054040052040016000078ef0064d20064ce0060bf0060bb0060b70050aa0050a6003066002a53002a4b001c46001c42001c3e007af00076e80076e40070d8006ed4006cd0006acc0062c00060bc0068ac0062ac005eac0058ac0066a8005ea80058a80056a8005ca40056a40054a4005aa00056a00054a000509c006498005098004e98005e94005694005494005690005490005290005090004a90004e8c004c8c00488c00448400428000407c003c7400386c00366800346400305c003858002c54003a50002a50002e4c002848002c44002a4000284000283c00203c002838002438001e38002a34002234002030001a3000262c00202c001e2c001a2c00182c002428001c28001628002a24002824002024001e24002820001e20001220001c1c00121c00101c001e18001618001414001014000e14001c10001410001210001010000a10007a0c00580c00560c00160c00120c00100c000c0c005608005408004a08004808004408003808006204006004005e04005c04005804005604005404005204000e04000a04000804000604004600002c00002a00002800 2) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R1_pos1 : ckA 12 1056 1 8 4 42 0xb7218721682167215821572184217421832173214321b411a411a311931173114311321108310321b830983087306830583084307430b32083204320731043107210421007300720042004100722072303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.L 96 0x1c161900382c0038181c1e2d1c0e1900383c00381c0f3a711c021d070805003a3c000e101d0a3d1c0a2d1c3a150f16150b1015071a11001e2c001620003a14001a100f06750f202d0b1a211d06150d10111d360d00202c001a2000360c101a2d0d18210d12210d161d1c061d1b380d000e0c00161c001618003a6c00365c00345c001a2c001a2400426c004068002034004684004480002240002447004a8c004888002648001010004e97004c9300509c00509800284c0018200052a3003e86003c7700326a002a53001c37001c3300142e003a7000386c003e6000326000305800203c001a30001624001420001220001218000e1800101400101000520c00380c001e0c000c0c000a0c002e08002a08003c04003804000804002c00001c00 6 28) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R1_pos2 : ckA 12 544 1 8 4 47 0xb721a72187216821672158215721b42184217421b321832173214321b411b311a311931173114311321108310321b830a83098308730683058308430b320a320832073204320731043107210421007300720042004100722072303120313 [] [(30, 3, 0), (3, 31, 0)] [] (.LM 103 0x4814243e15242215111c15004844003e14001c14114e910e08151f06151f400d004e44001c1000400c270e4527061d0e1011273c0d203c0d002238001c24001c20003c0c274079270a450e16250e18210e1221111c1d0e161d111a150d18151f02151e3e0d004078003e04003a7e003a7a003a64003864001c24004674004470002238002234004c8c004a88002444000a0400264b00529800509400284c0010140010100056a70054a30058ac0058a8002a50001c2c001820001814005ab300428e003672002c57001e3b001e3300142e005cb4004e90004e8000487c00407c003e78004268003668003460002e5800203c001c30001a30001a2400162400142000122000161c001218004e14001010000a10005c0c003e0c000e0c000c0c000a0c003208002e08004004000804003000002000 5) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_R1_pos0 : ckA 13 2592 1 8 4 43 0xc7218721682167215821572184217421832173214321c411b411b311a311931173114311321108310321c830983087306830583084307430c32083204320731043107210421007300720042004100722072303120313 [] [(28, 3, 0), (3, 29, 0)] [] (.L 97 0x1d1619003a2c003a181d1e2d1d0e19003a3c003a1c0f3c751d021d070805003c3c000e101e0a3d1d0a2d1d3c150f16150b1015071a11001e2c001620003c14001a100f06790f202d0b1a211e06150d10111e380d00202c001a2000380c101a2d0d18210d12210d161d1d061d1c3a0d000e0c003c7000161c00161800367200365c00345c001a2c001a2400446c004268002034004888004684002240002447004c90004a8c00264800101000509b004e970052a000529c00284c0018200054a700408a003e7b00326a002a53001c37001c3300142e003c74003a7000406000326000305800203c001a30001624001420001220001218000e1800101400101000540c003a0c001e0c000c0c000a0c002e08002a08003e04003a04000804002c00001c00 6 29) = true := by decide +kernel
private theorem cert_L1_R2_pm1230_BASE : ckA 11 544 1 8 4 60 0xa7218721682167215821572184217421832173214321a4119411841174115411a3119311731163115311431152114211321108310731043104210321a830983087306830583084307430a3209320832073204320931083107310631043108210721042100830073004300720042004100722072303120313 [] [] [(3, 43, 0, 3, 42, 0), (39, 3, 0, 40, 3, 0)] (.R 534 0x2f04a50f4a9d0f3c9d063c9d0f3c950f3c81063c81063c7d114c792a025d26184526164527263d25263d2a023d262a2d202a2d112a2d20262d260c2d2f02212a0221112a192620192420191e2019261e19241e191e1e192416191e16191516192a02190e2611131a112b160d2f020d2b020d2a020d28020d21020d172605171005031005080a051308050f0805080805060805004c54004e4c004a4c00404c002e4c004c40004840003c40004c3c00483c003c3c002634004c3000223000562c00482c003c2c002a2c001218001014002610001e10001010000c1000120c005e082f42a10142a113589d135895104c910f4c910b4c912f5c850b0081104c790f4c790b4c7926165520005517304d20004d26164124263d26163d173039041439131435262a31112a3126283115163115202d2b022d0e26291520191120190920191016190808150e30110f2811082811062811141a1113141109200d100c0d2f5c092e4209215c050b2805140805203c01002638005c84004078004c5000584c00484c00304c004c40002e3c003038002e38002834004c30002a3000283000562c004c2c00202c001c2c002628002e2000201800301000281000200c134cb1134c910b4c912f44852e4485014485204c7904146126305118284d18164d04144d26304118284117303d04143d173039181e3918163914143526163115163114163126282d24282d1e282d15282d11282d10282d26262d0e262d2b1e2d1828290f282913162917302104282110281914161914141110280d14160d2f4409225e050b2801005e88005c88004c78003050004c4c00563c004c3c00303c00302c00282c00262c0028280030200044041340b12f5ca52f5aa10b00992f5c892e52890152892e42892e52852852852c4c81204c792648792746792646792000791f007926005504145126005126304d20304d27004d26004d14204526303d20303d17303d18283d2b0a3d172639181e39141e35131c351520311120311416311e282d18282d15282d13282d141e2d110c2d100c2d1826291424291324290f1a290e1a29141629173021182821141e21141e19111e19101e190f1619090619080e150f0c152b02150f1a110e1a110e14110802112f4409294409295c05285a05080e05274601264601203e0100120c00100c00100400508400545c003c24002024001e24003c20003020002e20001e20002018001e18001e1000560c0042080056040054040054ae005e8800548800528800528400284400284000283c00283000282c00280c0052080066a80064a400305000304c00303c003e00006acc0068c800487c00487800326000482c000e04000a04003467006ed4006cd0004e94004c90004e8c004c8c003668001a1c001414001a100014100072df0070db0074e40074e00066a8005ea4005ca4005ea0005aa00052a000589c00589800589400528800508400386c00284c002848002648002a4000224000283c00223c00203c002638001e38002834002634002434002428001e2400282000280c0052080052040050040016000076eb0062ce0062ca0060bf0060bb0060b70060b3004ca6004ca2003a73002c57002c53002c4f002c4b001a46001a42001a3e001a3a0074e40074e0006ed4006cd0006acc0068c8005eb8005eb40066a8005ea80064a4005ea4005ca4005ea0005aa00052a000589c005898004e98005894004e94004c90004a9000628c004e8c004c8c00488c005c88005488005288005284005084004484004c8000487c00407c004a78004878004678004078003e7800386c003668004c6000406000326000545c00305c004850003c50003050002a50004a4c00484c002e4c00284c002848002648003c44002a44002844003c40002a40002840002240003c3c002e3c00283c00263c00223c00203c002638001e38002834002634002434001e34001c3400283000223000203000262c00222c00202c001e2c001c2c00182c002428001e28001c28001a28001628003c24002024001e24003c20002e20002820001e20001a1c00101c001e18001618001218001018001414001014000e14000c14001a10001410001010000c10000a1000760c00160c00120c00100c000c0c005208004408004208003a08006004005e04005c04005a04005604005404005204005004000e04000a04000804000604004600003e00003c00002c00002a00002800002600 3 43 0 3 42 0 (.R 56 0x543c004e0c2a0c3d27100d005ea0004e200054182f42a10342a1083c9d033c9d033e792a105d2a103d270c212a10191e120d1e100d1f0c0d21020d215e05005e84003c24005420003c20004e18003e18063c9d2f528506487d06407d063c7d2a025d1e0c251e0c212a06211e2219271e19201e192016192a0619171c050e0805005ea4003c44004e3c00403c00402c00222c004818003c18002218001c1000540c00500c00420c 39 3 0 40 3 0 (.L 8 0x2f54212a2e2100545c005e202a1e5d2f06212f500d00500c 8 47))) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R0_pos3 : ckA 11 512 1 8 5 29 0x63115311a83098308730683058308430a32083207320632053204320731063105310431082107210621052104210082004100722072303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.LM 57 0x2220112421110e2100242000221c12122111201d00242400201c122625100c1d002624002018131c25131425121a2111181d101e19101619002628002a4c002c54002e5b00305c00326000263800243400223000202c001e1800346700284f00284b00284700284300283f00264800244400224000203c001c34001a3000182c001c24001424001a2000122000181c00101c001618000e18001414000c10000a0c003408000804002800 8) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R0_pos1 : ckA 12 1088 1 9 5 37 0xb4116411541163115311431142113211043104210321b930a93098307930693059309430b320a3209320b310a31093108310431092108210421009300920082004100822082303120313 [] [(32, 3, 0), (3, 33, 0)] [] (.L 367 0x210e1521061505180d00421c00421400180c21001d2118152100150c420d051c01051a01050e01004230001c14001c00001a00000e00000a000c46850546850c4485054485000c39212631000a1d0e2215231a15221a152318152218151112150d380107380106380105380100424c004634004434003834004630004430002224003818004614004414003814001814000e140038000d408d0c408d05408d0d3e890c3e89053e891346851334850c34850534850d347106347105347123204d1a1a4d111a251a1a190e14191a0a19201a151f1a151a1a15111a150e1a150c1a15071a151c340100386800464c00344c004640004034003e34003434004030003e30003430001c28001a24001c18001a1413408d10408d0d408d0c408d0d3e890c3e891314811c3e69133e690d3e690c3e6905066920204d20184d2314352214352014351f14352014311f14312312312212312012311f12312022291f22290e22292020251f20251120250d20252314252214251c0c1d0e22191114191a06190d20151012151c0c151a0c151a3e0d003e68004640004040003e40004628004428004028003e28002228001828004024003e2400202400421c00381809068d05068d0906890506892246850506850906810506810a008109008109067d05067d0a007d09007d050671213e691c3e691f3c691f3a69063a69033a691c0069212a4d20284d1a204d2000451f00451f26412314412014411f14412000411f0041050c391c2635230c35220c35200c351f0c351c0c35132031131a31131431230c31220c31200c311f0c311120290c2029111a290e0c292306292206292006291f06291120251018250d182510142521061d1c061d111a190e1a190d14190c14192306192206192006191f06191d06191c06191018150d0c1523400d22400d1f400d1d400d1c400d0c0c0d213e01203a011f3a011c36010e1e010d1e01071e01091401000e0c001a1c00181c001a1800181800181400180c002034002030002028002640002634003600003c6c003c6800344c002a4c00284c002c57002c53003e78004074003e74002e5800468800468000448000447c00305c002234001c34002030001a3000181c001e0000140000488f00488b00326300244700244300163e00163a00163600163200468800468400448400468000448000428000447c00427c00407c003e78004074003e74003c74004070003e70003c6c00386c003c68003a6800386800305c002e5800425400405000424c00404c003e4c00384c00344c002a4c00284c003440002640002240002238001e38003434002634002234002034001e34001c34003430002030001a30002628002028001c28001a28001828001a24001824001424001620001e1c001a1c00181c001a18001818001418000e18001814001214000e14000c1400101000420c00400c00180c00140c00120c000e0c000c0c000a0c003208004804000804003a00003600003400002400002200002000001e00001c00001a00000e00 5 33) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R0_pos2 : ckA 12 1056 1 9 5 33 0xb4117411541173116311431142113211043104210321b930a9309830793059309430b320932093108310431092108210421009300920082004100822082303120313 [] [(28, 3, 0), (3, 29, 0)] [] (.L 121 0x1d0e15003a1c003a141d001d1d1815003a30000e001d2031000a1d053001003a40003014001814000e14003000103e750c2c75052c611f1c41161a150c1a15071a15182c01003058003e38002c34002c30001a140e387d1836590d36590c36591b14351b12310d1c150e1215003658003838003628003624001c2409066d0a006d09006d0506611d36591b34591b32591c14391c0039101a311c06291b06290e18250e14251d061d0d0c151b380d18380d1d36011c36011b3201182e01091401000e0c001a1c001a18001c34001c28002038002034002e0000345c003458002240002447003668003664002648003e70003c6c00284c001c3000140000407f00407b003672002a53001e3b001632003e74003a6c00386c00366400386000366000305c003258001a30001c28001a28001824001424001620001418001214000c14001010003a0c00380c00140c00120c000c0c000a0c002a08004004000804003200002c00001e00001c00 5 29) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R0_pos0 : ckA 13 2208 1 10 5 33 0xc4117411541173116311431142113211043104210321ca30ba30a9308a305a30a430c320a320a31093104310a210921042100a300a20092004100922092303120313 [] [(28, 3, 0), (3, 29, 0)] [] (.L 121 0x1d0e15003a1c003a141d001d1d1815003a30000e001d2031000a1d053001003a40003014001814000e14003000103e750c2c75052c611f1c41161a150c1a15071a15182c01003058003e38002c34002c30001a140e387d1836590d36590c36591b14351b12310d1c150e1215003658003838003628003624001c2409066d0a006d09006d0506611d36591b34591b32591c14391c0039101a311c06291b06290e18250e14251d061d0d0c151b380d18380d1d36011c36011b3201182e01091401000e0c001a1c001a18001c34001c28002038002034002e0000345c003458002240002447003668003664002648003e70003c6c00284c001c3000140000407f00407b003672002a53001e3b001632003e74003a6c00386c00366400386000366000305c003258001a30001c28001a28001824001424001620001418001214000c14001010003a0c00380c00140c00120c000c0c000a0c002a08004004000804003200002c00001e00001c00 5 29) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R1_pos3 : ckA 11 32 1 8 5 37 0xa41194115411a3119311731143114211321104210321a83098308730683058308430a82098208720682058208420a3209320832093108310431082104210082004100722072303120313 [] [(32, 3, 0), (3, 33, 0)] [] (.LM 75 0x36081b060900360c0006081b3a0d1b340d02140d003a0c00340c00140c1d3e0d1a3e0d0a180d0c0e0d00181c003e0c1f3c751f3a69021a290c161d0c121d1f420d1f400d0340090d260900161c00282c003a6c003a68002a50002c57003c74002e5800260800427c00447800305c002648002444002240001a2800182400468b003c7e001e4200102a00102600488c00407c003e78003e74003c70003868003668003260001e38002634001a30001c2c00182c00182800161c00121c001018000e14000c1000420c000e0c000a0c004008003208004804000804003400001a00 2) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R1_pos1 : ckA 12 1056 1 8 5 31 0x93214321b411a411a311931132110321b83098308730683058308430b3208320432083107310431082107210421008300820072004100722072303120313 [] [(25, 3, 0), (3, 26, 0)] [] (.L 93 0x1a18150034300034141a22311a0e1500344400341c1136691b1e451a02311a021d0c080507080500363c001814001810000e101b143d1b023d1b06290c1a15071a150c1e11071e111b3c0d0f0805001a14001e10003c0c0d1e150f12150f10111e320d001e24001e2000320c111a310f18250f14250f1c210f14211a061d0d0c1519340d000e0c001a1c001a18001e34001e30001e28001e1c00223c00223400244400264b00284c001010003c6c002a50001c20003a7a00386f002c5700203f00203b001632003668003c64003464003a6000305c001e38001a30001e28001a28001824001424001620001420001418001214000c1400101000340c00140c000c0c002c08003804003604003404000804002e00002000 5 26) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R1_pos2 : ckA 12 544 1 8 5 27 0xa3214321b411b311a31132110321b830a83098308730683058308430b320a32083204320821042100820042004100722072303120313 [] [(22, 3, 0), (3, 23, 0)] [] (.LM 61 0x2e340d305d1814351702350d14050a0a05002e0400345c0030280014141a065d1810291802291806210a081518340d0a080500141000340c0a0e111a2c0d00141c002c0c0a121d0a101d162e0d001420001a28001c34000a04001e3b00203c000e14000e1000346000224000121c00326a00244700162700305c003458002e58003254002a5000264800182c00142400142000101c001018000e10000a10002e0c00100c000c0c002608003004000804002800001800 13) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_R1_pos0 : ckA 13 2592 1 8 5 31 0xa3214321c411b411b311a31132110321c83098308730683058308430c3208320432083107310431082107210421008300820072004100722072303120313 [] [(25, 3, 0), (3, 26, 0)] [] (.L 93 0x1a18150034300034141a22311a0e1500344400341c1136691b1e451a02311a021d0c080507080500363c001814001810000e101b143d1b023d1b06290c1a15071a150c1e11071e111b3c0d0f0805001a14001e10003c0c0d1e150f12150f10111e320d001e24001e2000320c111a310f18250f14250f1c210f14211a061d0d0c1519340d000e0c001a1c001a18001e34001e30001e28001e1c00223c00223400244400264b00284c001010003c6c002a50001c20003a7a00386f002c5700203f00203b001632003668003c64003464003a6000305c001e38001a30001e28001a28001824001424001620001420001418001214000c1400101000340c00140c000c0c002c08003804003604003404000804002e00002000 5 26) = true := by decide +kernel
private theorem cert_L1_R2_pm1232_BASE : ckA 11 544 1 8 5 81 0xa821982197218721682158218421a32183214321a4119411841174115411a311931173116311531143115211421132110431042103210211a830983097308730683058309430843074305430972087206820582084207420a3209320832073206320532043201870841074105410a31093108310731063104310a2108210721062104210321008700830073004300820072004200320041002100722072303120313 [] [] [(3, 65, 0, 3, 64, 0), (61, 3, 0, 62, 3, 0)] (.R 1166 0x66b4005aa4005698009a88006688008084008460007060006a6000845c00705c006a5c009858008658008458007a58007058006a58003c5800845400704c007048007044008040004040002c4000843000862c008424007424008420007420006c20006a20003020004a1c00201c00820c004a04002004001604226b3527850d26850d25850d1c79091b79091879091779091679091579090979090879091875091275090c7509097509087509186d012584fd1676f5186cf5166cf5086cf51874f10974f10874f1166ced186ce1176ce1166ce1126ce1116ce1096ce1086ce1096cdd1130d91878d51778d51678d50878d5291eb53308b52b1e993356893308894002854002613d44593b44594c20591e0a593308594802594502594402594302594002593f025938004d3844493a12493612493846453646451846453842453610452242412042411642414002412d283d1042311016313a103140023110422d1d0a2d48022d45022d43022d40022d3f022d3c30253a30253630253c2e253a2e25362e253a24253624253c10253a10253610251846213c2e213a2e21362e213c2c213a2c21362c213a24213624213622212a2221232221290e2140022125361d1b2c1d25221d1b1e1d16141d1b101d100a1d104215212c15211e15211615225a11165a11160a1141020d40020d104205252205212205211605031605110e050b0e05180a05160a050c0a050b0a05080a0500849c008498008494007e94007a88007688007088006a8800568800708400787000786c007860007460006c6000785c00745c006c5c007858007458006c58007854005a50007448006c48006c4400544400464400424000523c004c3c00423c00363c009c30002c28003620002c2000182000521c002c1c00221c00161c003014002c14001814001614001014005a1000700012850d2578fd2284f52284ed1878e91778e91678e91278e91200e11100e11878d91778d91678d91278d91178d92278d5041eb542449d42449942449538008d2b1e89380089051e853800854224713c24714222713c227142246d3c246d42226d3c226d385c614224613c24613524613a445d42245d3c245d42225d3c225d4e105d4d105d3a42594224593c24594222593c22594e10594d1059480c594224553c24554220553c20554e10552d1e5118244d4244452a42452a2e45232e45212241265a3d1b5a3d29563d22283d21223d4e1031160a292a2e21232e211b2e21182e21162e21152e210c2e2129561d11421d161e1d160a1d110a1d0b0a1d161c191844151644151144150c44150b4415084415222815164411114405220a05386c010070d80078d4007894008488007488007484005c60009c5c009a5c004450008448007848003048008444007844004a44004244003844002e44008440007840005a3c00563c002c3c002c38003024003820002e2000561c004414005a10004410002c102779092679092579092279091279091179091079091022f12278e92178e91278e93878d93c6cd5041eb53c449d3c44993c44953c42954d2289041e89040a892e2e61051e614e105d4d105d051e59041e59422c553c2c552d1e51221e513c46493a46493646491846493c44493c44453644452a44452544452344452144451c44451844451744452d443d18443d16443d2b3e3d16443905163105442d1846252a24252324251c44211744212922212222212b3e1d221e151246011144010078d80066a80064a40056a4005a94007888007884005a6c00845c00785c005c5c00545c008458007858005858003658005854005448004648002c48005244004444004c3c00443c003e3c00443800703000582c003e1c006610001e10089b31488915489511227109177109167109157109276f09266f09256f094286fd2c5afd2c04fd276ef1266ef1256ef11200f11100f11000f14278e14274dd3c74dd4078d93e78d93878d93c74d93d72d93c72d93800d93700d94e9ed53f62b53352a92552a92152a91e52a93150a93266a52b66a52d62a52a52a12b5a993352992a5299424c952d42953c008d3c5a89385a892b5a893352892a5289352489051e894d16893d00893c00893c5a85385a852d44853c008542386d3c386d2d2c6d222e610812613c5a5d385a5d2e5a5d2e465d2a465d35245d3c5a59385a592c5a593352592d44592c44592944592144592d2e590e28593524592d24591e1e593c5a55385a552c5a552d44552c42552d2e554e2c55222c552d4451222c512d1e5117244d16244d2a52492a46493644492a4449294449274449254449234449164449232e492722492522491812494d06493644452a4445294445274445254445234445214445222c451c2c45182c45172c45222445212a41162a412224412d443d223c3d213c3d1f3c3d1f283d1b283d18283d16283d26243d22243d223c392224391e1e39385a31212c312116311016311312312c5a2d2d442d2c442d29442d21442d222c2d102a2d2d182d2a4625294425232e25182e252924252224251c2425172425162425291025294421222c211b2c21152c213512211c1221171221131221121221213c1d203c1d1f3c1d1f141d0b141d182815162815181e15111e15101e151d1c150c02150b02153352112d44110f0a1141920d1d2e0d0d180d17120d488a053f88050c14050b14053d72013c72013a6e01386e011332010c3201112401102401001a3000180c00160c001804001604006c30005a30002e30002c30009a2c002c2c003824002e24002c24002c20002c14002e0c009100008470007870004c7000446c00446000445c009c58009a58004458004c48004448004430004424009520006e9c006e98005a98006e94006a88005a88005a5c005a50005a30006e000097280099200084dc0074dc0074d8005eb4007448001404000e0400992f0060bf009b30009b20007aec0078e8007ae40078e40062c00062b40062a0005294005284005278002828001e1c009018001c18002814001e14001c14009f38009f3400911400890c0087080091000088fc0086f80084f40084f00084ec0084e8009ed40066c80066c40066b4007eb00066a40056a40054a40062a00052a0008498004a88005484005284004484004280005478005278004478004278004078003e7800847000446c00386c00465c00305c004458003c58003a58003858003058002e58004454004254002e54002c54004450003e50003c50003c3c003c38002838002c3000442c002a2c003e28003c1c00901800661000441000920c007e08009004007e0400320000240000a13f008f26008f22008d17008d13008d0f008d0b0078fe0078fa0068cf004ea200488f00488b00488700488300487f00487b00347200346e00286600286200285e00285a002856009f38009f34009b30009728009b20009920009520009114009510009110008b1000890c008708009304009d00009100008b000088fc0086fc0084fc0086f80084f40084f00080f0007ef0007cf0007af00084ec007aec0084e80078e80076e8008ee4007ae40078e40074e40078e00078dc0074dc0070dc0076d80074d80072d80070d8006ed8009ed4009cd4009ad40098d4006cd4007ec80066c8007ec40066c40062c00070b8007eb40078b40070b40066b40062b4005eb4005cb4009cb00080b0007eb0005ab00066ac0064ac0062ac005aac0086a8007ea80066a80064a80062a80086a4007ea40064a40062a4005aa40056a40054a40062a00054a00052a000849c00789c006e9c00529c007898006e98005a98005698005498005298004e98007894006e94005a94005894005694005494005294004c9400748c006c8c005c8c00548c007688007488006c88006a88005a88005888005688005488005288004e88004c88004a88004688007484005884005484005284004a8400448400428000567c005478005278004478004278004078003e78008674007e74005274007870004c70004470003a7000786c005a6c004a6c00446c00386c006c60006a60005c60004660004460006c5c006a5c005a5c00465c00445c003a5c00385c00365c00305c009c58009a58006c58006a58005858004458004258003c58003a58003858003658003058002e58009c54004454004254002e54002c54004450003e50003c50003650003450003050002c5000984c00324c00304c002e4c002c4c009a48006a48005a48005248004e48004c48004a48004448003848003648003048002e48002c48002a48002648009a44004a44004244003844003644003044002e44002c44002444009840004040002c40002a40002440002240003c3c00363c00303c002c3c00283c00243c00223c00203c003a38002c38002838002438001e38008634005234003a34006c30005a30004430004230003230002e30002c30002630002030001a30009a2c00582c00442c00422c002c2c002a2c00202c001a2c00182c003e28002c28002828001828001628006a24005a24005224004424003824002e24002c24002624002424001824009c20009a20009820006a20003620002c20002a20002620002420002220001820001620001220003c1c00221c00201c001e1c00161c00141c00101c009018001c18003c14002814001e14001c14001814001614001414001014000e14006610005a10005210004410000a1000a00c009a0c00920c003a0c002e0c00260c00240c001a0c00180c00160c00120c00100c007e08006808005808009204009004008c04008a04008804008604008204008004007e04001404000e04000c04000a04007400007200006e00006c00004800004600004400004200003200002e00002c00001800 3 65 0 3 64 0 (.R 212 0x549400805800805400843000263000802c001a2c00982000840c007a0c003a0c1699212c9d01169d01159d013f4ab13f64952a64952a62954010594002414270311370314206313806311306310d3a2d1d2c2d40102d4c2c2142700d13700d426e0d3d180d1d160d13000d104005036e01031801009d00009cb0005498006494006294009c58009858003a58009c54007a30007030003a2c00802000700c006e0c004004001800169b31169b2126850d25850d1c850d4e19014e1101036cf90c6cf5036cf5036ee10c6ce1036ce1036cdd036ed94e2cb14e2ab13f2ab12a66994238993256953156953252953152952a52954236953f02951d52594e2e594d2e594d24594e2e554018411044313d10313810311310311300311d522d292c2d2a1025291025133021132e21132c2140182136180d37120d200e050312010c100100669800569400529400847000846c009c5c009a5c005458005258007e5400304c002e4c002c4c009a48004440008030006c30006e24007a2000702000542000522000262000401c004a04001200001000176b39086b39176b35126b35086b3112850d09850d0b86fd1684fd1584fd0974dd0970dd335a993356992b0e95290e95422e71421071422c6d42106d42105d2a6659295a593344592a3c59293c5942105942105518704d17704d16704d08704d4d4449421049351049222c41421031381031361031001031400631295a2d295a25382e25002e253824250024254210252a3c21293c214230214030213d3021383021363021353021422e21352e21422c213d2c21382c21352c211e2c21002c2138242100242138222120201d202005101605250e05100e0509740108740117700116700112700100800c 61 3 0 62 3 0 (.L 92 0x449059009058008858168711167f11488a593f58594354593f54594352593f5259481659431659488a2d433a2d007eb00086a8007ea80086a4007ea4008674008a58008a2c0b99212a86fd2986fd3f16b1434ca9434aa9432ca9434ea5433aa53f3aa5432ca53f2ca5431aa53f8675433875431675452a593f16594580554058554042554020554318354316353f862d45802d40582d4c182d0080b000869c00869800869400808400867000865800804000983000863000982c00862c402cb1402ab14016b14312a94312a543249d432499432495402c85402a85401685430675431271431259430649402c414306354384314c26314c1031430631420631402c2d4c102d43062d43062543840d437c0d007c0c 22 68))) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R0_pos3 : ckA 11 512 1 8 6 66 0xa7218721682167215821572184217421a321832173216321532143217311631153114311521142110831073104310421041102119870a8309830873068306730583057308430743084207420a32083207320632053204320a4108410741064105410a3107310631053104310a21072106210521042103210072003200722072303120313 [] [(49, 3, 0), (3, 50, 0)] [] (.LM 635 0x6214001c14316c150e6c153126150e1e15001e1400323c003c6400407800448000624c006c38006c140044080e62d90e5ed90e58d90e04d9137ec50e7ec50e7ebd3f62bd0e80b10e04b13f1c4d31124d3156392b54393624392f24392b24392c2039311a392b1a393112393156352b24353658152280090e8009220609006238006224007ec40068c4007ebc006cbc008088006c48005e48005648005840008038007e3800543800623400622400581400440c0080080006080e7f012207010207011262d9097ec53f64c53f06c53406c5366abd126abd3f64bd403c89403e793654492f54492b1a493110492c82412c06412f36392a36392a24393f1a392f1a392a1a393156352f54352a24353110352c06152c620d22620d02620d405809035809007ec8006abc0082b00080b000807c006a48005448003638007e3400563400622000261400620c00580c1f51010d7afd3f80c9355cbd4180b1415ab1405ab1035ab131124d310a4d351a492b1a492a1a493110492c56411b14393112391b12393554352b54353d1835351435311035353a29353829311425314e213114212c5a151328152d06152c06152d800d316c0d2c5a0d0080c8006ab80082b40080b4006aa800807c00507c006a74006a70008240005840005640006c38005434007a30006228003a28003828003628003624004e20005a14002814006c0c005a0c2c07052c07012207010207010258d91d54d51c54d51c28d54006c93460c52206c51306c50906c53662bd3262bd355cbd3568b93560b94106b54006b54070b1366eb14066b13866b13664b13164b13668a93568a93556a91f56a11f16a1314689401e7d3556752b54753528752b00752a00753556712b54712b00712a00710a346d09346d1c3a5131144d3f124d352849352649310a492b00492a00494106412c00412b00411f283d40143d4014393114393602392b00392a00391b00391222352f14352a14353f10353d1035350a35310a353502352b00352a00353d0e313d02312f3a292a3a291c3a291d28291b20293106291b20251a1425101425271421310a21121a151414151314151214150f14150e14150d14151210150d10153606153506153106152d06153f800d36640d2d640d2c640d22640d02640d13280d407009366e09376609316609335a09325a093258093d76050e18050d0c050c0c052c56011c3a010e26010d24010e1e010d1e010064b000281400280c0058080058000066b40064b40066b00064b0006488006a50003a50003a28003428006608006408003a000070cc006ecc006ec8006eb0003e74003e68003e50003e3c007008006e080076e00074dc00567c00427c005674005474005670005470005648005448001014007604005600005400004687007aec0078e80060ac005ca800628c00488c001a28007e20007a20001a20007a1c00181c001a18001818007ef7007cf30080fc0080f8006cd4006cd0006ad00080cc0070cc006ec8006cc40068c4006ac00068c00068b80066b40064b40070b00064b00062b0006aac0068a80080a00056a0004a9000628c006288006a70005e6c00546c006a50006a4c00284c00283c00263800243400223400223000502c003e2c00202c006a28002828002028002624002024002420006c14006a14001014006c0c006a0c00680c00280c00200c00120c006608006408006208003600002000001e00001c00001a000083030072e30072df0072db0072d70072d3004c97002c6e002a53002a4f002a4b002a47001842000c2e0083000080fc0080f8007ef4007aec0078e80080e00076e00074dc006ed8006cd4006cd0006ad00070cc006ecc006ec8006cc80066c8006cc40068c40066c40064c4006ac00068c00062c0006abc0064bc0062bc0068b80060b8005eb80080b40066b40064b40070b0006eb0006cb00066b00064b00062b0005ab0006aac0062ac0060ac0058ac0068a8005ea8005ca80056a8005ca40054a40080a00056a000629c004a9000628c00488c00808800648800628800468800448000567c00507c00427c008078004478004078003e78005e74005674005474003e74005670005470003a70005e6c00546c003e68003668003c64003a6400386400346400326000305c002e58003e50003a5000385000284c00564800544800284800264800244400364000803c00323c00283c00263c008038007e38003638002638002438002038001e38007e34007a34002434002234001e34001c34007a30002230001c30001a3000502c003e2c00202c008028006a28004e28003828003428003228002828002628002428002028001e28001c28001a28007e24002624002024001c24001424007e20007a20004e20002420001a20001420001220007a1c00181c00101c002c18001a18001818000e18006c14006a14002614002414001e14001c14001a14001414001014000c1000820c00800c007e0c006c0c006a0c00680c00640c00620c00440c00260c00140c00120c000a0c008008007008006e08006c08006608006408006208005a08005808004c08004408007a04007604007204006c04006a04000c04000804005600005400005200003a00003800003600002a00002600002400002000001e00001c00001a00 5) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R0_pos1 : ckA 12 1088 1 9 6 35 0xb321632143216311531143114211043104210411b930a930983079305930943084309420b3209320b4109410b310931083104310821032100930082003200822082303120313 [] [(30, 3, 0), (3, 31, 0)] [] (.LM 80 0xc140534190034180034141a06191a1a151a061500343400340c1a14351a360d1a240d00342800360c00240c1a20291b3c0d123c0d002028003c0c1010291e420d002020001a1400420c1a2649081e411a00291018210d1015213e0d000c0c001618002234001e2c001e2000264400263c00344c00284c002a53003868002c54004278004070002e58001a28001a2000182000140000448700448300305f001c3700123200122a000e2200427c003c74003a70003c6c003668003864003c4800264800344000203c00203000142000121c001014000e10000a0c003008004404000804003400003200001c00001800 5) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R0_pos2 : ckA 12 1056 1 9 6 71 0xb8219821792178215921582194218421b3219321832173215321432183117311631143119211521142110931083104310921042104110211b930a930983079307830693068305930583094308430792078205920582094208420b320932083204320b410941084105410b310831073104310b2108210721042103210082004200320031002100822082303120313 [] [(54, 3, 0), (3, 55, 0)] [] (.L 710 0x130821138811086c1100884c00887c00884c006c20001e200088100026101f7711130711443c7d3676211376210f76210f2021443c11130611135a0d00202000884c00764c00344c002e4000406800405c00448000488b0088ec004c9000887c00767c00887800764c005a4c00763c007620008810006c10005a0c004c081372ed0f72ed446ced136ced0f6ced0488d93b3a7d3b367d44067d4406793b36752d204d2d1e4d36164d39263d36163d3b60214416112d5e0d2d400d1f3c0d268a09260609006c3c006c2c0088d80072d8008a9800767400766c00724c005a4000723c005a3c006c2c00602000161000880c005e0c004c0c00400c003c0c008a08000608260715020715041d11446eed1d6ced1b6ced1d66ed0b88d9446ed94406d93906d93b74cd4540994542812d208144167939204d39184d3932412d324139184139323d2d323d39183d041c213006210b3411360611446e0d376c0d306c0d2f6c0d266c0d206c0d026c0d1e600d041c0d4560090360090088dc0074cc008ac0008a84006c74006c6c00404000324000323c007230003c2c00342c002620001c10001010006c0c00600c00080c2157150e85110c6ae5448add3a64cd4562c10362c136187536186d36164d36104d20424119184119183d36163d19163d040a3939363136182d1e182d1a182d04142d306221045c211328212e18213106213006210406210e0c15081811318a0d36760d30620d045c0d13280d14100d008adc0074c8008ac4008a8400568400726400424000763c008838008438006c30006a30005c30003c30003a3000363000343000323000322c006220005c20002820001c1800181000141000760c00620c005c0c3007152607150207151e61110403111f6eed1b5aed3b78dd4506dd396ad9045cd92042d92606d91306d90b06d93a64cd3a72c93a6ac94506c5457ac1447ac14570c13d70c13b6ec1366ec1366eb93762b90362b90812b93704b93604b90304b93b72b5215ead211aad364e99364a854520852d4281443479395a6d39006d2d006d442669395a650c30650b306539284d36184d44164d2d004d2042412128414518412d004119004136183d3b023d39003d2d003d19003d441439421439050c39440239420239045c311e36311d36311a36311d28311b28311922312e1031040c313606313506311e262d1a262d19222d18182d11182d040c2d040a292e62211418211318211018210f18210e18210e14210914210e0e213b06213606213106210402210e141d0e14190c14190b14190e12190a0c15448a0d3b6e0d316e0d306e0d2e6e0d266e0d1e6e0d046e0d026e0d356c0d2f6c0d1e360d1b280d13280d0e140d0a100d04020d457a093670093862093762093760094480054280050f1c050e1205080e051028010f26010f2001006ec0006078005c30005c24002820005c1000280c006008005c080070c4006ec40070c0006ec0006eb80068b8006e98006e7c006e78007250003650003630003030007008006e08003600007ae00078e00078dc007ad000426c00426000425000424000101c007a08000e040080f4007ef0005e84005a84004a84004684005a6c005a4c00142000141c00141800140c008004005a00004e97004e8f0085000082fc006abc0064b4006c9c00509c001c30008828008428001c28001c24001c0c00890b008707008b10008b0c0088ec0076e80076e40074e4008ae0007ae00078dc0076d80072d80070d8006ed80074d40072d40072c80070c4006ec4007ac0006ec0006cc00072b4008aac005eac0052a0006c9c006c98003e7800726c005a6400326000365c003a5000284c00724000284000263c00203c00243800563400423400223400723000283000223000262c00222c00182c00762000142000760c00720c00280c00160c00140c007008006e08006c08003200002000001e00008d17007cf7007cf3007cef007ceb007ce7006ae2006ade006ada0054a700387a002c66002c62002c5e002a53002a4f002a4b001c46001c42001c3e00123600123200122e008b10008b0c0089080089000085000082fc008af40088f40080f4007ef00088ec0078ec0076e80076e40074e4007ae00078e00078dc0076dc0076d80072d80070d8006ed80074d40072d4006cd4007ad00074cc0072c8006ac80066c8008ac40070c4006ec4007ac00070c0006ec0006cc00062c0006cbc006abc006eb8006cb80068b80062b80072b40064b4005eb40064b0005ab0008aac005eac0052a0006c9c00509c008a98006e98006c98004e98006c94004c90006c84005e84005a84005684004a84004684008a80006c80005a80004c8000448000428000767c006e7c006e78003e78006674003e7400726c005a6c00426c003e6c003c6c003a6c004068003c68003868003668005a6400426000326000405c00365c00345c007250004250003a5000365000724c005a4c003c4c00344c00284c003244008a40004040003240002e4000284000264000323c00263c00203c008838008438002438001e38005634004234002234008a30007230003c30003430002e30002830002630002230002030001e30001c3000882c00262c00222c001e2c00182c008828008428001c28001828001628002c24001c24001424007620002620002020001e20001c20001820001420001c1c00141c00101c001818001618001418001218000c14008810006e10006c10005c10003c10003410001010000c10000a10008c0c008a0c00880c00760c00720c006e0c006c0c004c0c00400c003c0c00260c001c0c00180c00160c00140c00100c00080c008a08007a08007008006e08006c08006208006008005c08005408004c08008804008404008004007c04007604001204001004000e04000c04000a04000804000604007200005a00005800003600003200002a00002800002600002200002000001e00 8 19) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R0_pos0 : ckA 13 2208 1 10 6 35 0xc321732143217311631143114211043104210411ca30ba30a9308a305a30a4309430a420c320a320c410a410c310a31093104310921032100a30092003200922092303120313 [] [(30, 3, 0), (3, 31, 0)] [] (.LM 80 0xc140534190034180034141a06191a1a151a061500343400340c1a14351a360d1a240d00342800360c00240c1a20291b3c0d123c0d002028003c0c1010291e420d002020001a1400420c1a2649081e411a00291018210d1015213e0d000c0c001618002234001e2c001e2000264400263c00344c00284c002a53003868002c54004278004070002e58001a28001a20001820001400004487004483003a7a00305f001c3700123200122a000e2200427c003a70003c6c003668003864003c4800264800344000203c00203000142000121c001014000e10000a0c003008004404000804003400003200001c00001800 5) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R1_pos3 : ckA 11 32 1 8 6 25 0xa72197218721682167215821572184217421a321932183217321a31193117311431182114211083104110722072303120313 [] [(10, 3, 0), (3, 11, 0)] [] (.LM 42 0x1a1c071c350d0a1d0d1415001c1c001c28001a28001414001e280f0629001e0c00140c0e0a1d0f160d0a160d001c14001214000e14001824001a1c002234002030002644002440002a4f00284b002c54002c50002e5b00102600305c001e38001c34001e2c001628001018000c1000300c00160c000a08001e04000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R1_pos1 : ckA 12 1056 1 8 6 25 0xb7218721682167215821572184217421b321a321932183217321a31193117311431182114211083104110722072303120313 [] [(10, 3, 0), (3, 11, 0)] [] (.LM 42 0x1a1c071c350d0a1d0d1415001c1c001c28001a28001414001e280f0629001e0c00140c0e0a1d0f160d0a160d001c14001214000e14001824001a1c002434002230002848002644002c53002a4f002e58002e5400305f00203f00203b001026001c34001e2c001628001018000c1000300c00160c000a08002004000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R1_pos2 : ckA 12 544 1 8 6 27 0xb721a7218721682167215821572184217421b321a321932183217321b311a31193117311431182114211083104110722072303120313 [] [(11, 3, 0), (3, 12, 0)] [] (.LM 44 0x1c1c071e390e0a1d0e1415001e1c001e28001c2800141400162b00222c11062d00220c00160c0f0a1d11180d0b180d001e14001214000e14001a24001c1c002638002434002a4c002848002e57002c5300305c00305800326300203f001026003464002240001e3800223000182c001018000c1000340c00180c000a08002204000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_R1_pos0 : ckA 13 2592 1 8 6 26 0xc7218721682167215821572184217421c321b321932183217321b311a31193117311431182114211083104110722072303120313 [] [(11, 3, 0), (3, 12, 0)] [] (.LM 43 0x1c1c071e390e0a1d0e1415001e1c001e28001c2800141400162b00202c10062d00200c00160c0f0a1d10180d0b180d001e14001214000e14001a24001c1c002638002434002a4c002848002e57002c5300305c00305800326300224300223f001026001e3800203000182c001018000c1000320c00180c000a08002204000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2130_BASE : ckA 11 544 1 8 6 69 0xa7218721672157217421a3219321732153214321a4115411a31193117311631153114311421132110831073104310421032104110311a83098308730683058308430543094208420a320832073204320a4109410841074105410a31083107310631053104310a21082107210621052104210321008300730082007200420032003100722072303120313 [] [] [(52, 3, 0, 53, 3, 0), (55, 3, 0, 56, 3, 0)] (.R 572 0x35ed50360bd34780d2e5a0d2e000d03140900780c00600c005a0c0006000314f10314c10314b53c5a293c58293058290a5809031401007828005a280058280014003c5a292c5a292d1029001029085a01005a200856b52b2021030e01005640005c0c005a0c000e000a56b50a54b11064ad0a56a92e0e0d2d0e0d075a01006440005628005c1c005a1c1076c90756b90756b50764ad2d00292c00292b00292d36212b1e1d0a2c01005a6c00764000563c00641c002c00105aed072cc9072cb50f64ad1000ad2d2c6d322c412d2c41002c41321e1d165a01006458005a5800643c0f76c93234592d3459322a592d2a593234552d34552d34212d0e2132341d2d341d32321d2d321d006468005a68006464005a6400763c322a692d2a69322a652d2a653228652d28653b2a3d322a3d2b121d071201007654006454005a54006450005a5000562400080c0012000800ad3b40553240552d40553240512d40513b44413244412d44412b00252b3621041e0d083601092e01004054004050006440005a40004440002e2400562000362000342000321c001e100010003c5ab13248592d4859201e55201e51201c51321e412d1e41221e413b423d32423d2d423d22423d04183d2d4829170e252b0e211b0e211a0e21000e212b341d1b341d19341d0f46110734010078b400768000485800463c00423c00403c00403800482800562400341c002e1c001810225aed3d6ab93c76b53c5cb53c76b13b5ab13004b11000ad0f00ad0700ad3b5a853b00853200852d00853b5a810f3e810e3e812d006d3200692d00693200652d0065242a592434553200552d00552000553200512d00512000512b364122364132423d2d423d22423d2b343d21343d202e3d231a3d040a3d202e391f1e39171e39241229243425242a251a2a25170e252b00251b2c211b20211a0e211b341d2b221d17221d1a1e1d191e1d171e1d0f18150c0a1106021138740d04020d3d6c093e60093660092c5c092c5a093256011636011036011534010f3401143201142a010f2a01092a0107220100140c006abc005428002c28003420002c2000341c002c1c007cc0006cc0006cbc006abc004268003e5800423c003e3c006c08004200007ad8007ad400488400487c004868004858004854004828000c0c007a08000c040080f4006490005a90004a90005a88005a84005a6c005a68005a64005828001818001814005c08005a08005c00005a00005800004c970083000066b80064b40062b00064ac004e9800648800648400646800646400463400263400243000221c0064000085070087080078ec007ad40076cc0076c80076c4007cc0006cc0006abc007ab80078b80076b4005cb000509c007688007684006480005a8000407c004278003464003658007654003454002c54003250002a5000304c003048005644002e4400764000564000364000763c00563c00343c002e3c002e38001e38007a0c00780c00740c007c08006c08005c08005a08004000002e00002c00002a00002800002200002000001e0000890f007efb007ef7007ef3007eef0072ea0066da0066d60052a3003a82003a7e003a7a00386f00386b00386700386300245e00245a00245600245200164600164200163e00163a0087080083000080f40078ec0074e0007cdc007ad8007ad40078d00076cc0072cc0068cc0076c80066c8007cc0006cc0006cbc006abc0060bc007ab80078b8006ab80066b80076b40064b4005cb40062b0005cb0005ab00064ac005cac005aac0058a80056a800509c004e98006490005a90004a90007688006488005a88007684006484005a84004884004484006480005a8000487c00407c004278005a6c00566c00446c006468005a68005668004868004268003668006464005a6400346400405c004858003e58003658003458004054003454003254002c54004050003250002a5000304c003048002648005644002e44007640005640003640002c4000763c00563c00463c003c3c00343c00323c002e3c002a3c00283c00203c002e38002838001e38004634002634001e34002430001e30001a30003a2c00242c00182c005828005428004828002c28002e24002a24001424003420002c2000202000142000321c00221c001e1c00121c00101c001818001e14001814001614007010004610000c10000a1000880c007c0c007a0c00780c001e0c00140c00120c00100c000e0c000c0c00080c007c08007a08006c08006008005e08005c08005a08005808005208007e04007404007004000c04000a04000804000604007600006400005c00005a00005800005600005400004200004000003800003600003400003200002e00002c00002a00002800002200002000001e00 52 3 0 53 3 0 (.R 12 0x377c0d007c0c3e040d000608037a09007a0c0304f53d6a0d3d5c0d006a0c005c0c000608 55 3 0 56 3 0 (.LM 5 0xc1000080c04061904700d00700c 4))) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R0_pos3 : ckA 11 512 1 8 7 33 0xa32163215321432163115311431152114211043104210411a83098308730683058308430a3208320a31083104310a210821032100830082003200722072303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.LM 92 0x3e1405327d1916151f0c15003e6400322c003e181f3c650b3c65191c2d1e102d1f1819003c64001c2c003c200018181e30650e102d1e1a210c0a191f0619003c60003c34003e30001c20001814003e0c0d1c791f36651e3a611e34611e3a391d2c391e2e35171e351f06310e1a210e18210c12150c10151f380d000c0c001618001614001a2c001a20001e3400203c002243002444001214003e6c003c68003a60003c5c003a5800264800182400182000180c00407f00407b00407700284f001432003e78003c74003e70003668003664003460003260002e58003054002c54002e3c003238002c38001c34001c30001a2000162000141c001014000c14000e10000a0c002808004004000804002a00001800 5) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R0_pos1 : ckA 12 1088 1 9 7 33 0xb32163215321432163115311431152114211043104210411b930a9309830793059309430b3209320b31093104310b210921032100930092003200822082303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.LM 92 0x3e1405327d1916151f0c15003e6400322c003e181f3c650b3c65191c2d1e102d1f1819003c64001c2c003c200018181e30650e102d1e1a210c0a191f0619003c60003c34003e30001c20001814003e0c0d1c791f36651e3a611e34611e3a391d2c391e2e35171e351f06310e1a210e18210c12150c10151f380d000c0c001618001614001a2c001a20001e3400203c002243002444001214003e6c003c68003a60003c5c003a5800264800182400182000180c00407f00407b00407700284f001432003e78003c74003e70003668003664003460003260002e58003054002c54002e3c003238002c38001c34001c30001a2000162000141c001014000c14000e10000a0c002808004004000804002a00001800 5) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R0_pos2 : ckA 12 1056 1 9 7 32 0xb321732143217311631143114211043104210411b930a9309830793059309430b320932083204320b31093104310921032100930092003200822082303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.L 85 0x171e0d0f0c0d001e18002e0c0f0a1917300d17000d031a01001e1400300c001a0c0f14150d3c0d18360d003c34001e2800360c0d36790f10291b3c0d003634001e20003c0c0d1e791e3a3d1d2e3d1b10350f1c210d1c210f16211b06210f16150b10151e380d0d1c01000c0c001418001414001c28001c20001c00002038002240002e0000244700325c002648003c6c003a64003a5c00284c001620003e7b003e7700346e002a5300183600122e003c74003c7000346400366000305c003258002e58002e3c001e38001e34001c34001e2c001c2000142000181c00121c001014000c14000e1000360c00100c000a0c002a08003e04000804002c00001600 3 23) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R0_pos0 : ckA 13 2208 1 10 7 32 0xc321732143217311631143114211043104210411ca30ba30a9308a305a30a430c320a32093204320c310a3104310a21032100a300a2003200922092303120313 [] [(27, 3, 0), (3, 28, 0)] [] (.L 85 0x171e0d0f0c0d001e18002e0c0f0a1917300d17000d031a01001e1400300c001a0c0f14150d3c0d18360d003c34001e2800360c0d36790f10291b3c0d003634001e20003c0c0d1e791e3a3d1d2e3d1b10350f1c210d1c210f16211b06210f16150b10151e380d0d1c01000c0c001418001414001c28001c20001c00002038002240002e0000244700325c002648003c6c003a64003a5c00284c001620003e7b003e7700346e002a5300183600122e003c74003c7000346400366000305c003258002e58002e3c001e38001e34001c34001e2c001c2000142000181c00121c001014000c14000e1000360c00100c000a0c002a08003e04000804002c00001600 3 23) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R1_pos3 : ckA 11 32 1 8 7 21 0xa82198218721682158218421a32193218321a31193117311431182114211083104110722072303120313 [] [(10, 3, 0), (3, 11, 0)] [] (.LM 39 0x181c071a310c0a1d0c1415001a1c001a28001828001414001c280e0629001c0c00140c0d0a1d0e160d0a160d001a14001214000e1400182400181c001e3000203c002243002444002648001a3300102600284c001c34001a30001c2c001628001018000c1000280c00160c000a08001c04000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R1_pos1 : ckA 12 1056 1 8 7 22 0xb82198218721682158218421b321a32193218321a31193117311431182114211083104110722072303120313 [] [(10, 3, 0), (3, 11, 0)] [] (.LM 40 0x181c071a310c0a1d0c1415001a1c001a28001828001414001c280e0629001c0c00140c0d0a1d0e160d0a160d001a14001214000e1400182400181c00203000224000244700264800284c002a53001e3b001e37001e33001026001a30001c2c001628001018000c10002a0c00160c000a08001e04000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R1_pos2 : ckA 12 544 1 8 7 24 0xb821a82198218721682158218421b321a32193218321b311a31193117311431182114211083104110722072303120313 [] [(11, 3, 0), (3, 12, 0)] [] (.LM 42 0x1a1c071c350d0a1d0d1415001c1c001c28001a2800141400162b00202c10062d00200c00160c0e0a1d10180d0b180d001c14001214000e14001a24001a1c00223400244400264b00284c002a50002c57001e3b001e37001026002e5800203c001c3400203000182c001018000c10002e0c00180c000a08002004000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_R1_pos0 : ckA 13 2592 1 8 7 23 0xc82198218721682158218421c321b32193218321b311a31193117311431182114211083104110722072303120313 [] [(11, 3, 0), (3, 12, 0)] [] (.LM 41 0x1a1c071c350d0a1d0d1415001c1c001c28001a2800141400162b001e2c0f062d001e0c00160c0e0a1d0f180d0b180d001c14001214000e14001a24001a1c00223400244400264b00284c002a50002c5700203f00203b002037001026001c34001e3000182c001018000c10002c0c00180c000a08002004000800 7) = true := by decide +kernel
private theorem cert_L1_R2_pm2132_BASE : ckA 11 544 1 8 7 65 0xa82198218721682158218421a3219321832153214321a4115411a31193117311631153114311421108310731043104210411a830983087306830583084305430a4209420a32083204320a4109410841074105410a31083107310631053104310a2108210521042103210083007300430082004200320041003100722072303120313 [] [] [(47, 3, 0, 48, 3, 0), (3, 51, 0, 3, 50, 0)] (.R 558 0x2f6e0d2a520d33100d006620006e0c00540c00520c336a2135442137160d29160d2a100d29100d006a88006e2c00522c0054200052200850a90850a5085aa1350a89350289373c2d293c2d37102d2d3421293421281e21373c0d313c0d293c0d1e160d02160d0b3c09005a6800526800503c003c2c006e20005a20004414004404086cdd0f5aa12d2a69292a692d1e691e102d29002d1e002d363421372a21362a212d2a21292a212d1e21330821221215220e151e2c0d222605221205220e05006c68006e54006c54005a5400525400444c005a3c004424003c2000441c004414001010002c0c0012040016000f6cb5362a69361e69373c55363c552d3c55293c55371e55361e5522304d220c25373c21363c212d3c21293c211e2a21220c1d220815081e110f021116160d090c050b2c01004460003c54006e3c006c3c002c2c004418001218004410001e10001e040b50a5040c893740792228612226611e1e5522284d373e3d363e3d2d3e3d373a3d363a3d2d3a3d1e102d16102d2214251e2c21223a192228190922192202190f42110f0211222a050f2a05222805006e80006e7c00447c006c78006278006e74006c74005a7400445000423c003e3c003c3c00502c004428002c20003a1800221800140c002a042052dd1f52dd1d3cdd1f52d93062ad3156a9376ca53754a50f00a10800a1223a7d37347d376c793652793104793754753652752d44752a44752944753600752d00752a0075290075362a692d0069290069222a611832552d00552900551e0055223251222a51222a4d2d3a3d1f3a3d1e3a3d1f343d1e2c3d211c3d28103d040c3d1e102d16102d29002d28002d2232291928292216292216252834211e2c21282a211a2a21162a21002a21282021162021161e21151e211d22191422190922191d1e19111a190f1a19111819090219080211336a0d1e2c0d0a160d3958093158091e52091522051422051322051118051510050f10050f0e05090e05080e050f06052d50011d34011534010f34010f2a01082a010820010060ac0056a800160c0016000072b00064b00062b00062ac00442c002a2c002a200062080070c4006c54003a54003a3c003a000076e000447c00447400446400445400442c00101c000e040078ec005a8800548800528800468800528000527c005268001a1c001a18006a14001a14005208005400005200007af300488f007cf4005ca8005aa4005aa0004a90005a7c005a68004238002438002234002230002020005a00007ef8006ed80070c40062c0006cb8006cb40072b00062b00060ac006ea8006ca4004c94006c7c005a78005278006c74005a74005274003e74003c74006e68003a68003260006c54005054003454002c54003250002a5000304c002a4c002e48002e44005040002c40006e3c006c3c00503c00343c002c3c006e20006c20006a14006e0c006a0c002c0c007208006208005208003c08006a04003c00003a00002c00002a00002000001e000080ff0074e70074e30074df0074db0068d6005cc6005cc2004e9b00387a00387600366b00366700366300365f00225a00225600225200224e00184200183e007ef8007cf40078ec0076e0006ed8006acc0072c80070c40062c0006ebc006cb80068b8005eb8006cb4005cb40072b00064b00062b00062ac0060ac006ea80062a80060a8005ca80056a8006ca4005aa40054a4005aa00054a00052a0004c94004a90005a88005488005288004688005280006c7c005a7c00527c00447c005a78005278004078005a74005274004474003e74003c74006c68005a68005268005068003e68003a68004464004460003260003c58005054004454003c54003a54003454003254003054002c54003250003050002a5000304c002a4c00284c002e48003a44002e44002a44002844002644002444005040002c40006e3c006c3c00503c00423c003a3c00343c002c3c002a3c004238002438001e38002234001e34001c34003830002230001a3000442c003c2c002c2c002a2c002828001628002224001624001424006e20006c20004420002a20002020001e20001620001e1c001a1c00121c00101c004418001e18001a18001818001218000e18006a14001a14001214000e14006610004410004210001010000c10000a1000800c00720c006e0c001e0c00160c00140c00100c007208006208005808005608005208004e08007404006a04006604004404001e04001804001004000e04000c04000a04000804000604006c00005a00005400005200005000004000003c00003a00003600003400002c00002a00002000001e00 47 3 0 48 3 0 (.R 3 0x660c00600c00540c 3 51 0 3 50 0 (.L 13 0x31060900620c00060831560d03720900720c00560c39640d2b600d31540d30540d2b540d00640c 2 49))) = true := by decide +kernel
private theorem cert_L1_R2_pm2032_BASE : ckA 11 544 1 8 8 23 0xa8219821872168215821842193218321732184115411a31193117311431182114211083104110722072303120313 [] [] [] (.M 0 0x0 15 1 (.L 31 0x111a25002224001a24111e25111c250d0a250d1415002238001e24001c24001214001414001e2800223c00244400264b00284c002a50001a28002c5700183600162b001026002234001820001018000c10002c0c000a08001604000800 9 17) (.L 22 0x101e1d00201c001e1c100a1d0f0a1d1014150f1415002028001e28001414001214000e1400162b00102600203c001e24001e1c001018000c10000a08001604000800 7 16)) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm1230 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 1 2 3 0 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 4 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k → Wc n (b p₂) true (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R1_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R1_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R1_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1230_R1_pos0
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
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 4) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm1230_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR0 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm1232 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 1 2 3 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 5 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k → Wc n (b p₂) true (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R1_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R1_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R1_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm1232_R1_pos0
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
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm1232_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR0 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm2130 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 2 1 3 0 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 6 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k → Wc n (b p₂) true (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R1_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R1_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R1_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2130_R1_pos0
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
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 6) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm2130_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR0 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm2132 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 2 1 3 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 7 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 5 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k → Wc n (b p₂) true (1) (3) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨
                 (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1056) (l := [0, 1, 2, 3, 4, 5, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2208) (l := [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 5 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 5) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R1_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R1_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R1_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2132_R1_pos0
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
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (3) k₁ → Wc n (b p₂) true (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_R2_pm2132_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR0 (5) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_R2_pm2032 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 2 0 3 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 8 1 e (b x) (b y) (b x') (b y') := hpm
  have Yb := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_R2_pm2032_BASE
set_option maxHeartbeats 800000 in
private lemma solve_L1_R2_3 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hbit : b x' (2 * e + 1) = b x' (2 * e)) : False := by
  have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) < 4 := by have := lt_lt (b x) (2 * 1 + 2); have := lt_lt (b x) (2 * (1 + 2) + 2); omega
  have my_lt : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) < 4 := by have := lt_lt (b y) (2 * 1 + 2); have := lt_lt (b y) (2 * (1 + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b x') (2 * (1 + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b y') (2 * (1 + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hlt_e : lt (b x') (2 * (e - 1) + 2) = 1 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega, hbit]
    cases b x' (2 * e) <;> rfl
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
  have hm2_3 : lt (b x') (2 * (1 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by omega
  have hm3 : lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 0 ∨ lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_3_c3_02
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 2) 1 = true ∧ ei (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 2) 0 = true := by decide
      have heq8 : ei (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 2) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 3) 1 = true ∧ ei (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 3) 4 ≠ 1 ∧ b1 (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 3) 0 = false := by decide
      have heq8 : ei (cd 0xa7318731683167315831573184317431a4215421a321832173214321a4115411a311931173114311421132110831042103210411a830983087306830583084308420a320832073204320a41084105410a3108310731063104310421032100830073004200320041003100722072303120313 3) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm0 : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) = 1 ∨ lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_3_c0_12
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 2) 1 = true ∧ ei (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 2) 0 = true := by decide
      have heq8 : ei (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 2) 8 = 8 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 0) 1 = true ∧ ei (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 0) 4 = 1 ∧ b1 (cd 0xa7318731683167315831573184317431a8219821a72187216821672158215721a421842174215421a321832173214321a41184115411a311931173114311421108310421a830983087306830583084308320a3108310431042103210083004200320041003100722072303120313 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne mx_lt; generalize lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  rcases hm0 with hm0_1 | hm0_2
  · have hm1 : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_31_c1_2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 2) 1 = true ∧ ei (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 2) 0 = true := by decide
        have heq8 : ei (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 0) 1 = true ∧ ei (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 0) 4 = 1 ∧ b1 (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 1) 1 = true ∧ ei (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 1) 4 = 1 ∧ b1 (cd 0xa8219821a7218721682167215821572184217421a3218321732143218411a311931173114311321108310321a83098308730683058308430a320832043208310731043104210321008300730042003100722072303120313 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my_lt; generalize lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    rcases hm3 with hm3_0 | hm3_2
    · exact branch_L1_R2_pm1230 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_1, hm1, hm2_3, hm3_0⟩
    · exact branch_L1_R2_pm1232 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_1, hm1, hm2_3, hm3_2⟩
  · have hm1 : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) = 0 ∨ lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) = 1 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_32_c1_01
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa4115411431142110411a4105410431042100420072303120313 2) 1 = true ∧ ei (cd 0xa4115411431142110411a4105410431042100420072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa4115411431142110411a4105410431042100420072303120313 2) 0 = true := by decide
        have heq8 : ei (cd 0xa4115411431142110411a4105410431042100420072303120313 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa4115411431142110411a4105410431042100420072303120313 0) 1 = true ∧ ei (cd 0xa4115411431142110411a4105410431042100420072303120313 0) 4 = 1 ∧ b1 (cd 0xa4115411431142110411a4105410431042100420072303120313 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa4115411431142110411a4105410431042100420072303120313 1) 1 = true ∧ ei (cd 0xa4115411431142110411a4105410431042100420072303120313 1) 4 = 1 ∧ b1 (cd 0xa4115411431142110411a4105410431042100420072303120313 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my_lt; generalize lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
    rcases hm1 with hm1_0 | hm1_1
    · have hm3_2 : lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
          (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_R2_320_c3_2
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 2) 1 = true ∧ ei (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 2) 4 ≠ 1 ∧ b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 2) 0 = true := by decide
          have heq8 : ei (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 2) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 0) 1 = true ∧ ei (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 0) 4 = 1 ∧ b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_2]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 1) 1 = true ∧ ei (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 1) 4 = 1 ∧ b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1_0]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 3) 1 = true ∧ ei (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 3) 4 ≠ 1 ∧ b1 (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 3) 0 = false := by decide
          have heq8 : ei (cd 0xa7218721682167215821572184217421932183217321a3119311731143118211421108310411a83098308730683058308430842083207320a410841083107310431032100830073003100722072303120313 3) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (1 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact branch_L1_R2_pm2032 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_2, hm1_0, hm2_3, hm3_2⟩
    · rcases hm3 with hm3_0 | hm3_2
      · exact branch_L1_R2_pm2130 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_2, hm1_1, hm2_3, hm3_0⟩
      · exact branch_L1_R2_pm2132 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_2, hm1_1, hm2_3, hm3_2⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near e hce hr2 hem full x y x' y' hxy hbit hxy'
  exact solve_L1_R2_3 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' hbit
