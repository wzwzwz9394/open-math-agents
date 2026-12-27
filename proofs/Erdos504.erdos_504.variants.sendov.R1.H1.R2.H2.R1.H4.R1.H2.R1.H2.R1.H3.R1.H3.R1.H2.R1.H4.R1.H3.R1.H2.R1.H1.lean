import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
Layout L0_R2 (a = 0, c = 2, 6 < e, e + 1 < n - 2): opposite pairs (0, 2) and (1, e - 1) cannot coexist.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1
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



private theorem cert_pm_L0_R2_c1_0 : ckA 10 272 0 7 0 69 0x962176215621462163219711871196117611571156114711461193117311631143119211721162113211930173014301620132017101610131012101972087209620762057205620472046207320632097108710961076105710561047104610731063109210721062103210930073004300920072006200320071006100310021000612061302020203 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 11 0x6e04006604005e040068de0060ce005abe0068c0005aac0060a00056a0005000 1) (.M 0 0x0 2 1 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.LM 41 0x7e0c00140c007cfe007cf00078ec0022280072ee0072d8006cc8003c440066cb00407800880c007a0c006604000a040087120078f60044830087080078e800468800101400830a0070ea0083000070d40080c4006ac40064b00062b0004a8c0018200056b2004c97001c330056a0005808004c08005000001c00 3) (.LM 37 0x2824142225142025141a25002840002224002024001a24001026002844001010000804002c5000120c000a0400305b003260001014007e0c007a0c007cfe0078f6007cf00078ec0036640018200072ee00386f001c37001c330072d8006cc80064a8002834005408003808001c00 9)) (.LM 37 0x7cfe007cf00078ec007e0c00120c0072ee0010260072d8006cc80020240010100008040066cb003a40006604000a04003e74001014007a0c0078f600427f0078e80064b00046840018200070ea0056b200488f001c330070d4006ac40062b00056a0005808004808005000001c00 63)) (.LM 20 0x120c000c0c001026002024002018001010000804002640000a04000a1a002a4c001014002e5700325c001820003467001c33003408000a04001c00 3))) (.M 0 0x0 2 1 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.LM 47 0x6cb03664b13662b1365cb10064b0006cc8006cc40072d80076e70078ec007cf0007efb007e0c00120c002224003c44005cb0004078007a0c0078f6005ebb0044830010260078e8004688001014005e04000a040070ea0070d4006ac40062b0004a8c001e140066040060ce0056b2004c9700244700243f006cb800609c00569c005808004c08004e00002400 44) (.LM 29 0x2c5000284400222400120c00305b001026003260001014007e0c007a0c000a04007cfe0078f6007cf00078ec0036640066040072ee0060ce00386f0024470072d8006cc80064a800609c005408003808004e00002400 20)) (.LM 45 0x6cb03664b13662b1365cb10064b0006cc8006cc40072d80076e70078ec007cf0007efb007e0c00120c002024005cb0003a40005ebb001026003e74001014007a0c005e04000a040078f600427f0078e8004684001e140066040070ea0060ce0056b200488f00243f0070d4006ac4006cb80062b000609c00569c005808004808004e00002400 44)) (.LM 29 0x120c000e0c00202400221c002844002640001026002c50002a4c001014007a0c000a040078f600305b002e570078e800326000325c0066040070ea0060ce0034670070d4006ac40062a400609c005208003408004e00 3))) (.LM 6 0xa04000804001014001010001623001600 1)) = true := by decide +kernel
private theorem cert_pm_L0_R2_c0_nz : ckA 10 272 0 7 0 5 0x92003200210002020203 [(0, 254), (1, 254)] [] [] (.LM 4 0x612000608000404000800 4) = true := by decide +kernel
private theorem cert_pm_L0_R2_c2_1 : ckA 10 272 0 7 0 58 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 [(1, 254), (2, 2)] [] [] (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.L 54 0x2c50910058900050902c54912c5291280491284a09004a080054940054900058a80058a4005cb00060bb0062c00066c40068cf00680c00100c001a2000343400720c00640c0070e60062ca0070dc0062bc003668006cde005abe00386f006cd4005aac006aa40056a4005094005290003a70004808004ea2004692004e8c004684003c74004200001200004c97003e7b000c260058a0000c10003e08004c04000804 36 44) (.L 31 0x101a1d10181d001a1c00203400203000264000181c000e0c002a4f002c5400680c00640c0066d20062ca0022430066c40062c0003058002200001200005cc2003263000c26000c1e005cb00058a8005488000c10004408003208000804 7 16)) (.LM 14 0xe0c000a0c00181c001814001e3000243c00284b002c50002e5b000c1e000816000c10002e08000804 3)) (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.L 50 0x2c50910058900050902c54912c5291280491284a09004a080054940054900058a80058a4005cb00060bb0062c00066c40068cf00680c00100c001a2000343400366800720c00640c0070e60062ca00386f0070dc0062bc003a70006cde005abe006cd4005aac006aa40056a4005094005290003c74004808004ea2004c97004692003e7b0058a0004e8c004684003e08004c04004200 36 44) (.LM 33 0x201c101a1d10181d10141d001a1c00203400203000264000181c000e0c002a4f002c5400680c00640c0066d20062ca0066c40062c000305800141c005cc200326300162b000c1e005cb00058a8005488002028000c10004408003208000804001600 7)) (.LM 14 0xe0c000a0c00181c001814001e3000243c00284b002c50002e5b000c1e000816000c10002e08000804 3))) (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.L 47 0x284a092848090050940050902858910058902c54912c5291004a080054940054900058a80058a4005cb00060bb0062c00066c40068cf00680c000e0c001a1c00343400366800640c0062ca00386f0062bc003a70005abe005aac0056a4005290003c74004808004c97004692003e7b001c37000c1e0058a0004680000c10003e08004c04000804004000001c00 2 40) (.LM 25 0x2640002034001a1c000e0c002a4f002c5400680c00640c0066d20062ca0066c40062c0003058005cc2003263001c37000c1e005cb00058a8005488000c10004408003208000804001c00 16)) (.LM 14 0xe0c000a0c00181c001814001e3000243c00284b002c50002e5b000c1e000816000c10002e08000804 3))) = true := by decide +kernel
private theorem cert_pm_L0_R2_c3_2 : ckA 10 272 0 7 0 19 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 [(0, 254), (1, 253), (2, 4)] [] [] (.LM 19 0xe18000c14000a0800101c00240800224a001223002240001424001e4200162b000816001e38001c34001a3000080c001804001604000600 6) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R0_pos3 : ckA 10 256 0 7 1 21 0x962076205620462063205610461092106210521042103210610051004100310021000612061302020203 [] [(14, 2, 0), (2, 15, 0)] [] (.LM 32 0x14180a16190b0e190a0a190a121500161c0012140b181d0c101d09081500182000203000224000244700264800182c00162800142400121000284f001a33001a2f001a2b001a2700101c000e18000c14000a1000100c002808000804001a00 6) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R0_pos1 : ckA 11 544 0 8 1 68 0x5871a7218721672147217321a8119811a711871168116711581148114711a31183117311a211821172113211a3018301a20192017201520142013201a1015101410131012101a72087206820672057204820472083207320581057104810471083107310a21082107210421032107200620032008100710061004100310021000712071302020203 [] [(20, 2, 0), (2, 22, 0)] [] (.L 586 0x170c91066e5d245819173819172c19005890006e5c004850005818003818002e18002c181450912c0491372c5d37045d1c045d1c025d3772593702592404512402511772191672192c5a191c34191734191634191c2819141c193904192c04191c0419140419160219376009395e09065a09065809374a09064a092404051704050072bc00725c007258005050002838005a18004a18003418007208006008005a08005808004a08004808002e08004804002c043904bd2c0491010491390e5d39045d01045d390459285251292c51140a391408392c5a192d1c191a1c191a08192d02191434151408151402151434110e0a113954092c54092d52092c5209302c09252c09242c09172c09391809370a05060a05240805170405160405005a38005a040058b6005ab00072a80058a8005aa40058a4005258003438007230002e1c001c18003414001c14004810003410002e08002c08001808002e04002c04000a04020ee5390ea92d66a52c66a5164aa53760952960950486912c6691335091390e5d304a59390e592904511a0a39390e31171e1d17181d2a041d0e0a192508191a24150e1a152460111a2411241a11143e091738091638091438090c3009071e090c02090702090700090c8405173805163805143805071e05051a05421405071e010066a40066a0006094006090003e5000483400541c002c1c001e1c00181c003414002814002414001a14008610004a10002410007208003808003008001e08000e08008404003804002804001e04001404000400011f09010509066ee5020ee50568dd2560dd376cd12562c1391ea90704a92d66a52c66a52562a53360a53160a5335ea53360a1335ea13052a12f52a13702953002952c66913360913052910d52910452910104910104710504691a2c5d1a3859390e592904592838512904511f0451050451010451050449390e3d2a043d01043d290835172031021631070631021e2d171e1d161e1d021e1d0f101d2502191210150d08154360112960110e1a111a041114041112041130021129021125021114021112021107760d056609335e092556093054092d54091c3e09183e094228091c28091a28091828091228090f28090c28092502090402093766053760053360053054050254051228050f28050a1a050608051404050228010710010054080060a80060a400609400180c0060040086c00066c00066bc0066b4008430002030001e30001e2c002420001e20001e1c0068140066140066040066d2006cd0006ccc006ec00072bc00304800324000843c00303c003030006e180072df0072db0074e400386800366400346000385000344800843c00283800843000761c00721c00760c002808001404000a0400080400830a0074ee003a73003c6f003a6b0083000078e80074e00072e0006ed0006cd00068c40062c00072bc0066bc0060a80058a8005aa40058a4006294003e78003e74003e70003e60004a58003850002c5000344800284800303c002c3c00283c00243c002838004834001c34003030002830002030001e2c00182c008428001a28002420001e2000182000761c001e1c00181c00101c006e14006814006614001c14001a14006010005210001a10000e0c005408004808006004005204004a04004804001a04001000007f02007af3006ae2005cc6005cc2005cbe0056ab004ca600429600407f00224300223f00223b00223700143200142e00082200081e008300007ef80078e80074e40074e00072e00072dc006ed8006ed0006cd0006ecc006ccc006ac80068c40086c0006ec00066c00062c0007cbc0072bc0066bc0064bc0066b40066b0005ab00072a80060a8005aa80058a80062a40060a4005ea4005aa40058a40060a0005ea00052a000509c004e98006e9400629400609400569400529400869000589000529000509000488c004688005c84004c84004484003e78003e74005070003e70003868003664003e6000346000485c00385c00345c004a58004858003858003458002e58002e54008450004850003850003450003050002c50002a4c003448003048002848003240002e4000264000843c00303c002e3c002c3c00283c00243c002838004834001c34008430003030002830002030001e30001e2c00182c008428001a28002024002420001e2000182000761c00721c00181c00101c007218006e18001c18006e14006814006614001a14001014000c14008610006010005210003410001410000c10000a1000840c007a0c00760c00180c00120c00100c000e0c006008005e08005608005408005208004a08004808004008003e08003808003008002c08002808000808008404006e04006804006604006204006004005a04005604005404005204004a04004804003804000a04000804000404004400004200002800002200001e00000400 36 23) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R0_pos2 : ckA 11 528 0 8 1 35 0xa8119811871168114811831182113211a201920162013201a1012101a720872067206810671057104810471083107310a2108210721032108100710021000712071302020203 [] [(15, 2, 0), (2, 16, 0)] [] (.LM 79 0x2210110411110211113205003244000808113065042c09003044002c08181e4516200900303c00220800200819044518043d0f260911240910240900263c00223c002c1000240818243d13043d11043d160211112609121e09003208003864003a70003c74003e7b00407c00224000243c000804001a42001a3e004280003260002648002644001a2c001620001014000e10003008002c04004487003672003467002e62002a5a00284f001c4600141f000816003654002e54003048002444002c40002440001c3000182400121800440c000c0c000a0c002808002608003404003204000804002a00001400 4) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R0_pos0 : ckA 12 1104 0 9 1 38 0xb911a91198117911491193119211b201a20182013201b10181012101b820982078206820b81098107910681058104910481093108310b2109210821032109100810021000812081302020203 [] [(15, 2, 0), (2, 16, 0)] [] (.LM 74 0x26101304111302110008080026040434091332050034080032041a2009190805003210002008190e1110280900321c00341000280807386504386501044d1c081d1c3e111a0211141e09023a05003a08003e74003e7000407c00428000448700468800324c00283c002608000804002a5300244e001a3e00488c002c54002444001a2c001620001014000e10003404004a93003c7700367200306a002e5b001c4600141f000816003864003660003440002840001c30001824001218003e10004a0c000c0c000a0c003808002e08003c04003a04000804003000001400 4) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R1_pos3 : ckA 10 16 0 7 1 8 0x82113211920182012101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 13 0x70809000e08000808070a09040a09000e14000c1e000e10000a10000c0c000a08000a04000600 2 7) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R1_pos1 : ckA 11 528 0 7 1 9 0x82113211a201920182012101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 14 0x80809001008000808080a09040a09001014000e22000c17001010000a10000e0c000a08000c04000600 2 8) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R1_pos2 : ckA 11 272 0 7 1 8 0x92113211a20192012101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 13 0x70809000e08000808070a09040a09000e14000c1e000e10000a10000c0c000a08000a04000600 2 7) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R1_pos0 : ckA 12 1296 0 7 1 9 0x92113211b201a20192012101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 14 0x80809001008000808080a09040a09001014000e22000c17001010000a10000e0c000a08000c04000600 2 8) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R2_pos3 : ckA 10 256 0 7 1 21 0x571147119620762056204620632092106210521042103210610051004100310021000612061302020203 [] [(19, 3, 30), (3, 20, 30)] [] (.LM 32 0x14180a16190b0e190a0a190a121500161c0012140b181d0c101d090815001820001c30001e3800203f00224000182c001628001424001210002447001a33001a2f001a2b001a2700101c000e18000c14000a1000100c002408000804001a00 6) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R2_pos1 : ckA 11 544 0 8 1 66 0xa8119811a711871168116711581148114711a31183117311a211821172113211a301830173016301a2019201720162013201a10171012101a720872068206720582057204820472083207320681067104810471083107310a210821072106210421032107300630043007200620032008100710061004100310021000712071302020203 [] [(58, 3, 33), (3, 59, 33)] [(2, 26, 0, 2, 24, 0)] (.R 629 0x37aed2106ed2006ed1e06ed1d06ed1c06ed077ae92868e90706e90570e5016ce52106e51d06e53974e13906e12868dd286ad10370c53a6cbd3756bd0556bd0456bd3a6cb93754b90454b9306ead056ead286aad3768ad3568ad3766ad1e04ad3768a93766a93456a93356a90456a93a02a13702a13402a13a689d34569d10569d04569d01049d28349137029134029128029128348d34028d28028d3402893b3a85393a853b38812a44793b1e793b18753918753b16713408713402712348691c44693b10651c3c611b34613b1061060e611e38593b10593b10511d284d3b104d39104d34084d01084d1c26491d28451d26451c26451c26412b08411e383d3b063d3a063d37063d1e1e391e16391c16391014351008351d28313b06313a06313906313406311d06310706310406310106311e382d1e262d1c262d1c182d10142d1e102d1c102d3b062d1d28211b28211928211826210b2621180e213b062139062134062118261d12261d13101d1610191610151310152b08151008153906150f06150c0615036e112b68111c26111320111120111310113702113402112f02112e02112b02112a02113d800d077e0d3b7a0d3d760d3a760d39760d37760d34760d38740d37740d34740d30740d05740d31700d1b280d0f180d0b180d14100d1e48091a48090374053a6e05396e05366e053a68053968053768053668053458050258052348052148051d48050a20050608050058080068b00068ac0068a0001e0c00180c00160c006804001804001604006ed0006ecc002c3c00263800283000263000262c002c2000282000262000261c007014006e14006e1000700c006e0c00280c006e04006ee2007aec007ae80076e80076e40074e00076dc0074dc0074d80076d00074d0003858003a50003a4c00384c00383c003a30003830007618007414007aef007aeb007cf4004480004478003e74004470003c70004868003668004264004060003c58003044003040002c40003c3c007e1c007a1c001e10007e0c007a0c000a0c00080c001404000a04000804007cfe00468700448300467f00447b00306a0080f80080f4007cf0007af00074e00072e00070d4006ad0006ecc0068b00060ac0056a8006aa000689000509000688c00508c00488c00688800488800488400567800487800487400687000486c005068005060004060005058003c58003058003c4c00384c00304c002c4c00284c002648003044002844002644002444004e40003640003040002c40002640002440002240003c3c002638002034003830002830001e3000262c00202c00182c002028007220006820003020002c20002820002620001820001620007e1c00261c00181c00101c007414007214007014006e14005e14002214002014006e10006810005e10005c1000561000541000201000680c00100c000e0c000c0c000a0c005808006804005604005404005004004e040048040020040083030072f20064d60064d20064ce005ab30052ae0052aa004ca2004c9e004a9300326e002a53002a4f002a4b002a47002a4300143200142e00082200081e0080f80080f4007cf4007cf0007af0007aec007ae80076e80076e40074e40074e00072e00076dc0074dc0072dc0074d80072d8006ed80070d40076d00074d00072d0006ed0006cd0006ad0006ecc006ccc0070c40074c0006ec00062c0006ebc006cbc006eb8006cb8005eb80068b0006aac0068ac0066ac0060ac005eac0068a80066a8005ca80056a80074a0006ea0006aa00068a00056a0005e9c00569c00649800529800689000509000688c00508c00488c006888005488004888004688004884004480004280005678005478004878004478004078004874004274003e74006870004470004070003c70005c6c00546c00486c005068004668004468003868003668004264005060004060003c6000386000366000346000325c005058003c58003858003058003a50003650003250002e50003c4c00384c00304c002c4c00284c002648003044002c44002844002644002444004e40003640003040002c40002640002440002240003c3c00383c002c3c003838002638001e38002034003830002830002630001e3000262c00202c001c2c00182c002028001a28001828001628002824007620007220006820003c20003820003020002c20002620001820001620007e1c007a1c00741c00241c00181c00101c007618002218001018000e18007414007214007014006e14005e14002014001e14001814001414001014000e14000c14006e10006810005e10005c10005610005410003c10003810001e10001c10001a10001810001610001410001010000c10000a1000820c00800c007e0c007a0c00760c00740c00720c00700c006e0c00680c00420c00400c003c0c003a0c00380c00360c00280c001e0c00180c00160c00120c00100c000e0c000c0c000a0c00080c005808005608004e08004a08004808003c08007404007204007004006e04006c04006a04006804006204005e04005c04005a04005804005604005404005004004e04004804004604004404004204004004003c04003a04003804000a04000804000604000404004c00002a00 2 26 0 2 24 0 (.L 341 0x3a40613a366100748000749c00748000746c0074602076e91b6ee93a1e9d3b42813b3c813b30813b0c813a5c6d2e066d3b2c613a0e613b0c613a0a612030191822191820151b6e0d2e360d1b160d007684007678006e6c005c6c00765800304400304000743c004e3c00362c00741c005c0c2172ed1b54dd035eb91b1cb90f569d3a44813b0c792e166d3b0c59180a451808451808413a0a3d1b68393438392e1e393416391b16391b682d34382d1b202d2e1c2d3a181d1838191e2c19162219183c15183c112f1e0d00748800728400687000546c002c44005e3c005c3c00563c005c3800743000202c003818003c14003014001e14003c102268e91b68e92246e92042e92174e51b68dd1c76d11b54b91b68a93a5e9d3a488d3434893a48853b3a853b32853b38813b30813b38793b2c793434713426713416713b28653b26613b2659160a452f3c3d2e3c3d2b3c3d2f083d2b083d27083d2e3c392e08393a02311b682d1b102d10022d1b68211c24193b06191e38151838151638150f38151620151e2c111e1c112702111b680d06620d31600d310c0d0074bc007490005e78005c7800567800767400767000686c00686800765000764c00684c002c4000682c005c2c006218002418003c14003814002c10001e10001c1000600c005e0c005c0c004e04001804001604246ee92468e91b68e92468dd1b68dd0304c13a6ebd1e56bd1e54b91e56a93a02913a028d3a0289393a853a02853a02812b30792b2c792f02793926753b0c753902753b0c713408713a486d37486d34486d3448692b30593b0c5134104d3b0c4d34084d34024d160c4516084134102d34082d2e082d1d26193122191d22191c22191422191322191222193102191c24151c08153a02151e02151c02152f6e112e6e111638110f38110e38111c1611131611110a112f6e0d2e6e0d3056091d26050c26050b26053a0a05390a052f0a05130a050c0a05060a05270805006244001e380062040060c6001a3e001a3a0062c0006ebc006eb80060ac007490006e9000689000566000724c003a4c001a28006820002218005e14002614002414002214001414004e10003810001610000608003804002604000a042450e92450dd2246d13756bd0556bd3754b9306ead1850ad1650ad3a68a13768a12b68a134509134349134508d28488d34348d01087134346d3450692b04611d104d390a4d056e3d1e383901083101082d341821120e19110a191c2015132015122015112015120e152768111c26110c26110b26112720110302090c68050520050c14050b1405130805001c10006eac006ea80068a000689c005090004668004e40006e3c003c38003838002034006830001c2c003a2000162000301c00241c00181c005614002014005e10005c10002610003008001404000604 24 58)) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R2_pos2 : ckA 11 528 0 8 1 60 0xa811981187116811671158114811471183117311a21182117211321173016301a2019201720162013201a1012101a72087206820672048204720832073204320681067104810471083107310a210821072106210421032107300630043007200620032008100710061005100310021000712071302020203 [] [(54, 3, 33), (3, 56, 33)] [(2, 26, 0, 2, 24, 0)] (.R 393 0x670d92662c13352b50552b50452b53350b10450b10566a52662a53360a53160a5335ea51f04a53360a1335ea13052a12f52a10452a130029926348d30028d26028d28427d3008753002751c46691d42692d04692904691f3a5930084d01084d1d26491d26411f1e391f16391d16391014351008353606313006311f3a2d1f262d1d262d1a262d12262d1d182d10142d1f102d1d102d1b28210b262130062112261d13101d1310191310152908151008152960111d26111320111310113302113002112d02112c021129021128021133700d30700d336c0d306c0d0f180d0b180d1f46091a46093360053054050a20050060a80060a4006098001e0c00180c00160c0060040016040066c00066bc002c3c00263800263000262c00282000262000261c00661400661000660c0066040070d80070cc006ccc006acc0070c0006cc0003a58003c50003a4c003a3c003a300070180070db0070d70072e000427c004078004274003e74004668003868003668003e58003440003e3c001e1000700c001404000a0400080400448300427f00306a0074e40072dc0070dc0062c00066bc0060a80052a000629800608c004c8c00468800468400527c00467c00607400466c004c68004c60004c58003e58003458003058003e4c003a4c00344c002c4c002648003640003440002640002440002240003e3c002638002034003a30001e3000262c00202c00182c00202800602000282000262000182000162000261c00101c007018002418001618001018000e18006614005a14002214002014006610006010005a1000581000521000501000201000600c00100c006004005204005004004c040046040020040076eb0068de005cc6005cc2005cbe0056ab004ea6004ea2004a9a00488f00326e002a53002a4f002a4b002a47002a4300143200142e00082200081e00081a0074e40072e00072dc0070dc0070d80070cc006ccc006acc0068c80070c0006cc00066c00062c00066bc0064bc0066b40066b0005ab00060a80062a40060a4005ea4005aa40060a0005ea00058a00052a0006298006098005298005c94004e9400608c004c8c00468800508400468400527c00507c00467c00427c004078006074004274003e7400467000586c00506c00466c005868005068004c68004268003a68003868003668004c60003e6000325c004c58003e58003a58003458003058003c50003650002e50003e4c003a4c00344c002c4c002648003844003640003440002640002440002240003e3c003a3c002c3c003a38002638001e38002034003a30002630001e3000262c00242c00202c001c2c00182c002028001a28001628002824006020003e20003a2000262000182000162000241c00101c007018006c18001618001018000e18006614005a14002014001c14001414001014000e14006610006010005a10005810005210005010003e10003a10003810001e10001c10001a10001610001410001010000a1000760c00700c006c0c00660c00600c001e0c00180c00160c00120c00100c005a08005208004808004608003e08006604006204006004005a04005804005604005404005204005004004c04004604003e04003a04003804000a04000804004a00002a00 2 26 0 2 24 0 (.L 209 0x36582d2c362d2c342d36182d2c062d2c360d1b160d006cb000586c005868006c3000582c00362c00342c00580c2c06d91a5ab1035ab11b1cb11a1cb12c166d2d2c692d16692c16692d1e591b60391a6039303a392c1e393016391b16391a16391a0a391a0839360c311b602d1a602d303a2d1b202d1a202d2d1c2d2c1c2d0c26190e08150e3e111a38112d1e0d006074005a58005a3c00583c005a3800583800202c002618003414001c14003e100038101b50b11b60a13034753026753016752d3e592d08592d3e3d2c3e3d2d083d2d3e392c3e392d08392c08391b602d1b102d10022d1b60211316190e3a151a38151f2c111f1c111c0a11005a7c00587c00606c00606800604c006c2c00602c00582c001618003a14003814002c10001e10001c10005a0c00580c0016041f52b51a52b53666b11f50b11a50b11f52a11a52a129307d292c7d2d027d30087530466d30466929305930104d30084d30024d30102d360c2d30082d2d082d2c082d1324190b24191d24151c22151d08151d02151c02152d66112c6611163a110f3a110e3a111d16111316112d660d2c660d0b26052d0a05130a05001e38001a3e001a3a0066b40066b000608c005268005260001a28006020002418005a14002614002414002214001414003a10001610003a04002604000a043352b50552b53350b11a4ca5184ca5164ca5296099304c8d30348d01087530346d304c692904611f3a3901082d301821120e191d2015132015122015112015120e151d26110b26110520050b1405130805001c100066a40066a0006098004c8c003868003e38003a38002034006030001c2c00162000241c005214002014005a10005810002610003008001404 11 54)) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_R2_pos0 : ckA 12 1104 0 9 1 77 0xb911a911b81198117911781169115911581149114811b31193118311b211921182113211a301930183017301b201a201820172013201b10181012101b820a820982079207820492048209320832073204320b810a81098107910781059105810491048109310831073104310b210a210921082107210421032108300730043009200820072003200910081007100310021000812081302020203 [] [(69, 3, 36), (3, 70, 36)] [(2, 31, 0, 2, 27, 0)] (.R 1006 0x4a91190791190391194a0719069115317b150607154a8f11068f114a071126071106071106910d317b0d06070d068f09078909058309047f09017f09060709428705038705317b01060701317cf54a06f50606f5477ee1447ee1437ee14068e11068e10568e10468e1437edd4066dd0466dd037ad51002d53a80d13980d10580d1317cd1407ad13e7ad14778d14478d14278d14078d12804d11002d13980cd407acd4078cd3d68cd3c68cd0468cd4502c54302c54002c53d02c5437ac13d68c11068c10468c10104c12a56b52852b54404b54004b54002b5313eb14002b13d02b13102b12d58ad313ead3d02ad3102ad3d02a92d58a5313ea53d02a53102a53354a13d02a14414993d08993408993d02994002914446891042894410892d58812a3e81263e81262681460e81440e814404813804813404812b587d29587d25587d24587d28547d26547d25547d440e7d44047d38047d34047d460e79203e75460e7526506d25506d203e6d460e6d440e6d284c65203e65460e65440e65283261262461440e6140225d460e51440e51010851254c4d203e4d460e4d3d084d34084d01084d2626494012454008453d0845262641410841350841340841284c3d05163d45063d44063d43063d40063d281e392814392614391012391008394706394606394406391012351008352016314a0e314c06314a063145063144063105862d20282d1f142d4a0e2d4a062d45062d44062d43062d40062d3d062d06062d04062d01062d284c29254c292826292626292526291f26292616291416291012294a0e29280e29260e294c06294a06294706294606294406293d0225222a21222821220e2144062148941d22401d22281d20281d1e281d0c281d22261d20261d1f261d1d261d1b261d18261d0a261d22201d1f0c1d1d0c1d1b0c1d180c1d48061d46061d44061d42061d3d061d0c061d01061d2026191f26191d26191b2619192619182619122619102619190e19140e19130e19100819190e15130e153408151008154280113f8011038011347a11262611142011132011112011140e11130e114202114002113f02113d021138021137021135021134021133021148960d06940d46900d488c0d478c0d458c0d448c0d438c0d428c0d408c0d3d8c0d438a0d408a0d3d8a0d358a0d222a0d20280d1f260d0f160d0e160d0a160d0e140d2d100d15100d140e0d130e0d10020d4478094278094078092858092058091f5809038a054580054380054280053f8005457a05437a05427a05407a053f7a053d6a05026a052b58052958050920050e0805070805006a08007ad4007ad0007ac4001e0c00180c00160c00140c007a04001e040016040014040080f40080f00080e800323c00263800983000283000942c00282c00262c009428008e2800262800282000321c00281c00261c00801800261800821400801400801000820c00800c00280c00260c008004008106009118009114008d14008d1000910c008d0c008b0c008d08008704008d00008b000087000086fc008cf4008af40086f4004c64004e50004c4c004c3c004c2c00861400911b00911700910f00952000932000951c0095180095100094f40056a40054a000529c00549800509800549400509400888c005a8000448000587c004a7c00487c00407c005064004240003e4000364000324000503c00941c00901c009418009018001e1000940c00900c000a0c00080c001204000a0400080400932a0056a70054a300428e00367e00367600972400972000952000951c00931c00911c0087040085040082f80094f4007cf40080f0007ad40072d40074d00072d0006ad00072cc006acc0068cc007cc4006ab4007ab00062b0005ab0007aac0062ac0058ac007aa80058a8007aa40062a40058a4007aa00068a00058a0007a9800689800689400468800628400448400588000428000627c00626c00546c003a6c006264005064003e64003a6400366400626000625c00445400504c004c4c004a4c00444c003e4c003a4c00364c00324c00304c004048002648008240006040004440004240004040003e4000364000324000284000264000244000224000503c002638002038002034004c2c003e2c00282c001e2c00182c002828002628002028001e28001828001628008024002224002024008820005a20002a2000881c00841c007a1c00581c003e1c003a1c00361c00321c00301c00281c00261c00201c00161c00141c009418008e18007a18002618002018001618000e18008614008414008214008014007014002214002014008410008210008010007e10007a10007010006e10006a10006810006610002010007a0c00200c000e0c000c0c000a0c006a08007a04006804006604006204006004005a0400580400200400992f00851e0085120076fa0076f60076f2006cd70064d20064ce005ec6005ec2005cb7005cb300388200387a002c57002c53002c4f002c4b002c47002c4300123200122e00122a00082200081e00081a00992800972400972000952000932000951c00931c00911c009518009118008f18009114008d14009910009510008f10008d10008b1000910c008d0c008b0c008f08008d08008908008708008704008504008d00008b00008700008500008efc0088fc0086fc0084fc0080fc0082f80094f4008cf4008af40086f40084f40080f4007ef4007cf4008ef00088f00084f00080f0007ef00080e80080e40074e4008ee00088e00080e0007ee00080dc007edc0070dc008ad4007ad40074d40072d4008ed00088d00084d0007cd0007ad00078d00074d00072d00070d0006ad0007acc0078cc0072cc006ecc006acc0068cc008ac40086c40080c4007cc4007ac40068c40070c00068c00076bc0064bc0088b4007ab40070b4006ab4007ab00062b0005ab0007aac0062ac005aac0058ac007aa80066a8005aa80058a80056a8007aa40062a4005aa40058a40056a4007aa00068a00066a0005aa00058a00054a00052a000529c007a98006898005498005098006894005894005494005094004c94008a90005a9000589000888c008888007088005a88004688006884006284004484006e80006680005880005480004c80004480004280006e7c00667c00627c00567c00547c00527c00507c004c7c004a7c00487c00407c004078004074003e74003c7400626c00546c00506c004c6c004a6c00406c003e6c003a6c003868006264005064004c64004064003e64003a64003664006260004c6000326000625c00485c00325c004454004e50004450004050003c5000345000504c004c4c004a4c00444c00404c003e4c003a4c00364c00324c00304c00284c004848004048003048002648004844002e44008240007040006040004440004240004040003e4000364000324000284000264000244000224000503c004c3c00323c008e38004c38004a38003238003038002638002038001e3800203400983000403000283000942c004c2c003e2c00282c00262c001e2c001c2c00182c009428008e28004a28002828002628002028001e28001c28001828001628008024002224002024001c24001a2400162400142400882000282000182000941c00901c008c1c00881c00841c007a1c00501c004c1c003e1c003a1c00361c00321c00301c00261c00201c00161c00141c00101c009418009018008e18008a18008818008618008418008018007a18003018002418002018001c18001618001418000e18008614008414008214008014007014002014001e14001c14001614001214000e14000c14008410008210008010007e10007a10007010006e10006a10006810006610005010004c10004810001e10001c10001a10001610001410001210000e10000c10000a1000980c00960c00940c00900c008e0c008c0c008a0c00880c00860c00840c00820c00800c007a0c004c0c00400c003e0c00280c00260c00200c001e0c001c0c00180c00160c00140c00100c000e0c000c0c000a0c00080c008808008408007808007008006a08006808006008005c08005a08005808005008004608009404008a04008604008404008204008004007e04007c04007a04007004006e04006c04006a04006804006604006204006004005a04005804005604005404005204005004004c04004804000a04000804000604000404005e00002c00 2 31 0 2 27 0 (.L 894 0x468a75464075463c75463675463275461c65468839444439008888008c80008c78008a74004074008c6c008c64008c381b89191989191e41191b4119228b11441489440689468881450c75200c75445a6d2d546d20546d44406d443e6d443065461c65441c65445a61441c61468839444039449829208a19228a0d22860d22800d44180d0099100088b4008a8800868800808800888000887c008a7400886c005a6c00546c00406c004438004038008830008a18008a08227b151d3f151d3d150217152d8b11208b111f8b111b8b111b85114c1911227b0d227b014544b54440b5440cb5457089437089407089441c8946068144068145407d44167d440e7d4540794628794626752d866d2a866d20866d207a6d3d506d2d506d45406d3d326d46266d2d0c6d200c6d3d506546266546284d227a393d5039222039202039200c39448a314470314540313814311f402d1f0e2d20062d3844291f401d200c1d2d8619208619451619208a0d20860d227a0d0b6809451e090b1e090086a80086c0008ab40086b4007aa0005aa0007a88007088008a8000868000866c00846c005a60008c50004438002038008a30007030004030008a2c00682c001e081489192081151f81152d71150671151e411520810d2d710d226af5206af5431ec14540b54340b53d30a12d30a1354289441e89381e89441489381489380689456e81436e8144328146148144148146068144068137068140407d44147d44067d430c6d420c6d430a6d42086d441c653d80612d8061441c613d1c61221c3d38063d448e39227a39207a39100239389431451431381431201431380631344c2d45142d34142d20142d1f142d389429448e29456e29344a29384029374029344029383e29373e293806293706291f401d200c1d208019385a193840194428191b20151b201120800d38400d37400d20140d1f140d0f02090e7a050094e0008ae0008adc0070b4006898006894006a84008080007080006e80006a8000707c006e7c008864007a64004064008860008060005a6000885000364000883c00863c00603c00443c008e38008838007a3800403800882c008e28008828007028006e28004428004028003e28008618008418007018005a1800841000700c006e0c001e08001e040e711d0a711d0e691d2d81152d7b15227b153707151985111885112d71111f71111b71111971111871111471110f71110e71110b71110a71111969111869110f69110e6911204d111f4d112d810d2d7b0d2a7b0d227b0d2d7b01227b012067012d80e12d1ee14a06e14506e11f70dd0370dd201cdd1f1cdd2168d52066d50f68c13840b5440eb5440cb5380cb53d1ea1207a991f7a99342699341c993414991f0a99341c95341495455a89435a89405a893d5a890f5a890a5a8944068938328138148137148138327d38147d37147d42326d38326d207a653d4c653d26652026653d1e65381e653d0265423261400c612d0c61420a61381651207a4d3d4c4d34404d34144d1b08413d803d2d803d3d1c3d2d1c3d3d143d430a3d2d063d2d7a39207a391f7a393d4c39381e39371e39341e393d14392014391f14392d0c391f0a391f0839100839201431381e2d341e2d20142d1f142d2d7a29207a291f7a293d4c292220292020291f2029381c29371c29341c292d0c292d0c1d2d80192d7a19207a192d58192d48192c4819423219422819242419381c19431619181c150e08154250111b50110e50111f48112d800d381e0d2d0e0d0f68090f80050e50050f3205008ab40086b40080b4007ab40086a8007aa8008898007a98006884006880006680004c8000846400706400686400706000686000845000404c00484800803c00703c006e3c00683c007038006e3800683800862c002028005a1c008018007a18005a18005818003e14001e14001c1400501000481000440c0050040032042d7b15207b151f7b152685112671112069112d7b0d2a7b0d207b0d2a570d2d7b01207b011f7b012d6af52068e14a16e12066dd2d74d5217ad1207ad1207acd4370c13d40b50a40b50740b5060eb54358ad3d3ea93d3ea13d08a10108a14250993850993d3e993d26993816993d1499420299262681460e81440e814250653850653450653d3e65420a65380865425061385061345061400861380861420251207a4d200e4d240a4938503d37503d34503d40083d3d083d38083d34083d30083d3850393750393450393d083938083937083934083943022d207a292d4029200e29100229207a1d1f7a1d2d581d2c7a193828194016193816193d14192c0e190f4c150e4c151f4815192015283211281c11181c11240a11300211207a0d1f7a0d22200d0b0209284c05261405141405260a051908050f08050e08050086e00074b40086b00084a00070a0006ea00068a0007a84007a80007a7c007050007a4c00324000802c00702c007a28006e2800581c004c14004814003210001e10001c1000700c006e0c00200c006004001604001404207b151f7b151f69111b69112c810d2c7b0d207b0d2869091b69092c7b01207b011f7b014580e14380e12868e11f68e11b68e14a06e10606e14a02e14580dd2866dd1f66dd3572d12536d11832d12526d13572cd2868cd1f68cd3a04b53504b54302b14302ad4302a93436a13432a14202a13802a13436993426993d0899380899340899343e953d40854558814358814058813d58813d587d40487d34366538085134364d3d0e4d3d084d34084d3d024d19084140082d38082d34082d3d0e293d08293808293708293408292c7a1d3d94193d0219262415242215260815430215420215260215240215388011378011194c110f4c110e4c1126141114141113141138800d37800d106a0d3572093a6809396809194c050f4c050e4c052626050b26050a2605062605430a05420a05380a05190a05130a050f0a050b0a05300805001e38001a3e001a3a0094f40074e40080e00080dc0072d40074d00072d00072cc008ab00086b00080b0007ab000809000687c00686c009830001a24007a1c004018002818007014002614002414002214001214006010004c10001610001410006a0c009404004c04002804002604000a042c63152c630d2c63012a56f52852f54a0ef54068e10568e10620e14066dd3a80d13980d11f62d11b62d11962d11862d13980cd457ac5437ac5407ac5347ac53d62b13d3eb13d62ad3158ad3d3ead3d62a53158a53d3ea5382099420a99010899402e914410893d62853d3e813d627d29567d45487d42046d38046d34046d3d2e653d625d40225d3d225d3d124505803d44163d284c39254c394714394614394414394c943144943144942d01082d4c94294794294694294494290108293d02253d161d202619142619202419102419382019201619141619420e19262015132015122015112015120c15307a112626110b26110a261130201110820d22100d100a0d35020d0b7a050520050b12050a12054a0e05140805130805001c10001c040095180095100080d00080cc007ac4007ac00062b0005a8000567c00527c004a7c00487c004c60008044008240007040006a4000604000803c005038004c3800203800203400943000942c007a2c009428004a28001c28007a2400442000141c003a18003618003218003018002618002418002018001618006814002014007010006e10002810002610003608001204000e04000604 29 70)) = true := by decide +kernel
private theorem cert_L0_R2_pm1012_BASE : ckA 10 272 0 7 1 71 0x97118711961176115711561147114611931173116311921172116211321193018301730163015301920182016201520132019101210187209620862076205720562047204620832073206320432076105710561047104610731063109210821072106210521042103210630053004300820072006200520032007100610051004100310021000612061302020203 [] [] [(2, 29, 0, 2, 27, 0), (3, 50, 0, 3, 49, 0), (3, 66, 30, 3, 64, 30)] (.R 738 0x385012d75012b75012d74f52b74f52d76e94178d14078d13d60d10560d10460d14078cd3d5ecd045ecd3e76c9367ac1357ac1057ac12d76c13d74c13b74c14172c13d72c10308c12404c1357abd3d74bd3d72bd3a60bd3960bd0460bd4002b53d02b53a02b53d04a53d02a52d3aa13d02a13a02a12d02a12f4c913050892b50892d24853008852d02852b5279295079213a79212a79441079300479275075205075214c7534047530047521486d244265204265283a65222a652b5259293c592b12592912594110593008591e3a55222c55300855010855222c51222a51212a51212a4d212a49244245283a451d324528184525184522184512084524224124164122164121164112143d12083d2b1839151839234435232e352b18354410354110354406352b06350706352b5231284431254431293c31252c31222c311f2c311e2c314410314406312b063129063125063122063107063124422d222c2d242a2d212a2d1d2a2d142a2d22182d21182d16182d12142d44102d24102d21102d44062d2b5225172c25171025428821418821274421254421222c211e2c21172c210d2c21172a210b2a214206214106210d0621142a1d16101d15101d191019191015151015300815120815307411212a111624111524111424111510113d02113a02113402113302113002112f02112d0211220211428a0d3a8a0d07880d32760d2b520d1f2c0d1e2c0d0e1a0d11180d0e180d0b180d29120d17120d16100d15100d3d72092450091e50091d5009407a054074053d74053a62052250050a24050e08050608050074c40074c00074b40074ac00220c001a0c00180c00160c007404002204001804001604007ae8007ae4007ad8003244002a40002a38002c34008830002c30002a3000882c002a2c002c24003220002c20002a20002a1c007c14007a14007a10007c0c002c0c002a0c007a04007afa0085000080f40080f00080e8004264004458004454004254004244004434004430004230008014008503008908008708008904004c90004a88004c84004884005278005074004074003c74004a64004864003a58003a50003e48003a48003248004a4400484400882000842000881c00841c00221000880c00840c000a0c00080c001404000a04000804008712004e97004c93003676008b0c008b08008908008904008704008504007cec008ae80076e8007ae40074c4006ac4006cc0006ac00062c0006abc0060bc0076b40062a40074a0005aa00056a00052a000509c005098006090005090005088006084005a84005084005a7c005078003e78005a74005a6c005a64004864003a6400366400465c003a58005a54004854004254003a54003254002c54003a50002c50002a50002a4c00284c005a48003e48003c48003a48003248002c48002a48002848002648004844003a44002444002a4000243c002e34001c34005030004230002c30002230001c30001a30002c2c002a2c00242c00222c001c2c00182c002428005224002e24008220003220002c20002a20001a2000182000162000881c002a1c001a1c00181c00101c008014007c14007a14006e14006814002614002414007a10007410006810006610006010005e1000241000760c00740c00100c000e0c000a0c006208007404006004005e04005a04005204005004002404008d17007f060070ee0070ea0070e60064c7005cc2005cbe0058b60054a70054a300387a00305f00305b00305700305300304f00304b00143a00143600143200142e00082600082200081e008b0c008b080089080087080089040087040085040085000080f40082f00080f0007ef0007cec008ae80080e8007ae80076e80082e4007ae40078e4007ad8006ed8007ad4006cd40082d0007ad00078d0007acc0078cc0068cc007cc80076c80074c4006ec4006cc4006ac40082c00076c00074c00072c0006cc0006ac00068c00062c00074bc0072bc006abc0066bc0060bc0080b4007ab40076b40074b40064b40060b40070b0005cb00080ac007aac0074ac006aac0074a40068a40062a40056a40074a00060a0005aa00056a00052a000509c005e98005098005094006090005e90005090004c9000568c006088005688005088004e88004a88004688006284006084005a84005084004c84004884005680005080004e8000428000687c00607c005a7c00507c006678005e78005078004e78004278003e78006674005e74005a74004e74004c74004274004074003c74005a6c00486c00426c003868005a64004864004464004264004064003a6400366400465c004a58004458003e58003c58003a58003458002e58005a54004854004254003c54003a54003654003254002e54002c54004050003a50002c50002a5000404c00324c002a4c00284c005a48003e48003c48003a48003248002c48002a48002848002648004844004444004244003a44003244002444004440004240002a4000224000243c005638002e38002a38004434002e34002c34001c34008830004230002c30002a30002230001c30001a3000882c002c2c002a2c00282c00242c00222c00202c001c2c00182c002428001e28001c28001828001628002c24001a24008820008420008220004820004220003220002a20001a2000182000162000122000881c00841c00281c001a1c00181c00161c00101c004018002618001018000e18008014007c14007a14006e14006814002414002214001414001014000e14000c14007a10007410006810006610006010005e10004810004410004210004010002210002010001e10001c10001810001610001410001010000e10000c10000a10008c0c008a0c00880c00840c00820c00800c007c0c00760c00740c004a0c00440c003e0c003c0c002c0c002a0c00220c001a0c00180c00160c00120c00100c000e0c000a0c00080c007208006808006208006008005408005208005008004808008004007c04007a04007604007404006e04006804006604006404006204006004005e04005a04005204005004004804004404004204004004000a04000804000604005800003000 2 29 0 2 27 0 (.R 377 0x80a4007aa40074a400508400607c006078005e78006864006e50004050003a5000324c00684400604400664000604000743800242c00421800401800221400481000401000640c0048040032042975011f75011e75012974f51f74f51e74f52962e91f60d14418d11e5ecd296cc51f74c11e74c11e74bd3a3ca5010891285a85310285284a65344865284465254465340865370c51370a51200a511d0a51310251190a4d3448453048453a08453408453008453348413048413308413008413a023931023140022d31022d12022d310221212819200a191942151142151d4015192415243211242011200a11327c0d322a0d40020d32020d31020d244205211605081605031605210a051908051108050088cc007cc8006ca4006890006690006090005a8400747c007478004a64004464006858006454006e5000324800444000843400683000662c006e18002818006e1400421400401400321000221000201000680c00620c007c04002804001c040018040016040006041f75011e75011f74f51e74f50308e92460d11d60d14408d10308d1245ecd1d5ecd4408cd3e02c9376cc50360c5316ac12460bd1d60bd3604a53104a5303691303291340291302a89300889303685302a853008852d0885310285403c7d3d3c7d3a3c7d4050793d50793a5079303665252a65222a65303a59420e59340859325a55254455303655300855320255222a51370251190c4d190849221641420e3534083130083127442d33082d30082d310221372619212619142619370219212815202615210815400215370215210215200215347a11337a1119421111421110421144161122161121161116161115161144061122021104160d316a09366009356009194205114205222a05212a050e2a050c2a050b2a05082a05032a05400a053e0a05340a05190a05150a05140a05060a05030a05140805006e4c002240006e04006ade001e46001e42006ed8006cd4007ad0007acc006ac4006cc0006ac0006abc0080a0007aa00074a0005a8400607400606c005a54004a5400445400442c001e28002c1c001a1c002618006814002a14002814002614001414004210002810001810001610001c0c004204002a04000a04285b01285af53d60d10560d13d5ecd367ac1357ac11d5ac11b5ac1195ac1357abd4074b53d74b53074b53a5aa13a3aa12d08850108853a5a7d2b52793a3a793a5a7530046d420e592510552210552d08552d0255010851284a452844452544452442412b1a390108394188352b4635441035411035010831273a2d27102d22102d01082d0d881d162a1d16181d0d181d140e19130a19212415152415142415132415140e15212a110e2a110c2a110b2a11140e110e2e0d17120d0524050e14050c14050b1405150805002010007ac0007abc0074b4005aa0005278004e74004074006058004a4400444400244400484000424000243c00883400823400463400883000882c00202c002e24004e20004a20004420001a20001620002a1c00281c00181c006014002414006810006610005a10002a1000600c003608001404 3 50 0 3 49 0 (.R 191 0x804400803800840c03850140744540563940163940562d421a0d00744400563800843400562c3a6245403e452b16394282354210352b6a2d2b282d403c0d0080ac00807c008078005650006244003e44008234006a2c0084200d61054052ad40687d4066792b0e511f50452832451f244531204531164531424131164140662d35622d2b442d31422d353c2d333c2d2b3c2d2b0e2d422c210080a400568800628400687c00667800506400845800244400603400622c003c2c00561c003c0c1683091f7b011e7b012969011f7ad11e7acd2b2c8931188534187d34067d3388793318793306792840653a02453102451202452b1839304435301835348831304231303e312b2c313406313306311e4e2d333a2d1e3a2d27282d31102d33062d2b2c1d1e880d1f740d1e740d1e3a0d1d160d0088d00088cc0068a4006088006084007a7c008878007a78006674004064008258005658004e50006830006630006230003e3000662c003a2c00622000740c00680c00660c003e0c0022041669052b7b01297b012975012974f51f60f51e5ef51e5ed5297ad14406d11d68cd0c68cd0368cd4416cd3d52ad302c892b2889302089301689303c85312885302085301685215079441679343275342265200c65200865303c592b2859341859301859316e512b4051274051273a51400a451208453022413422313022311f16313106311f242d1e242d1d242d33202d30202d3106212b401d20281d1942191926191948111148113a620d1f240d34220d3a1c0d12160d11480511320500620c 3 66 30 3 64 30 (.L 3 0x40220d401c0d00800c 3 64)))) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R0_pos3 : ckA 10 256 0 7 2 36 0x971187117611571147117311921172116211920182016201520142013201910131019620762056205610461063106210930043003200610051004100310021000612061302020203 [] [(14, 2, 0), (2, 15, 0)] [] (.L 61 0x141e09002808001e08143a090f20091d0a09003a14002008000a081d0215053c091e3609101c09050209023205003208003864003a50003a04003876003c70003c6c003e78000a0400407f004280002038003c1400121400448400224000142400468b00346700244700162b00386000366000305c002e58002c54002a4c00283c00203c001c34001a3000182000101c000e18000c14000a1000460c00100c003608003008002408003404003204000804002600001600 2 20) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R0_pos1 : ckA 11 544 0 8 2 33 0xa81198118711681148118311a21182117211a201920172013201a1013101a7208720672057205710471073107210a300430032007100310021000712071302020203 [] [(12, 2, 0), (2, 13, 0)] [] (.L 57 0x131a09002608001a081334090d1c091a0a09003414001c08000a081a02150536091b30090e1809050209022c05002c0800325800344c00340400326a00366400366000386c000a04003a73003c74001c30003614000e14001e3b003e7800325400203c00182c00162800101c00141800407f002e5b00285600224300122300081a003054002848002634001c3400400c000c0c003008002a08002208002e04002c04000804002400001200 2 19) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R0_pos2 : ckA 11 528 0 8 2 33 0xa81198118711681148118311a21182117211a201920172013201a1013101a7208720672067105710471073107210a300430032007100310021000712071302020203 [] [(13, 2, 0), (2, 14, 0)] [] (.L 57 0x131c09002608001c081334090e1e091a0a09003414001e08000a081a02150536091b30090f1a09050209022c05002c0800325800344c00340400326a00366400366000386c000a04003a73003c74001e34003614000e14001836003e7800325400203c00182c00162800101c00141800407f002e5b00285600224300122300081a003054002848002638001e3800400c000c0c003008002a08002208002e04002c04000804002400001200 2 19) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R0_pos0 : ckA 12 1104 0 9 2 34 0xb911a9119811791149119311b21192118211b201a20182013201b1013101b82098207820682068105810481083108210b300430032008100310021000812081302020203 [] [(13, 2, 0), (2, 14, 0)] [] (.L 58 0x141c09002808001c081436090e1e091b0a09003614001e08000a081b02150538091c32090f1a09050209022e05002e0800345c00365000360400346e003868003864003a70000a04003c77003e78001e34003814000e1400203f00183600407c00345800224000182c00162800101c00141800428300305f002a5a00244700122300081a003258002a4c002838001e3800420c000c0c003208002c08002408003004002e04000804002600001200 2 20) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R1_pos3 : ckA 10 16 0 7 2 22 0x9711871176115711471173118211721192018201620132013101930083004300320031000612061302020203 [] [(12, 3, 0), (3, 13, 0)] [] (.L 30 0xf180d001e0c00180c0f1a0d0c020d030805001e34001c3e00203800224000080c000804002447002648000a1000284c001c2c000c1400142e000e1b002a50001e3000142400101c002a0c001608001a04001804001200001000 3 15) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R1_pos1 : ckA 11 528 0 7 2 22 0xa7118711761157114711731182117211a20192018201620132013101a3004300320031000612061302020203 [] [(11, 3, 0), (3, 12, 0)] [] (.L 30 0xf160d001e0c00160c0f180d0b020d030805001e30001c3e00203800224000080c000804002447002648000a1000284c001c28000c14002a53001a3300122a000e1b001e2c001220002a0c001408001a04001604001000000e00 3 15) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R1_pos2 : ckA 11 272 0 7 2 23 0xa71197118711761157114711731192117211a2019201620132013101a30093004300320031000612061302020203 [] [(12, 3, 0), (3, 13, 0)] [] (.L 31 0xf180d001e0c00180c0f1a0d0c020d030805001e34001c3e00203800224000080c000804002447002648000a1000284c001c2c000c14002a5300142e000e1b002c54001e3000142400101c002c0c001608001a04001804001200001000 3 15) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R1_pos0 : ckA 12 1296 0 7 2 22 0xb7118711761157114711731192117211b201a2019201620132013101b3004300320031000612061302020203 [] [(11, 3, 0), (3, 12, 0)] [] (.L 30 0xf160d001e0c00160c0f180d0b020d030805001e30001c3e00203800224000080c000804002447002648000a1000284c001c28000c14002a53001a3300122a000e1b001e2c001220002a0c001408001a04001604001000000e00 3 15) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R2_pos3 : ckA 10 256 0 7 2 25 0x5711471196207620562046206320621093006300530043006200520042003200610051004100310021000612061302020203 [] [(23, 3, 30), (3, 24, 30)] [] (.LM 51 0x2434121235121425002428002424121c2912082500243800241012143912162912221100242c002210121e2d12182d12182511121111101100222000244400243000264800121000284f002a50001e2c001c28001a24002c5700203f00203b00203700243c00182c00162800222400182400142400222000182000101c000e18000c14001210001010000a1000100c002c08000804002000 13) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R2_pos1 : ckA 11 544 0 8 2 76 0x682167214821472183217321a8119811a71187116811671158114811471183117311a211821172118301730163014301a2019201720162013201a1013101987048703870a720872068206720482047209320832073204320681067104810471083107310631082107210a30093008300730063004300a20082007200620042003200a1008100710061004100310021000712071302020203 [] [(62, 3, 33), (3, 63, 33)] [] (.L 1290 0x3f7a713d3e713d3c713f34713d08713d06713f36693f32693f54653f36651c1611007ea8007a7c007a78007e70003e70007e6c00546400382c007a1000380c2a7afd1b7afd3f0ea93d0ea93d347d3d2e7d3d34793d2e793f7c711f7271394a713d34713934711f34713d7c6d3d546d3e506d3e0a6d1f72691e7269394a693942693932691f3269392e691f2e693924693978652a78651f78653924651f725d1e725d39425d3978493c4a49394a49394249391a493942351c4a2d2a2e1d1b28153d8a113d48111c7c0d008af4007aa8007ca0007894007294007a90007284007c70004a70007c6c00546c00506c007a6800786400545c003e5c007848004a2c003614002814004810071cfd2a06fd286af92a7cf5451ef52a06f51f72f13c36953936950b36953c28953928950b28953c08953908953d2291392e852534713e0e7139786d2a786d28786d0b786d05786d39286d0b286d05286d3e0e6d3e006d2544693d22692a78652a0e653c08652a785d1f725d3d1c5d2a0e5d1f0e5d3978510b78510578512544493c08493908493f88393d88393f1a393f823525422d1b422d14422d2a7c1d2a781d1f721d3d1e1d1b42151442152434114524112524112424111924112a7c0d2a780d3d1e0d0078a8008ef0007ca8007c1400931c007cd8007ca80078a8006aa000727c00727800786c004a6800446800786400785c00725c00545c007850007250007848004a48004448007a44008a3c007a3c00923800883800823400723400422c007c1c00541c004214003410002410007c002878f92872f92872f11f72f13e78d92878d53e56a90756a93c50a90750a93c50953d42913d24913d1c85391a853c507d39507d3d307d3950793d2e793f2e713d2e713f286d3d286d3c0e6d3c006d252e69222e693f26693d26692a50653f24653c0e65280e653d1e612a445d25445d3d1c5d3c1c5d391c5d2a105d3c0e5d390e5d3f1c513d1c513c00513900513f1a4d3d1a4d2442494528492526493f1a493d1a49251a49221a493c0e492424453d1a4545863d3d863d3d7e3d497e39447e393c7e39397e39497c39417e35397e35397835254435390e351b222d21082d2a56212a50212b0e21280e210f861d2b7c1d28781d28721d3e1c1d144615212e151b22152102151a42111242113e1c010078d80078d4007cac007ca00078a00072a0007a84007e5c007a5c004a5c00445c008a50004650004a4c00484800424800364400863c007e3c007e38007c38007a38007e34007a34007834004a3400443400382c00502000781c00721c003e1c00361c00321c002e1c004614004214002e140042100034100042040078000072002b7ef92872f92872f1285ce5255ce51f5ce51e5ce53c62d93c60d52e5095051c8d391c85051c85011c853d188539088505166d0422693c1c5d391c5d051c5d3f185d3d185d25105d22105d231e51451c51231c51251c4d221c49451a49241a49221a49211a491b2e451a2e453d1645431c3d3f183d43103d4586394486393f86393d8639057839254439231e393f18393d18393e16394586354186353f86353d86352442353c2635221c353f18353d1835251035221035211a313d862d212e2d1c2e2d1b2e2d17222d431a2d211a2d0d86212840211f341d1b341d19341d3c1c1d391c1d1f1c1d1b1c1d171c1d0f1c1d2358151722151716154586113d8611212e11431a11211a110e72053c26013c1c01391c010024100078a000789400785c00783400483400263400243400223400782c0078140078100087040086fc0086f40078c40078c00072b8007eac005ca000785000784c002e4400463c008638007838007238004438008634004234007e30007a3000862c007c2c00782c002e2c004a20004420004020001e2000381c00341c001c1c005814008610002e1000920c0054040072000e9725448b0d04070d4307054482fd4382fd0782fd0382fd4306fd2b06fd2a06fd0706fd0782f90b74f90706f90006f94380f50780f50476f50474f52a6cf54306f52406f52106f50706f50782f12a6ef10706f10006f10474ed3e78e93d78e93b78e92e74e50706e50006e53e76d93d76d93c62d93e76d53c60d53c72c53c70c53c72c13c70c13962c13862c13f0cad3e0aa93c02a92e3ca13c02a13902a12e3c953c02953902952e02953d26913d1a853902853d127d3d107d3d047d2550793d10793d04791f3c713f10713d10712a4a6d284a6d2a446d28446d25446d3f126d3d126d3f106d3d106d1f3c693f10693d10693f10653d12611f3c5d3f105d3d105d3c085d39085d254451232a51211c514506513f06513d06513c065124424d25284d3f064d3d064d3c064d2528492526492426491a2649221e49211c494506493f06493d06491b28452426451a2645171c451710453d064523443d232a3d12283d45063d43063d3f063d3d063d07063d2544392342391f36392528392228391f28391b2839122639112639431039010a393c08393908394506394406394306393f06393e06393d06393c0639390639250639220639070639010639244235242635212635112435431c35221c35211c354310353c08353908354506354306354106353f06353d0635211c313f06313d063114222d211c2d43102d1b102d17102d430a2d3e0a2d3c0a2d3c082d43062d3d062d1f30251f10253f06253d06252544211f36211e2e211c2e21192e212228211f28211b28211116211e0e211c0e21190e21200c213f06213d06210f06211f341d1e341d1c341d19341d1e261d1c261d1a261d1b101d1a101d17101d39021d3f06191422150e16152c10151b10151710151406150e06152550111716110e16110d1611031611171011430a113c0a113b0a114506113d061141880d07860d3f820d497e0d417e0d3e7e0d3d7e0d3c7e0d397e0d497c0d3c7c0d397c0d057c0d1c2e0d12260d11260d491e0d001e0d491c0d131c0d121c0d111c0d0d1c0d0c1c0d0b1c0d11160d17100d0c0c0d110a0d0b0a0d040a0d39020d3d70091f50091e5009037c053e78053e72053c72053964052a50052550053e0a053c0a052a0a05070a05030a050f2a010e2801031e01031c01031401007ce8007ae80078e80076e80074e40072c80072c40074b80072b80072a000729400728400742c00721c00741000721000720c00280c00260c001e0c001c0c007204001c040072ea0078e40078e0008a5000365000344c008a3c00303c008838008638002e38003624003024003620003420002e20007810002e0c0078040036000092fc0082fc0082f8007ef8007ef40082f0007ef0007cf0007cec007ee4007ce400446c00426c00426800446000445c00425c00445000425000424c00443c004438004238007e18007c14000c0c000a0c000a040082ff0082fb0087040085040087000086fc0086f4005488004a88004a84004884005078003e78004a6c004a68004868004a50004a4c00484c00963800862000162000861c00821c007e18004018001818008614007c1400781400761400161400161000860c00820c00180c00160c00140c001c0000850e004e97004c9300387a0097280089080089040087040087000085000083000088fc0072c40062c0006ea80072a0005ca000509c00509800509400507c004868003c6800386800425c003c5c00385c00345c00325c002a5000484c003c4c00384c00284c00284800264800284400264400244400923c002a3c004238002838002638002438001e38002634001c3400223000222c002028007e24007a24007a20005820005020003c20003820003420003220002e20002820002220001e20001c20001a2000162000122000861c00801c00261c001e1c001c1c00101c00221400501000100c000e0c000c0c000a0c005004001e00001c0000140000912a008b13007b020068de0068da0068d60066cb005ec6005ec20052a3003a7e002c57002c53002c4f002c4b002c4700164200163e00163a00163600082a00082600082200081e00972800972400931c009118008b10008b0c00890c0089080089040087040085040087000085000083000092fc0088fc0086fc0082fc0092f80082f8007ef8008af40088f40086f40080f4007ef4007cf4008ef00082f0007ef0007cf0007af0007cec007aec0078ec007ce8007ae80078e80076e8007ee4007ce40078e40074e4008ce0007ae00078e00076e00078dc007ad80078d80076d80078d40076d40072c80072c40070c4006cc40072c00070c0006ac00062c00068bc0074b80072b8005eb4007cac007aa80078a8006ea8006ca80056a80072a0006aa0005ca00054a000509c005098007294005c9400549400509400588c005488005088004a88004688007284004a84004884004684005080005c7c00507c005c78004a78003e78004a70003e70003c7000546c00506c004a6c00446c00426c003e6c003a6c004868004468004268003e68003c68003868003668003664003464004460003e6000366000425c003e5c003c5c00385c00365c00345c00325c004654008a50004a50004650004450004250003e50003650002a5000484c00424c003c4c00384c00344c00284c004448004248003448003248002848002648007a44003644003444002e4400284400264400244400923c008a3c00443c00303c002a3c00283c00243c009638009238008838008638004238002e38002838002638002438002238001e38008634008234002634002434002234001c34007e30007a30002e30002230001e30001c30001a3000862c007c2c00782c002e2c00282c00222c001c2c001a2c00182c002028007e24007a24003e24003624003024001e24008620007e20007a20005820004020003c20003820003420003220002e20002820002220001e20001c20001a2000162000122000861c00821c00801c007e1c007c1c007a1c00781c00721c00321c00261c00241c001e1c001c1c001a1c00101c007e18005618004018001818001018008614007c14007814007614005814005414002814002214001c14001614001014000e14000c14008610007a10007810007610007410007210005010004a10004810004210002410002210001610001010000a1000920c008a0c00880c00860c00820c007e0c007c0c007a0c00780c00720c00560c00540c004a0c00480c00440c00420c00380c002e0c00280c00260c00240c00220c001e0c001c0c001a0c00180c00160c00140c00120c00100c000e0c000c0c000a0c00080c007a08007008006208005208005008007c04007804007404007204006604006404005c04005404005004004a04004204000a04000804000604005a00003600002c00002a00002800002600002000001e00001c00001400 28 63) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R2_pos2 : ckA 11 528 0 8 2 71 0xa8119811a711871168116711581148114711a31183117311a21182117211930183014301a201920172013201a10181013101a72097208720682067205820482047208320732043206810671057104810471083107310631082107210a30093008300730063004300a200820072006200520042003200a10081007100610051004100310021000712071302020203 [] [(64, 3, 33), (3, 66, 33)] [(2, 33, 0, 2, 30, 0), (2, 33, 0, 2, 32, 0)] (.R 582 0x407110885010785010807010007010884f10806f10006f13074e50806e50006e53c6cdd4272cd0372cd3778c93678c93c72c93c70c93c04b13042ad3c02ad3902ad30429d39029d30029d2c56892a56852756852b4e752b4a75274a7522427126386d40286d274a592420594006593c0659272c553c0655272c511d2c51272a51262a511c2a51242051400e51400649440645400645080645274a41223a41272c41252c41222c411d2c41142a414412413c08413908414406413c064139064127064125064108064126483d262a3d242a3d44203d25203d24203d44123d44063d4420392420394412394406393d8825274a251e3225252c251d2c25230c254206254006253d06251406251106252238211b38211c2a211d12211c12213902211b281d3a02152756111918111018110f1811031811191211440a113c0a11428a0d08880d40840d3c840d39840d3d800d3c800d39800d33800d142a0d12220d00220d15200d14200d0f200d0e200d0c200d12160d0c0a0d040a0d39020d33020d0578093c7009306809396609305e092756092656092256092156093a02090902090502090402090302093c72053966050266052756053d0a053c0a05090a05080a05030a05112e01102c01032201032001031601006608005e080080f4007ae80074e40072cc0072c80074c00072c00072bc0072ac00729c00722000741400721000720c002c0c002a0c00220c00200c0074040072040072ea0078e40078e0003a58003854003444008840003240003a24003824003224007810007804003a000085000084f00080f0007ef00084e40080e4004a74004870004a68004a64004864004a58004858004854004a4000484000841c000a0c000a040085030084ff0087080088f40054a000549c00509c004e94004c90005888005684004484005480004280004e74004e70004c70004e58004e54004c54008824008424008820008420004618001a18008814007a1400781400181400181000880c00840c00160c0020000087120054a300549f00529b003c86003c82008b0c008b08008704008504006ed8006ccc0072c8006ec8006cc80066b00072ac0060ac0058ac0056a80056a400569c005698005688004c70003c7000446c004864003c64003864004c54002c54002c50002a50002e44002444004840002c40002a40002840002240002a3c00203c00283800203800263400263000242c005624003824003224002c24002224002024001e24001c24008820002a2000222000202000122000841c00281c00101c005610002c1000240c00120c00100c000a0c006608005604002200002000001600008d17007d06006ade006ada0068cf0062ca005ab3005aaf003e8a00305f00305b00305700305300304f00184a00184600184200183e00183a00082e00082600082200081e008b0c008b080087080087040085040085000088f40080f40084f00080f0007ef0007cec007ae80084e40080e40078e40074e40078e00076e00078dc0078d8006ed80084cc0080cc0072cc006ecc006ccc0072c80070c8006ec8006cc8006ac40074c00072c00068c00072bc0060bc0062b80072b00066b00072ac0060ac0058ac0056a80056a40054a000729c00609c00569c00549c00509c005698005694004e94004c9000588c00568c006088005688006084005484004e84004484006080005080004e80004280006078004c78005674004e74004a74004474003e74006070004c70004a70004870004470004270003c70003a7000606c00446c003c6c00386c004a68003a68004864003c64003864004e58004a58004858004458003a58004c54004854003854002c54004850003a50003850003650002c50002a50003444002e44002c44002444008840004840003240002c40002a4000284000224000883c002a3c00283c00203c008838002838002038001e38002634003230002630002030001e30001a3000242c003428002228008824008424008024007a24004624003824003224002c24002824002224002024001e24001c24008820008420008020007820007220003620002a2000222000202000122000841c00801c00281c00101c004618001a18001218008814007a14007814007414001814001214001014000c14008810007810007210005610004e10004810002c10002810001810001210000a10008c0c008a0c00880c00840c00800c007a0c00780c00720c004e0c004a0c002c0c002a0c00220c00200c00160c00140c00120c00100c000a0c007408007208007008006808006608006408006008005e08005a08005808005608004e08004c08000808007a04007804007404007204006804006604006004005604004e04000a04000804000404005c00003a00003000002e00002c00002a00002400002200002000001600 2 33 0 2 30 0 (.R 0 0x0 2 33 0 2 32 0 (.L 257 0x1b80091b58091b440900806c00586c00446c008008004408003608023b01022d012c786d22786d40106d2c106d4028592c78212272091d5609394e091d4e09164e091b4c090078b000729c00807400567400786c008058008050008020005820008008004e08004c08003a08002c080213012c72f12272f12c66e52c6ecd3944b10844b1393a9d02389d392c9d39089d3978752b7875392c75401275400075274a71400e6d3c086d3978594000594012512272212c56214022212728111b2811274009263c091c3c091b3c09093c092728092628091d28091c28091b2809160809140809006eb0007288007874004e70004a7000786c007858007258004e5000802400582000562000222000361c002c10002810004008003c080080000823012b72f12272f10812b13704b13304b13c56893956892750813c10753c00752732712532713c106d274a653c0059390059264851272a51271e51274a3d2c56254022251188212b78212b72212b12211b101d164811144811098409336c094266093764093664092060091e60091c60091b60090908094022010084cc006ec8006cc80078ac0072ac005080004e80004e64004a64004e54004c50004850008844008044004e3c004a3c005824005624007820007220004420003a200036200048100060080008080078000072002b72f12b60e52760e52260e54206cd3778c93678c930569d2854812754812a4281271265251265272055261e51241e51091e51241c51091c51402445442045441245274a4126483d25203d27123d25123d241e39091e390f88250e88252c46252b46252238211d38211b38213c20213920212220211d2021112021098811243211441e11241e113074093a0a09040a09090609090209097a053c2a013c20013920010028100078ac004c3c00283c007810007a040078f60078c80072c00060ac005888005484007858007854008048008840007840007240004a4000883c00483c008838004e24004a24004624003a2400222400382000202000741400881000321000660c004008003c08000a08000608007a04007200 2 27))) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_R2_pos0 : ckA 12 1104 0 9 2 73 0xb911a911b81198117911781169115911581149114811b31193118311b21192118211b301930183014301b201a201820172013201b10191013101b8209820792078204920482093208320432079107810591058104910481093108310731092108210b300a3009300830073004300b20092008200720042003200b10091008100710051004100310021000812081302020203 [] [(65, 3, 36), (3, 66, 36)] [(2, 33, 0, 2, 29, 0)] (.R 822 0x407194689090389094607090007054687010887014607012607012407010807010888fd0c74fd0806fd0006fd0c76f90c74f93e7ef50888f10806f10006f10c74ed3f78e93e78e93b78e92e74e50806e50006e53c6cdd4076d53f76d53c62d50462d54472c90372c93778c51278c50c78c53c72c50c72c50472c54070c53e70c53c70c50464c53c70c13962c13862c12e42a93c02a93902a92e429d3c029d39029d2e029d402899390299401c9139029126428926368940148940128940048931048927548526508542148142128122427d4012752a4e712a4a71274a7126486d22426d263669421465224261401261390861274a55241e554106553f06553c0655264851272a514006513c0651272a4d1c2a4d27284d26284d1b284d25204d241e4d2628493e0a493d0a493c0a49370a49020a49410645132a41480641460641420641410641400641274a3d22383d20383d272a3d252a3d222a3d202a3d1c2a3d13283d1f1c3d46123d3c083d39083d48063d46063d42063d41063d40063d3f063d3c063d39063d27063d25063d08063d2648391f36392628392428391f28391b2839461e39251e39241e394612393c08393908394606394206394006393f0a313e0a313c0a313b0a313c0831390831223229203229221229201229420629400629448c253d8c25274a252238252038252030251f30251d3025252a25222a25202a251c2a251d1025230c254406254206254106254006253d06251006252236211d36211a36211d28211b28211c12211b122118122139022119121d3a02152754111818110f18110e1811031811181211460a113c0a11350a11350411448e0d088c0d42880d44840d41840d40840d3f840d3c840d39840d3f820d3d820d3c820d39820d32820d22320d20320d1f300d11200d00200d141e0d0e1e0d0c1e0d11160d19140d18120d0c0a0d040a0d39020d32020d0578094070093e70093c70092e66093964092e5a092754092254092154093a02090902090802090502090402090302093c72053964050264052754053d0a053c0a05120a05090a05080a05030a05102c010f2a01032001031e01031601007a48006410006408005a080082f4007ef4007cf4007ee8007ce8007ae80078e80076e80074e40072c80072c40074b80072b80072b40072a800729c00729800729000743000722000741400721000720c002a0c00280c00200c001e0c0074040072040072ea0078e40078e0003854003650009040003240008c3c00303c00322800382400362400322400302400781000320c00300c0078040038000089080085040085000088fc0084fc0082fc0088f00084f00082f0007ef0007eec0084e40082e4004a7000486c004a64004a60004860004a54004854004850004a40004a3c00483c00841c007e14000a0c000a0400890b0089070088ff008d10008b10008d0c008d08008d00008cf4005098004e94004c90005484004484004e70004e6c004c6c004e54004e50004c50008c24008824008c20008820004618001a18008c14007e14007c14007a14007814007614006e14006a14001814001810008c0c00880c00160c001e00008b1a00529f00509b003a86003a7e008f14008f10008d10008d0c008b0c00890c006ed80072c4006ec40064c40062c00072a8005ca80054a40054a000549c005488004480004c6c003e6c003a6c004860003e60003a60003660004c50003e50003a50002a50002a4c00284c006e48002848002648002c4000224000483c003e3c002a3c00283c00203c002838002038001e3800243400243000222c008428008028008024005424003a24003624003024002a24002024001e24001c24001424008c20008620002820001e2000122000841c00201c00121c002414005410002a1000220c00120c00100c000e0c000a0c006408006e04005404002000001e0000160000911f007d0e007d020068de0068da0068d60066cb005ec6005ec20056ab003c8a003c82002e5b002e57002e53002e4f002e4b00184600184200183e00183a00082e00082a00082600082200081e009118008f14008f10008d10008b10008d0c008b0c00890c008d08008908008504009100008d000087000085000083000088fc0084fc0082fc0080f8007ef8008cf40082f4007ef4007cf40088f00084f00082f0007ef0007cf00080ec007eec007cec0078ec007ee8007ce8007ae80078e80076e80088e40084e40082e4007ee40078e40074e40080e0007ce00078e00076e00078dc0078d8006ed80080d40078d40076d40088c80082c80072c80080c4007cc40072c40070c4006ec4006ac40064c40072c00070c00062c00068bc0074b80072b80066b80072b4005cb4005eb00072a8005ca80054a40054a000729c005c9c00549c007298005c98005098004e98005494004e94007290004c9000548c006088005c88005488004c88005c84005084004e84004c8400448400448000447c00427c00407c005c74004c74005470004e70004a70004470004070003c70005c6c004c6c004a6c00486c00446c00426c003e6c003a6c00386c003668004a64004464004064003864004860004460004260004060003e60003a60003660004e54004a54004854004454004054003854004c50004850003e50003a50003650002a50004a4c00484c00384c00364c00344c002a4c00284c007c48002848002648009040004a40003240002c40002a40002640002240008c3c00483c003e3c00303c002a3c00283c00263c00203c008c38002838002638002038001e38002434007e30007c30007830007630003030002430001e30001c30001a3000222c008428008028004428004028003228002028008c24008824008424008224008024007a24004624003a24003624003024002a24002024001e24001c24001424008c20008820008620008020007e20007820007220003420002820002620001e20001c2000122000841c00821c00201c00121c004618001a18001218008c14007e14007c14007a14007814007614007414006e14006a14002414001814001214001014000c14008c10007810007210006a10006410006210005410004e10004c10004810002a10002610001810001210000a1000900c008e0c008c0c00880c00840c00820c00800c007e0c007a0c00780c00720c004e0c004c0c004a0c00480c00440c00400c003e0c00320c00300c002a0c00280c00200c001e0c001c0c00160c00140c00120c00100c000e0c000a0c008008007c08007408007208007008006a08006608006408006208005c08005a08005608005408004e08000808007a04007804007404007204006e04006a04006604006404005c04005404004e04004c04004804000a04000804000404005800003800002e00002c00002a00002800002200002000001e00001600 2 33 0 2 29 0 (.L 414 0x22820d22800d227e0d008288008088007e88227905224d012278fd227299404089401e894006894104893f0489408481401e8140068140903d22403d223e3d221c3d223e3922780d22400d223e0d40200d009100008098007298007888004c8800848000804000403c003e3c003e3800400c003e0c008208007e08004408023905022b05267d01266b014821010238fd022afd2260f1404899393499392699401e91401c91263489403089423e810f3e8142328142827d0f827d0e827d397869227869392669422065227261394861401e6139784d3c4e4d394e4d39484d391c4d40844141843d40843d40823d42203d41843940843939483942203920820d1f820d2272091c5409394e091c4e09154e0900789c00729c007c98006a9800729000608800828000827c008270007e70005470007868008464004460008254007e5400784c00844000823c008208007e08004e08003808002a082273050213052263012272fd0210fd2272f12272c52272c13c389d39389d02369d3c2a9d392a9d3c089d39089d403a993e3a99353a993e249939089935089939309139089140108941128141127d4004753e04753504753978712a7871392a714112713f10714100713f0071274a6d3c0869420e652272612210613978554100553f0055274a4d3c084d39084d420e4141003d22722142061d2726112626112426111a261122720d07200d0854091b3a09093a09083a092726091c26091b2609150809130809007ed4007288007870004e6c004a6c00786800726000785400725400784c004e4c004a4c007c48009040007238008224007e2000542000321c00201c002a10002610003a08008200007e002273052272fd1d70f91262f92a72f12272f13f78d50478d53c549d3502994154893f54893c54893954893804753c10713c007127306d25306d3c1069072065274a613910613c005539005526484d27284d271c4d251c4d3c104d3e7a49316e49262649488c41428c41408c41078241397839274a393910394120252a78212a72213f1e212a12211548111348110988090888094464091d5c091b5c090908093578054120013f1e010078d40088c8006ec40082a8007ea80078a80072a8007074004e60004a60004e50004c4c00484c007a48006e48006248008c40008240007e3c007838004e38004a38005424007820007220004420003820003420003020004810005c080008080078000072002a73052a72fd2a72f12a5ce5275ce5265ce5225ce53c62d54406c93778c5264eb92e549d391e913908913e0475380475350475391e61271261251261271e51251e4d261c4d251c4d241c4d3e18493118493104493d0249370249412241461e41461241488c3d408c3d274a3d3f183d2648393c2839251e392712392512390e8c252a46252236211c36211a36213c1e21391e21221e211c1e21181e21098c11243011461c11241c112e74093a0a09120a09040a09090609090209097a053c28013c1e01391e010026100078a800789c007838004c38003e38002838002638007810007a040078040078f6008d08008d000078c40072b8005ca8007854007850008244008c3c00783c00723c004a3c008c38004838007e30007c30006230008824004e24004a24004624004024003824002024003a20003620001e20007414008c10006a1000301000880c00640c003a08002408000a08000608007a04002404007200 3 34)) = true := by decide +kernel
private theorem cert_L0_R2_pm2012_BASE : ckA 10 272 0 7 2 55 0x9711871196117611571156114711461173116311921172116211930163014301920182016201320191017101310196207620572056204720462073206320561046107310631072106210930073006300530043007200620052003200710061005100310021000612061302020203 [] [] [(2, 23, 0, 2, 22, 0), (3, 38, 0, 3, 37, 0), (48, 3, 30, 50, 3, 30)] (.R 382 0x364c10958c1305cb10308ad315aa1305aa12e48a10948a10448a1095c912e56910956910456912e5491044a911b3241311641181641310e411a303d1b203d1b20391b1e391a1e39141e39181639121635120e3531682d1b322d1b202d19202d0e1e2d0d1e2d340e2d310e2d2e082d2b082d34062d1b062d19062d06062d1a30291a1e29181e29341629191629181629340e293406290f1a250e1a25181625120e25300a252e0a25280a25020a252e08252b082531681d1b321d19201d0d121d31061d2c02151212110b12110a1211031211120e112e0a11280a11280411326a0d06680d26580d26520d0e1e0d0f160d0e160d0a160d09160d090a0d040a0d2b020d26020d25020d055c093154092e5409224c092242091b3c091a3c09173c092c02090502090402092b4a05024a05030a05004a10004a080042080060b0005cb000569400569000588800568400582400581400561000580c00560c001e0c00160c0058040056040056b2005cac005ca8002a4000283c00682c00242c00241c005c100064c00060b80060b400325400305000324800304800324000304000303c00322c00302c006014000a0c000a040064c30066c80068c4003664003460003c5c00365000364000363c00343c00681c00121c006818006418006014005c14005014001214001e1000121000680c00640c0066d2003a6f00386b002c5e006acc006ac80068c40066c40064c4005690004a90003c74003c70003c6c003c68002c5000304800284800343c00203c002038001e38001e3400302c00202c001e2c001c2c001e28001628001a2400621c00241c00201c001a1c00161c00141c00121c00681800161800201000520c000e0c000c0c000a0c004a08006cd7005ec6004ea6004ea2004c97004692003e7b00224300223f00223b00223700122e00122a00081e00081a006acc006ac80066c80068c40066c40064c40064c00060b80062b40060b4005eb40060b0005cb0005cac0062a8005ca8005aa80062a0005ca0005aa0005898005298005694005690005490005090004a90004e8c005888004c88005684004484004680003c74003c70003c6c003c68003664003460004458003458003254004450003250003050002c50002a4c003048002848003640003240003040002a4000343c00303c00283c00203c003038002838002038001e38002434001e34001c3400203000682c00302c00242c00202c001e2c001c2c001a2c006828001e28001c28001628006024005c24005024002424001e24001c24001a2400162400142400262000182000681c00621c00241c00201c001a1c00161c00141c00121c006818006418001618006014005c14005814005014001214005c10005610005010004a10004810003010002010001e10001c10001210000e10000a10006c0c006a0c00680c00640c00620c00600c00580c00560c00360c00320c001e0c00180c00160c00100c000e0c000c0c000a0c006208005808005408005008004c08004a08004808004408004208003e08003c08003608003408000808005804005604005204004c04004a04000a04000804000404004000002200 2 23 0 2 22 0 (.R 19 0x5c9000243400682c00322c00682800302800602400482400242400361c00321c001618005814005010002410004c0c002c08001208000a08 3 38 0 3 37 0 (.R 126 0x32622d31202d301e0d00624000603c00622c1050c50b50c5310441305c3d281e2d005040005c3c00503c0020080312c12804412e163d30123d28043d28202d091c0d1036090f3409005040005c2c001e24001c2400360800340800200802286d1b32512808412e083d28083d2e562d2e082d28082d0f30250e30250b1c111a2c09142c091b1c091a1c09141c091008090f08090e08090060240060a000365000325000363800562c003024002010001e10001c10002c08305ca1045ca11b24511924511b32491a30391b1e391b143928122d2b062d1b32291808251030110f30110e3011164409144409005ca000364800324800363c00343800303800642c00362800322800502400301000560c0044080008082e48a10948a11b0e49190e493116411b163d1a143918143931682d1b322d320c2d1a30291916291b0e29190e29182425121a251814252804250a681d1824111814112b4a0d30120d2258092c0a09090a09040a09001c10005c2c003428001c28005c10004a0c 48 3 30 50 3 30 (.L 3 0x32160d00642c00640c 3 50)))) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R0_pos3 : ckA 10 256 0 7 3 52 0x9621762156214621632197118711961176115711561147114611931173116311921172116211321192018201620152014201320131019620762056204620632056104610931063104310621032106200520042003200610051004100310021000612061302020203 [] [(18, 2, 0), (2, 19, 0)] [] (.LM 110 0x4e08272009271809004e40004e30001808270a41270e31102a090c02090c660500181c002014002a08006604011ccd10549d07549d054c9d2750992a0e4105044101043907063107580d054a092542091524091024090e24090c2409023c05003c0800447800180c004a88004a84001c3000549c0050980050940066380028380054a30056a8002a50002a40004a14001a14002c57005aac004c8c002e58001e3400581c00201c00580c0064ce005cb70056b200408e003e7b00305f00224300223f0064c40062c00060bc0056a400529c00509c004e90005e84004884004474004274003a7000386c003668004064003464002a4800244000243800203800663000243000182c001628001424001c2000541c00101c000e18004c14000c14001210000a10005c0c00100c004208003a08003008002408004604003e04003c04000804003200002200 2) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R0_pos1 : ckA 11 544 0 8 3 42 0xa81198118711681148118311a21182117211321183014301a2019201720162013201a1013101a7208720672057204720732068106710581057104810471083107310821072108100710021000712071302020203 [] [(11, 2, 0), (2, 13, 0)] [] (.LM 112 0x46380e348d23386923163923043923262d00467000464c0034380046082304710e446923164d22203923300900444000462c003008001c081c3e69222a4123122d232425181a090e1a09003e68004454004648001a081530891030891f48692312490d2609004868004460004624002608184689244469244269223669181e5523022d2304251316090916092302090238050b040500380800447000446c004888004884004a90002224004c97004e98002444002a3c00262c00242400284f00284b00163e00509c003e70004660002a50002a4000162400121c000e140046040052a300408e003c7e003a7300326e002c5700184200081600468800487c00426c004268003668003c6400405c00325c00304000303c002038003034002634001c34001c2c00182800142000101800520c000c0c000a0c003608002c08001608003a04003804000804000404002e00 14) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R0_pos2 : ckA 11 528 0 8 3 34 0xa81198118711681148118311a21182113211a201920162013201a1013101a720872067206810671057104810471083107310821072108100710021000712071302020203 [] [(13, 2, 0), (2, 14, 0)] [] (.LM 74 0x363c1b043d1b023d0f2e05002e3c0036080f2c5d1b2809002c3c002808161a3d141c09002c34001e08001c0817043d1604350d22090f20090e2009002234001e340020081620351104350f04350f2209101a09002e0800345c003868003a70003c77003e78001e3800203400163a00163600407c002e5800365000224000223c00162400121c000e14002c0800360400428300326e00326a00305f002a5a00244700183e00081600324c002a4c002c4000203c00283800203800182800142000101800420c000c0c000a0c002408002208003004002e04000804002600 15) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R0_pos0 : ckA 12 1104 0 9 3 38 0xb911a9119811791149119311b21192113211b201a20182013201b10181013101b820982078206820b81098107910681058104910481093108310921082109100810021000812081302020203 [] [(13, 2, 0), (2, 14, 0)] [] (.LM 67 0x3e441f04451f0245003e080022041f3009112e05003008002e04181c09173e05003e5c001c081f3c5d0e2409003c5c0024081e345d010445121a09023605003608003c6c003c68004078004280004487004688002e4400243400220800264b00204600163600488c003e6000284c00203c00162400121c000e14003e04004a93003a7e00386f00326a002a5300183e000816003e7800345c003a58003258003038002438001828001420001018004a0c000c0c000a0c003408002a08003804003604000804002c00 17) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R1_pos3 : ckA 10 16 0 7 3 8 0x82113211920182013101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 13 0x70809000e08000808070a09040a09000e14000c1e000e10000a10000c0c000a08000a04000600 2 7) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R1_pos1 : ckA 11 528 0 7 3 9 0x82113211a201920182013101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 14 0x80809001008000808080a09040a09001014000e22000c17001010000a10000e0c000a08000c04000600 2 8) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R1_pos2 : ckA 11 272 0 7 3 8 0x92113211a20192013101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 13 0x70809000e08000808070a09040a09000e14000c1e000e10000a10000c0c000a08000a04000600 2 7) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R1_pos0 : ckA 12 1296 0 7 3 9 0x92113211b201a20192013101061202020203 [] [(4, 2, 0), (2, 5, 0)] [] (.L 14 0x80809001008000808080a09040a09001014000e22000c17001010000a10000e0c000a08000c04000600 2 8) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R2_pos3 : ckA 10 256 0 7 3 55 0x9711871196117611571156114711461173116311531143119211721162115211421132119201820162015201420132019101310196207620572056204620632056104610931063105310431062103210630053006200520042003200610051004100310021000612061302020203 [] [(48, 3, 30), (3, 50, 30)] [] (.LM 363 0x5260292a61292661292461292a4d295c49291a49005254005c48005234291c61293255291c4d2e0e49295c39291a39291639292e35291635292e2d00526400525c005c48005c3800522c005c1c292c65292a65292c61290861292c5d29205d29185d29085d292c55292c4d2e08492e083929083929083529082d2e181d181a11121a11171611005258005240005c3000523000522c001c10001a10001610293659291041182e352e083129083129102d0e2e110d2e110b2e1100526c003034002e34005220002e100018101b3ca5193ca5183ca5173ca5163ca5153ca5133ca5103ca51934791e3669181635171635182e2d0b68212918211720110c2011001a1000302c001a2c005278003c6c005c3800523000682c002e2c00241c00181c0020100706b91e54a51e2c6d29026d1e2c691e02692902651e22612902611e205d29025d1a3659183259173259182e4d1826491826451e2641290841182e392e0639182635172635181c35045c312e0631290631070631182e2d18262d17262d34182d17182d34102d34062d29062112261d13101d101e111010112e0a1107680d2e640d29640d2e600d29600d0e180d0b180d2946051a360500528c005278001c0c00180c005204005ca400263800263400683000203000262c00262000202000261c005c100064b80060b80064a40060a4002e4c002e40002e38002e300064c30066c800326000325c00305c00325400304c003038005c14001e14001e10003263006acc00528c00547800526c003c6c00366800526400366400526000525c003658003c4c002648003c4400264400223c00263400262c00682000522000681c005c1c00261c005c14005210001c1000680c00640c005c0c00520c00100c000e0c005204003604006cd70066d2004aaa00488f00386f00284f00284b002847006acc0066c80066c40064c40062bc0064b80060b80060b4005eb4005cb4005ab00058ac0064a40060a4005ca40054a4005ca0005aa00052a000509c004e98005694004c9400528c00528800508800448400428000407c005478005278004a74003e7400526c003c6c003c68003668005264003c64003664003464005260003c6000326000525c003c5c00325c00305c003c58003458003258003058002e58003c54003254003054002c54003c4c00304c002e4c002c4c002a4c002648003c44002644003c40002e4000264000223c00203c003038002e38002638002e34002634002434001c34006830002e30002030001c3000682c001c2c001a2c00182c00162800142400682000522000262000202000182000162000681c005c1c00241c00181c00101c000e18005c14001e14000c14005c10005210003010002e10001c10001a10001810001610001210001010000a10006c0c00680c00640c00600c005c0c00520c001c0c00180c00100c000e0c004408003808005404005204004804004604003c04003604003404003204003004002e04000a04000804003a00002800 24) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R2_pos1 : ckA 11 544 0 8 3 63 0xa8119811a711871168116711581148114711831173114311a21182117211321183014301a2019201720162013201a1013101a720872068206720582048204720832073206810671048104710a310831073106310431082107210421032108300730063008200720062003200810071006100310021000712071302020203 [] [(55, 3, 33), (3, 56, 33)] [(2, 27, 0, 2, 25, 0)] (.R 568 0x774e10374e12406e12106e12006e11f06e11e06e11d06e12106d92006d91e06d90606d52764c53a62ad3862ad3562ad0362ad2e6aa92764a93562a93262a90662a90462a93560a90456a9060ea92e6aa53562a53560a53154a53054a5383c9127369136049134049135029134029131029127368d35028d31028d27028d383c85363c853502853402852b02852a4881294681381e81361e81340281381c7d38167936167938147523486d2a046d31005d1f3a59202e591e26591f2c55162e4d31084d31004d243649272c49380e49360e49240e49010a493108491e2445360e45203c3d38063d36063d1f3a39202e39321639380639350639202e351d2c35201c353c0631060631326a2d046a2d203c2d202e2d1e2e2d3c0e2d3c062d38062d36062d35062d32062d31062d20062d1e062d06062d01062d1d2c293c16291e16291d16293c0e293c06293806293a781d2a621d213c1d203c1d1e2e1d010a1d3a061d38061d36061d31061d0c061d01061d152c19170e19160e19120e15204811132011122011120e11350a113a7a0d06780d38740d3a700d36700d35700d31700d356e0d316e0d2e6e0d2b6e0d0e160d0a160d3660093460092148091b4809036e05376a05346a05376205356205346205315605025605234805214805204805314c010056100056080062ac0062a800629c006298001e0c001c0c00180c00160c006204001c04001604006ac8006ac4006ac0002e3c002c38002c3400263000782c002e2c00242c002c28002e1c002c1c00261c00241c002c18006a10006a040074e00070d80070d4006ed4006ed00070c4006ec4003c5c003a58003c4c003c48003a48003c3c003a38003c2c003a2c000a040074e30074df0078e80076e8004684004680004078003e7400486c00386c00426800405c00365c004058003e5800403c004038003e3800781c00741c00221c007818006a14002014002010001c1000780c00740c0076f200468700468300447f00326e007aec007ae80078e80076e40074e4006ed0006ad0006ac80064c4006ac00062ac005cac005ca80056a8005ca40056a40054a400649c006290004e9000628c00488c00488800488400488000487000365c004e58003e58003258002e58002c54003a48003648002c48006c44002844002840003e38002e38002e34002c34003a2c002e2c001c2c00182c002c28001628006c1c00621c00481c002e1c002c1c00241c00221c00181c00161c00141c007818006a18006218002c18001818001618000e18006a14006410006210004810006a0c00640c00620c000e0c000c0c005608006404006204004804002600007cf7006ce60066d60066d2005eca005ec6005ec2005aba0058af0050aa0050a6004a9300347200305f00305b00305700305300123200122e00122a00081e00081a007aec007ae80078e80076e80076e40074e40074e00070d8006ed80070d4006ed4006ed0006cd0006ad0006ac80074c40070c4006ec4006ac40068c40064c4006cc0006ac00068c00066bc0070b8006eb8006ab80074ac0070ac006eac006aac0062ac005cac0064a80062a80060a8005ca80056a80062a40060a4005ca40056a40054a4005aa000649c00629c00549c005e98005098006c90006890006290005490004e9000628c00528c004e8c00488c00488800568400488400468400548000528000488000468000428000567c00407c004878004278004078005674003e74003c74005270004e70004870004e6c00466c00386c004e68004268003868004e6400405c003c5c00385c00365c00345c004e58003e58003c58003a58003458003258002e58002c54003c4c002e4c002c4c004e48003a48003648002c48006c4400284400244400284000264000244000403c003c3c002e3c003e38003a38002e38002c38003a34002e34002c34002a34001c34002630001e3000782c003a2c00242c001c2c00182c007828001a2800162800262000182000781c00741c00701c006c1c00621c002c1c00241c00221c00181c00161c00141c007818006a18006218002a18001818001618000e18006a14002014000e14006a10006410006210005610005410004810004010003a10001c10001a10001610001210000e10000a10007c0c007a0c00780c00740c00700c006e0c006c0c006a0c00640c00620c00480c00420c00400c003e0c003c0c003a0c001e0c001c0c00180c00160c00140c00100c000e0c000c0c006c08006808006008005608005408004a08004808004208007804006e04006a04006804006404006204005804005604004e04004804004604004204004004003a04000a04000804000604000404004c00003000002e00002600 2 27 0 2 25 0 (.L 311 0x2b3e592b345900567c0056680056580034582b2a7d2b42691642692156591a42592b2a59212a592b02592b6a55216a55210c55215c19215619006a84005c84005684005668005658006a54002c04215cd52170b92170ad1f70ad385cad1a52ad35468538407d383a7d383c75382475293869292e6929405d29385d2b3a592b2459011c59350c553848492b3a490e6a050e6405163a050e3a050070b8007090006a8c00708400708000528000707800567400527000526800525c006a54005648004848006a38006438006a18005c18005618003a04246ce1216ce1206ce11e6ce12362d53806b90606ad1c62a51a62a52054a51754a5380e91360e9131368d2e48852a2c812a08812b2475012475011675010a753138692a365d214059213c59203c592a32593508552b62492462493508393208392b78192e6a192b2619131819351619201a11151a112b740d1262050b62050078ac0074ac0070ac006c90005c90006c84005c84006c80006c7800627000626c00546c005464004258004058003c5800564c006248005648004034006a2c00622c00481c005c18005618001818003a14001c10001a10005c0c2406e1246ed9216ed9206ed92406d90654b92104b90304b91354ad3c0ead3a06ad3806ad3c02ad2b5ca91b4ea9194ea9164ea92b5ca52e049135488d374885354885363c85374881363c8136247936227931487131486d2a2e592124592024591e24592b0e4d243c49213c49203c49310e492b0e491e2445201c3520143535082d31082d203c2924621d0c78192a2e192b02191d08150e3a110d3a11246e0d246a0d24620d2e54090678050b64050078ac005ca8005ca4006e90006a90006290006e84006e8000545c00544c006c48004248004048003c48004038003a3400783000642c004028003c2800621c00561c00261c002e18003a1000161000560c0006080078042468dd2168dd2068dd2462dd2468d92462d5244ec5234ec51c4ec51b4ec51a4ec5124ec53c0ead2e6aa92762a91762a91362a92e6aa527488d3448853448812a0465312e4d362249210e49200e491e0e492016391d14353c16313c0e3132622d203c2d1e1629200e291e0e290a781d2b621d13181d31161d2b021d172c191716190c16191d24110b24112b020d0302090b62053c0e05001a10001a28006aa8006aa400629c006890004e9000688400688000466c00625c006c44006a3800643800782c00622c003c2c007828003a2800421c00401c003c1c00181c002c18002a1800161800241000740c003208000e04000604 22 43)) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R2_pos2 : ckA 11 528 0 8 3 81 0xa8119811a711871168116711581148114711831173114311a211821172113211930183017301630153014301a20192017201620152013201a101810171013101a7209720872068206720582057204820472083207320a71097108710681067105810571048104710a3108310731063105310431082107210621042103210730063004300820072006200320081007100610051004100310021000712071302020203 [] [(74, 3, 33), (3, 76, 33)] [(2, 33, 0, 2, 29, 0), (2, 33, 0, 2, 31, 0)] (.R 921 0x338731079929338729190f2908072507951d33871d08071d07950d34890d4e070d08070d4770f90570f90470f9498cf5476ef5056ef5046ef5498cf1476cf1046cf14c86e50386e5408ee13f8ee1058ee13488e14786e14486e10586e10486e14784e10472e12804e13f8edd058edd4786dd0586dd0486dd4784dd0472dd4370dd4270dd4786d90486d94784d90472d94370d94270d94486c94370c90104c94704bd4702bd3442b94604b94702b94602b94302b93442b54702b54602b54302b53402b54702b14302b1385cad375aad3442ad4702ad4602ad4302ad3402ad4702a53758a13654a1342ea14302a1342a994302990104951946911846911746912f5c893e04893804892d5c852b5c852858852658853d5a81375a813344810710813d587d37587d28547d24427522427543006d284c69244269224269293669272c6912266928346528345d1a3659224255343455010a554308553432514308511a2e4d262a49284c452936452736452134451d3445121e45441a45470645163641283441263441282241121e41121641122e3d12163d4e0639080639059235448e35048e352d4e35294e352d3635293635273635223635203635142a351418354e12354e06354906354706354406354306352d0635290635270635080635010635284c312834312634314e1a31261a314e12314e06312b4e25294e252736252236252036251034251f2a251f1025010a254306250e06250106252234212034211f34211934211a1221161221151221170c1d172619151215162411152411142411151211470a113e0a113d0a113c0a113e04113d04113c04113704113604114c9e0d089c0d49980d47980d43980d49940d47940d43940d39940d33940d202c0d1f2a0d1d2a0d192a0d111a0d0c1a0d2f140d16140d1a120d15120d4784094684094372093f7209285c09225c09215c09244a090402090394054a8e05468e054a86054786054686054372050272053270052d5c052b5c05295c054362010072100072080086e40086e00086d00086cc0086c400220c001c0c001a0c008604002204001a04008f10008f0c008f08003444003440002c38009c34003634002a34003430002c28003624003424002c24002a24003420008e1000340c002c0c002a0c008e0400992800992400952400991c00951c00931c00931800990c00950c004e6c004c68004e58004e54004c54004c44004e34004c3400922000981c00921400920c000a0400992b009927009b30009d0c005aac005aa40058a00054a000529c005898005098006494006688005e88004888005c84004884004484005a80005a7c00587c00427c00526c00526800506800466400466000465c003a4800344800524400504400242c009c24009c20002618009214008e14007c14007a14007814002414002410002210009c0c00980c004a08009b3a005aaf0058ab005aa70058a3004696003a86003a7e009f34009f30009b2c00992c009318008f18008f10009d0c00890c008f08008f00007cf4007cf0007af00086e4007ee40080e0007ee00072e0007edc0072dc0070dc0072d80070d8006ed80088d00072bc0086b80068b8005eb80086b4005cb40086b0005cb00086ac005cac005ca40086a00070a0005ca000869800488c005c88004688005a80006868006668005068004868004268003e68003a6800366800686400666400486400466400446400346400666000486000466000406000326000685c00485c00465c00345c00325c004c54003e54003a54003454003254002e4c002e48005044004244003a44003644002444003640003440004c34003634002234001c34003430002230001a30005e28008624005c24003e24003624003424002a24001c24001a24001824009c20008e20008620003420001c20001a2000122000981c008e1c00861c00321c00201c00121c00101c008e14008614008810008610008e0c00880c00860c00120c00100c000e0c007208006e08006c08008804008604007004005e04005c0400a13f00912e008b1e008b1a00831200830e00830a0077020076fe0076fa0076f60076f20074e7006ae2006ade006ada0060bf0060bb003c8a003c8200386f00386b00386700386300385f00163a00163600163200082a00082600082200081e009f34009f30009b30009b2c00992c00992800992400952400991c00951c00931c009318009118008f18008f10009d0c00990c00950c00930c008f0c008d0c00890c008f08008d08008b04008f00008efc008ef8008ef4008cf4007cf4008ef0008cf0007cf0007af00098e40094e40086e40080e4007ee40088e00086e00084e00080e0007ee0007ce00072e00086dc0084dc007edc007adc0072dc0070dc0086d80084d80078d80072d80070d8006ed80076d40088d00086d00070d00098cc0094cc008ecc0086cc0072cc0070cc0070c80082c4006ac40086bc007cbc0072bc008cb80086b8007ab80070b80068b8005eb80086b4007ab40078b4006eb40068b4005cb40086b0007ab0006eb00068b0005cb0005ab00086ac0078ac0070ac006eac0068ac005cac005aac0058ac006ca8005ca4005aa40056a40086a00070a0006ea0006ca00068a0005ca00058a00054a00052a0005a9c00569c00529c008698006898005898005098006494007c90005e90004a9000708c00688c00488c007a88006e88006888006688005c88004888004688006884005a84005884005684005084004c84004884004484007880006c80006880006680005a8000568000448000787c006c7c00687c00587c00567c00547c00507c00427c00407c006874006674005074004874004474004274004074003e74005a6c00526c004e6c00446c00406c003c6c006868006668005068004e68004c68004868004468004268004068003e68003a68003668006864006664004864004664004464004064003e6400346400666000486000466000406000326000685c00485c00465c00345c00325c004e58004058003658003458006854004c54004454004254003e54003a54003454003254002c54006850003250002a5000344c002e4c007e48003a48003448002e48002c48002a48002848002648005044004e44004c44004244003a44003644003444002444004c40003640003440003240002c40002440002240002e3c00243c00223c00203c002c38009c34004c34002a34002834002234001c34009c30002830002230002030001a3000242c00202c001e2c002c28001c28009c24008624005824003e24003424002a24002024001c24001a24001824009c20009220008e20008620003220002820002020001c20001a2000122000981c00941c008e1c00861c00301c002e1c00201c00121c00101c002e18002618000e18009214008e14008614007c14007a14007814002414001a14001214001014000c14008e10008810008610007c10007a10007810007210007010006e10006c10005010004c10002210002010001a10001810001610001210000a1000a00c009e0c009c0c00980c00940c00920c008e0c00880c00860c005a0c00560c00520c004e0c00400c003e0c003a0c00340c00320c002c0c002a0c00220c001c0c001a0c00140c00120c00100c000e0c008c08008608008408007c08007a08007808007208007008006e08006c08006608006408006008005e08005c08005008004a08004808000808009c04009404008e04008c04008804008604007c04007a04007404007204007004006804006604006404005e04005c04005a04005804005604005204005004004c04000a04000804000604000404006200003800003600 2 33 0 2 29 0 (.R 0 0x0 2 33 0 2 31 0 (.L 875 0x33400d333a0d33340d00668000667400400c003a0c00340c2094cd1d94cd0332cd3386754a48754a40750340753304750356690340692b940d20940d19940d20920d2b0e0d1d48091d44091d40090094cc0094ac00949000948000928000867400487400447400407400566800946400561c004808004408004008003a082b9329247d29197d292b7b29207b29197b292b79292079291979292b8725207b252079252072cd4a0ecd3d40ad4a0ead4a0e913d44814a0e812486752286752086754350754334752434752234752034752486692286692086694350692b32692b86653e48653e44653d44653e40653d40653c40653d3e653c3e652b10652b92212b0e212b8e1d208e1d2b861d24861d20861d2b581d2b920d2b860d2486092286092086094350091d24094322092822092422092222092022091d22091222091208092802092820050066740094f80094f40094f00072cc0070cc0094ac0092ac008eac0086ac0086a0008690007c90007c88007a88007c80007a80007880007a7c00787c006668004868004068008664006664004864004464004064003e64003a48009220005620008e1c00861c00661c00581c00481c00401c0022080008080020042b8f29208f292b87292087293d07293c07292b8f25208f252b872520872524730d22730d20730d228ef9208ef92422f94a06f9228ef5208ef51f8ef5037cf5208ef11f8ef1037cf1207af11f7af11f32f13822cd473ead433ead193ead083ead033ead433ea14334a14332a13946913e34893d34893e32893d32893e10893d10893e34813d34813e32813d32813c32813e10813d10813c108147407d19407d08407d3d347d3c287d3d127d03127d433e75208669334469244469433e69333269243269203269201069438e65338e65248e65228e65208e651f8e65433e652b28651f28654320652210652010651f86512b40511f40512b3e513c32512010511f10511d50492420452020452486412086412010411f40253d20252010251f1025228e21208e212086211f86213e5e213c5a213c32213e20213d2021491a2133861d2c861d24861d20861d47201d43201d2c121d208e0d20860d1f860d3e220d117009044a09110209108605105005283405007cbc00728c008e88007288008e8000868000728000867c008668007c68007a68004468008e64007c64007a64007864008650007850005048008644007c44007044006644004844004444004044008e40008640007c40007a40009234005824005e20005a20004a1000500400340400220400200424872920872920872524871d20871d1f871d226f1d206f1d07730d2f8ef9206ef5206cf12370e5226ee5206ee5206ed9495aad475aad4322a10122a10402954a5e91475e91435e91115e914a5a81495a81475a81435a81115a813e568137448147587d43587d2286693e50693d5069434c69432a69222a694322690122693e50653d50653c50654710653c0865228655434c554318514310513c08512834492808491a0849438e45338e452f8e452d8e45228e453e50453850454320452f20452220454318452218451208452f06454786412f86412286413e50413d5041434c414318412218414710412f1041490a35228631434c312c10252f8e212d8e212c8e212f86212d86212c86212286213d5c212f5c212d5c213e2c211a50111150111432112f920d2f8e0d2f120d118e051188051a4c05114c05104c050094bc0092bc008ebc0086bc0094b40092b4008eb40086b40078b4008eb00086b0007cac007aac0078ac007ca0007aa00078a00070a000869800708c006e88006e80007a68008e64007c64007a64007c58004454003448008e44008844002444008630004430005e24008e20008620005e20005c20002c2000721c001a14005010003210002408004c04004a042f87292d87292f87252d87252f871d2d871d2c871d22871d2f730d2b70f92870f92270f92b6ef5286ef5226ef51f6ef52852f52d7af12b7af1286cf11f6cf10798e52f80e50706e52386e12286e12286dd2086dd2b70dd2870dd1f70dd2870d91f70d90798cd4344bd0944bd0812bd4342b5433eb54342b1433eb13d5aad4342ad433ead383ead3d5aa53d52a14342a1383aa13834a14308a13e08a13d08a13808a1434299432a99012a99431a99011a99010a9943089943448143427d4342752b52692b4e69294e69434269383a693e08693d08694708653e08653d08653e08592286552212551a4c491220454708454408454308453e0845380845124c414708414308413e08413d0841058e352286312212314308312286252f5c253d06253d9c213c9c212e8621161c21471a21431a212e122128341128201119201116201126181139980d33980d127e091586050d8605256405009cf4009cf00098e40098cc0092bc0080bc007ab8007ab4007cac007aac007aa400868c00868800868400707c007074005268004e68008654004c48008e34008634008630007a24005c24007820002820001c2000201c004c14003410002210002010001810007c0c007a0c00780c007e0800640422871d2c5b1d4a8ef92b8ef9048ef90806f94a8ef52e8ef52d8ef52b8ef5298ef5048ef54e06f50806f54e02f54a8ef1048ef14e06f10806f14c06e5397ee11f68e11d68e11a68e1397edd4c06cd495cbd4004bd3904bd495cb5475cb5495cad475cad3e02ad475ca53e02a143448d475c89435c89435c852b3e693836692b2a69292a69272a694a0e652b4e55294e554312552608492d52452d4e45294e45284c414708354308354312312e86253d06253d0225439c210e9c21162a21142a213e0a213d0a214302213e02213d022120321d10321d33301d24301d20301d242e1d2608151a4c11114c11104c110c4c113e8e0d3d8e0d3c8e0d3e020d397e094070093f7009099c05089c053e8e053d8e053288050d8805009d0c008ef8008ef4008ef00080e0007ee0007edc0088c80092b8008eb80086b80092b40092ac005a7c00567c00706c005654005254004e54005244004e44005040004c40009c38008834008624004420004020002a2000661c00481c00321c00301c002e1c007c14007a14004c10001a1000720c00660c009c042e8d252d8d252b8d252e87252e871d2e690d2d690d2c690d2b690d28690d26690d23690d22690d21690d20690d1f690d1d690d1a690d19690d15690d14690d4e130d4770f90570f9476ef5056ef5476cf1408ee13f8ee13486e11b86e13f8edd2c5ad14c06cd4486c9465cb5345cb5465cad345cad2b5a852b5a7d2d427d38047d3804752b12552912552712552d42452d1a45291a45271a452818412618410918414e1a394e12394486352d4e35294e35284c310c9c25431a25223421203421223221221a21201a21151a21141a210e1a2133321d24321d18321d17321d19101d262a110d2a1133860d39020d33020d0d86054e1205002010005030002030008ee0008edc008ed80086d00086c8008cb80068b8008cb4008cac005e88005a8400568400866c008e44008844009c34008634004e34009c30004c30005624005224004e24001c24003e20003420003220001a20007014006e14007c10007a10007810002a1000660c003e08003a08001204000604 3 51))) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_R2_pos0 : ckA 12 1104 0 9 3 80 0xb911a911b81198117911781169115911581149114811931183114311b211921182113211b301a30193018301730153014301b201a2018201720152013201b10191013101b820a82098207920782049204820932083204320a910b810a8109810791078105910581049104810b310a310931083107310431092108210421032108300730092008200720032009100810071004100310021000812081302020203 [] [(72, 3, 36), (3, 73, 36)] [(2, 30, 0, 2, 26, 0)] (.R 965 0x997250897250797250397250707250797210707214d951d07951d4d071d07071d070719070711148d0d118d0d11830d4389053083014d07010707011476fd3f88ed147aed4a86e94786e94686e94468e90568e90468e94686e54466e50566e50466e54464e13c88d13b88d10588d13082d14480d14180d10580d10480d14a7ed1477ed1457ed1447ed1046ad12704d10588cd4480cd0580cd0480cd447ecd046acd4068cd3f68cd4480c9447ec94068c93f68c94404b14402b1303cad4304ad4402ad4302ad4002ad303ca94402a93002a94002a53456a13354a14402a14302a133529d30289d40029d302495400295474485294085154085144085293c854912854712852956814910814710812c567d49107d34047d2a56792456792752792552792428793404794910751f3c71491071213c69491069213e5d49105d47105d40005d274a59213c591f3c59282e59262659491059471059272c55272c514622514522512b4c4d162e4d49124d47124d2b3c491f3c49302c49202c494910492b1049400849274a3d282e3d44063d282e39132e39272c39252c39122c39281e39271e394a06394706392130354d0635070635058c31418831048831284c312c3e31282e31262e31202e311f2e314d10314d06314806314706314606314406314106314006312c0631280631260631070631010631274a2d272c2d252c2d4d182d26182d25182d4d102d4d062d4a062d47062d233c25233025213025232e251e2e252126252310252110251e10254b06254906254706254b9a21284c21233e21213e21262e21212e21202e211f2e211d2e21232c21212c211f24211e24211c24211a24212320212120211e0e211c0e211a0e21010a214b06214906214706214006210d0621010621212c1d202c1d1f2c1d1e2c1d1c2c1d1a2c1d182c1d152c1d142c1d17101d16101d13101d12101d140c1d142219285611132011122011121011440a113a0a11390a113a04113904113304114b9c0d079a0d49960d4b920d4a920d48920d47920d46920d44920d40920d46900d44900d40900d2f900d23300d21300d20260d1f260d0f180d0e180d0b180d2c120d18120d13120d447e09437e092756091f56091e5609040209039005488805438805488005448005438005406a05026a052a5605285605405c01005e8c006a10006a080080d40080d00080c00080bc0080b800808c001e0c001a0c00180c0080040018040089040089000088fc002c3c002c38002634009a30002e30002430002c2c002e24002624002e20002c20002620002420002c1c00881000260c00880400972400972000932000931c009318009118009310009110008d10008d0c009300009100004a60003e60004c5c004a5c004a58004c4c004c48004a48004a3c004c30004a30008c1c008c14008c0c000a0400972700972300971b009b2c00992c009b28009b1c009b000054a000529c005098005294004e94008e8800587c00467c00427c005678004878004278003e7800406800505c003c5c005058004e58004058004054004050003c5000404800503c004e3c009a20009620002020009a1c00961c002218008c14008814007414007214002014002010001e10009a0c00960c0099360054a300529f00408a00347a003472009d30009d2c009b2c009b28009928009728008d0c00890c008904008704009b000083000088fc0088f0007eec007aec0074e40074e00080d40076d40078d00076d0006ad0006acc0068cc0068c80066c80082c0006ab00080ac0060ac0058ac0056a80080a40056a40056a000809c00689c00569c008094005e8c00448400528000468000428000567c00407c005268003868003e6000465c003c5c006058004e58004658004258004058003c58003858003458002e58004254004054003e54002c54008650007a50006050004250004050003c50002c50004a48003c48003848003448002c48008c44008a44008244002844002840004e3c00303c002e3c002e38002c38003034004a30002e30001e30001c30001a30002c2c001e2c00182c009624009224008e24005824003024008e20008020005620003c20003820003420002e20002c20002420002020001a20001820001620001220009a1c00941c00881c00801c002c1c001a1c00181c00101c00881400801400281400801000561000880c00820c00800c00100c000e0c006a08006608008204008004005804005604009f3b008b2a008b1e00851200850e007d06007d02007cfe006ef6006ef2006eee006eea006ee6006ee2006cd70062d20062ce0062ca005ab3005aaf00367e00367600326300325f00325b00325700325300143600143200142e00082600082200081e009d30009d2c009b2c00992c009b28009928009728009724009524009720009320009b1c00951c00931c00911c009318009118008f14008d14009310009110008d1000950c008f0c008d0c008b0c00890c008904008704009b00009300009100008d000089000087000083000094fc008efc008afc0088fc0086fc0084f80088f00088ec007eec007aec0094e8008ee80088e80086e80088e40086e40074e40088e00074e00080d40078d40076d40094d0008ed0008ad00082d00080d0007ed00078d00076d00074d0006ad00080cc007ecc0072cc006acc0068cc0080c8007ec80070c80068c80066c8006ec40082c00080c00068c00090bc0080bc007cb80062b80080b00074b0006ab00086ac0080ac0074ac0072ac0068ac0060ac0058ac0072a80066a80060a80056a80080a40066a40060a40056a40054a40068a00066a00056a00054a000809c00689c00669c00609c00569c00529c00509c005698005098008094006094005294004e9400909000569000808c005e8c008e88008e84007484006884005884005284004684004484008e8000748000688000608000568000528000468000428000727c00667c00607c00567c00467c00427c00407c006078005478005278004e78004a78004878004678004278003e78007074006474006074004074003e74003e70003c70003a70006068005268004e68004268004068003c68003868004a60004660004260003e6000505c004c5c004a5c00465c00425c00405c003e5c003c5c003a5c00365c00305c006058004e58004c58004a58004658004258004058003e58003c58003858003458003058002e58004254004054003e54002c54008c50008a50006050004850004250004050003c50002c5000564c004c4c00424c00404c003e4c003a4c002e4c002c4c006048004a48004048003e48003c48003848003448002c48002648008c44008a44002844004640004240002840002640002440004e3c004a3c00303c002e3c002c3c009438004a38002e38002c38002a38002638002438001e38002634009a30004a30002430001e30001c30001a30009a2c001e2c001c2c00182c009624009224008e24002e24002624001a24009a20009620009220008e20008020003c20003820003420002c20002420002020001a20001820001620001220009a1c00961c00941c00921c00901c008e1c008c1c00881c00801c002a1c00281c001c1c001a1c00181c00161c00101c002818002218000e18008c14008814008014007414007214002014001814001014000e14000c14008810008010007410007210006a10006810006610005610005010004e10004a10001e10001c10001810001610001410001010000a10009e0c009c0c009a0c00960c00940c00920c00900c008e0c008c0c00880c00820c00800c00500c004c0c00400c003e0c00260c001e0c001c0c001a0c00180c00160c00120c00100c000e0c008608007e08007408007208006a08006808006608005e08005a08005808005608004e08004408000808009a04009004008804008604008204008004007a04007404007204006c04006a04006004005e04005804005604005404005204005004004e04004a04000a04000804000604000404005c00003200002e00 2 30 0 2 26 0 (.LM 758 0x90701c9321493e71493a71493471480e7100927c00927400926800901c1a43251f41251d41251a4125498e85498e8121526920526948181d008e84008e800090700052680090301f07251c3d211c3b2121911d20911d471885490685470685471881490681470681490e7d483e79483e75492e75492675492c71492471298069492c69492469492e594924594926494842312042312106311f8c1d21900d20900d1f900d218c0d208c0d1f8c0d21880d20420d009084008c84008884009080008c8000907c008c7c00806800426800406800925c00924c00423000420c178f25138f252181212175212075210775211f73211d73210773211d71212181192175192075191f7319218111216911472c85490685472c81393e75218069208069404e69402c69212c69202c69218059208059404e59471c5947943921463121163121802d3a421d39301d21800d21460d23180d0090e80090e40090e000809c00808400748400688400748000727c007274007074007260008e5c008e58004258008e4c009438008e38004630008c1c00741c00721c0e75290e69292089211f89211e8921390721380721168b1d21751d20751d17751d16751d13751d0e751d21691d17691d16691d0e691d2089191f8919216b01206b012088e9211ee94806e91f88e51d88e51d74e50374e51d66e51d74e10374e11d64e1211ed11d66c9402a9d3540853a2c813a2a81490e81470e813a0e81392c7d392a7d490e7d390e7d443e79443e753a2e75398861443e61343e59213e59212a594088552188552088551f8855401c55200e551f0e553a2e4d3a244d3a58493a1849211c3d2180393a1e39341e39235e313a1e3120881d1f881d3a581d3a1c1d391c1d46181d20880d1f880d3a1e0d0074b0008880006a8000887c00667400745c00685c008a58008058007458007258006858004058003e5800885400745400725400584800743c00683c00423c008038007438007238006838008c30005e3000423000422c00581c2181212181192181112069111f67111d67112c88e91d68e91768e91d66e52068d5401e9d4858854658854458854058850f58850b5885343e75333e75342e75332e75441e6134505d33505d343e5d333e5d2080591f8059454e593a4e59394e59344e59404a594528594024592024591f2459401e593a4e55394e55440e553a564d2c80492080491f80493a56492c5649404a492c0e4940883d2c883d3a4e3d344e3d401c3d2c1c3d40163d2c063d2c80393a4e39394e39344e39404a394016392c0e392158312c1631460a312c06312f02312c802d404a2d2c0e2d2c881d2c801d20801d1f801d39561d2c561d3a261d2c8c0d2c880d2c100d0090b0008cb00088b00080b00080a40068a00066a0008a9c00749c00729c00689c00809400688000687c00667c00687400667400886000745c00665c007258008854007454007254008a5000744c00564c005648004048003e4800883c005e3000463000802c00582000881c00801c00581c00561c00421c00301c00261c0018140018042c81212081211f81211e812120691d2c81192081191f81192769151469152c81112081111f81111e81112c6b012768e92068e92766e51f66e52750e52c78d52080d11f80d11d80d11f80cd1d80cd2868cd2768cd1768cd403eb1123eb10b3eb1083eb10710b1403ca53954a1342ca13408a145509d39509d403c9d34349d342c9d40089d3a089d39089d34089d403c9540249540189540089549108147108149107d403e75403c69440861343c5d3a085d284c59403c593434593a08593908594408553a08553908552b244d3a084d2b80492080491f80492c3e492010491f10493a084944083d40083d3a083d34083d4008393a08393908393408390588312f80312380311f802d2c3e2d1f102d40082d2080211f80212c5621399a1d2b801d211a1d181a1d131a1d44181d40181d2b101d281c11271c11151c11131c11121c1125161120800d1f800d0c8005009ae4008cb00078b00074ac0072ac0072a8008aa00072a000808000807c008078006878006868005058004c5800685000804800503800883000803000802c005620001a1c003010002e10002c10001e10001c1000161000740c00720c00700c00460c2081211f81211e81212081191f8119288d152081111f81111e81114888e92b88e90488e90706e94888e52b88e52a88e52888e50488e54d06e50706e54d02e54888e13576d11e60d11a60d11660d11460d14656b13c04b13504b13a02ad4456a94656a14456a13a029d483e81463e81443e81403e8148567d46567d44567d40567d445679405679342e592824592624592b4c49284c493a1849401049274a39281e392816393a8831440831400831284c2d40102d2b8021409a1d0d9a1d212e1d182e1d13241d3a0a1d390a1d40021d3a021d39021d184a11174a11164a110f4a110e4a110b4a113a880d39880d38880d235e0d3a020d3576093c68093b6809079a053a88053988050c8205009b000088e80088e40088e00078d00076d00090ac008cac0088ac0080ac008ca000685c006850005048004c4800503c004e38004a38009a3400823000502c004c2c00802000401c003e1c002e1c00241c007414007214004a10001810005e0c009a042b81212b87192887192b8119148715147f152b81112b61012961012761012561012061011f61011e61011d61011a61011661011261014d11014468e90568e94466e50566e54464e13c88d13b88d13080d11780d1140ad12954c13056a94356a149128547128548487934046943225128104926104928183d4a16394716392716392516394d18354d1035479a31418031284c314a9a2d479a2d274a2d26182d28102d26102d0b9a214018211f2c1d182c1d172c1d212a1d202a1d1f2a1d21281d20181d1f181d17181d12181d0d181d2524110c24112f800d23120d21120d2f020d0c80054d1005001c10004e2c001c2c009b1c0088d00088cc0088c80080c00086ac0060ac0086a000587c00487800805c007e5000864400883c009a30008030004c30009a2c004a2c004624004224005020004c20001a2000421c00401c00381c002c1c002a1c00281c00181c006814006614007410007210002410005e0c003408001004000604 28)) = true := by decide +kernel
private theorem cert_L0_R2_pm3012_BASE : ckA 10 272 0 7 3 80 0x97118711961176115711561147114611931173116311431192117211621132119301830173016301530143019201820162015201320191017101610131019720872096208620762057205620472046207320632097108710961086107610571056104710461093108310731063105310431092107210621052104210321063005300720062005200320091007100610051004100310021000612061302020203 [] [] [(2, 31, 0, 2, 29, 0), (3, 57, 0, 3, 56, 0), (73, 3, 30, 75, 3, 30)] (.R 951 0x3385392585392567392485250797192485190797093487094a8af1498af1476ef1466ef1056ef1046ef1498aed466ced4e84e14b84e10796dd478cdd3e8cdd3d8cdd058cdd3486dd4e84dd4d84dd4b84dd4784dd4684dd4384dd1484dd0884dd0784dd0584dd0484dd0384dd4a82dd4682dd0470dd2804dd2604dd3d8cd94684d94682d9426ed9416ed93e8cd53d8cd54684d54682d5426ed5416ed54262d54e7acd4e84c94384c9426ec90104c93e8cc53d8cc54684c5426ec53e6ac53d6ac5386ac5376ac5026ac53804c53800c54604b54602b5343eb14504b14602b14502b14202b13758a537589d34289943029930048d01048d1842891742891342892f5a852f5a812d5881263e812628813c048137048126547d37047d265075293275272a753d04713004712240694a1069420069284c65203e65293465272a653004592f5a552d40551f34551d34551934552f12552d1255420855420055203e51343251010a5143085142085134304d22304d21304d20304d27284d26284d4d104d43084d42084d284c4129344129343d27343d15343d28323d26323d14323d29203d28203d2236394d06390706392f5a35294e352d40352934352734352034351328351318354d10354d06354306352f06352d0635290635270635070635284c312832312632314d1a31271a31261a314d1031010a314d06314d9e290e12292f5a25243e252436252236252434251f3425222a252410252210251f10254b9a214a9a21479a21429a21294e212440212240212734212234212034211b34212432212232212028211f28211b28211328212422212222211f0e214b06214a06214206210e062122321d20321d1f321d1b321d18321d17321d1a101d19101d15101d14101d00101d170c1d1724191410152958112758111522111422111322111410114d0a11460a113c0a113c04114b9c0d499c0d469c0d429c0d079a0d39860d397e0d2f5a0d24360d22360d212a0d202a0d13280d101a0d0c1a0d2d120d1b120d15120d14100d040a0d4682094582094270093e70093d70092858092658092058091f58092246091c4609164609040209458c05468405458405427005027005326e053e66013d66014262010834010828010710013804010066940070100070080070000066000084e00084dc0084d00084cc0084c40084c00084bc00849400849000200c001c0c001a0c008404002004001a04008d08008d04008cd400324000323c002a38009a34003434002834003230003424002a24003420003220002a2000282000321c008c10002a0c00280c008c04009d24009724009718009318009314009708009308004c6c00406c004e68004c68004c64004e54004e50004c50004c40004e38004e34004c3400920c000a0c000a04009727009b2c00992c009b28009b1c009b0800529c00549800509800669400648c005a8000488000448000587c00407c005268003e6800526400506400426000425c00424c005240005040009a20009620002220009a1c00961c002418009a14008c14007814002214002210002010009a0c00960c004a080046080028000099360056a70054a300489600428e003a7e009d30009d2c009b2c009b28009928009728009d24009b1c009d18008f18009314008d14009b0c008f0c009d08009b08008f08008708008d04008cf8009cf40078ec0084e0007ae0007cdc007adc0070dc007ad80070d8006ed80086d00070c00070b40084b00068b0005ab00058ac0058a80058a4006ea00058a000589c008698006e98005898004a90005a8400488400448400588000428000406c004868003e68003a68003668006864005064004864004464003e64003a6400346400686000446000426000406000326000445c00425c00325c004c50003e5000325000404c002e48002e4400504000344000343c00323c003638004c34003434002034001c34003230002030001a30009e28009a28009628005a24003624001424009420008e20008420003e20003420003220002820002620002220001c20001a20001820001220009a1c008c1c00861c00841c00321c001c1c001a1c00101c008c14008414008610008410005810008c0c00860c00840c007e0c00100c000e0c000a0c007008006a08001408008604008404006e04005a04005804002a00001000009f3b00912a00891e00891a00891600810e00810a0081060074fe0074fa0074f60074f20074ee0072e3006ade006ada005cb7005cb3003c8200386f00386b00386700386300385f00163a00163600163200082a00082600082200081e009f34009d30009d2c009b2c00992c009b28009928009728009d24009724009b1c009d18009718009318008f18009514009314009114008d14009b0c008f0c009d08009b08009708009308008f08008d08008b08008708009504008d04008b04008900008cf8008cf4007cf40094f0008ef0008cf0008af0008cec008aec0078ec0086e4007ee4009ce00096e00084e0007ce0007ae00094dc0086dc0084dc0082dc007cdc007adc0078dc0070dc0084d80082d8007ad80076d80070d8006ed80084d40082d4007cd4007ad40074d40070d4006ed40086d00084d0006ed00084cc007ccc007acc006ec80066c80080c4007cc4007ac40070c4006ec4006ac40084c0007ac00070c00084bc007abc0060bc0060b80084b40070b4005eb4008ab00084b0006eb00068b0005ab00058ac0058a8006ea40058a4006ea00058a0006e9c00589c00529c008698007098006e98006898005898005498005098004e98008494006694009290008c90008490005e90004a9000648c00608c005c8c007888006e88005a88004888004688007884006e84006884005a84004884004484007680006c80006880005880004c8000488000448000428000687c00547c004c7c00487c00407c006874005274005074004e74004c74006070004670004c6c00486c00446c00406c005268004e68004c68004868004468004268004068003e68003c68003a68003868003668006864005064004e64004c64004864004464004064003e64003a6400366400346400686000446000426000406000326000445c00425c00325c006058004658004e54004454004254004054003e54003a54003454003254002c54006850004c50004050003e50003a50003650003250002a50009a4c00964c00684c00444c00424c00404c00304c002a4c00284c002e48004844004444002e44002a44002844002644005040004c40003440003240004e3c004c3c00343c00323c00303c002a3c00283c00263c00203c004e38002a38009a34004c34002a34002834002634002034001c34009a30002830002630002030001e30001a30009e28009a28009628001c28003424002a24001c24001424009a20009620009420008e20008420003e20003220002820002620002220001c20001a20001820001220009a1c00961c008c1c00861c00841c00301c002e1c00261c001e1c001c1c001a1c00181c00101c002e18002418000e18009a14008c14008414007814002214001814001014000e14000c14009a10008c10008610008410007810007010006e10005c10005810005210005010004e10004c10002010001e10001a10001810001610001010000a10009e0c009c0c009a0c00960c00940c00920c008c0c00860c00840c00520c004e0c00420c00400c002a0c00280c00260c00200c001c0c001a0c00120c00100c000e0c000a0c008a08008408008208007808007008006e08006a08006608006408006208006008005c08005a08005808005008004c08004a08004608004408000808009a04008e04008c04008a04008604008404007e04007804007204007004006e04006404005c04005a04005804005004004c04000a04000804000604000404006600006200003800003600003400003200002c00002a00002800000400 2 31 0 2 29 0 (.R 575 0x6898008490006e8800928400928000786c009668006068008664009654008640006e38006e3400720c005c0c002008001e08009a04001a040006041a952d15952d248525228525217925207725248519228519226ef12284dd3486994244913c10893c106d3c0e6d303869434c65432865302c55434c5138025142024d38024d431e41431841434c3d43183d374e39374c35434c313c0e213c361d39260d2e080d2608091308091008090f08090d08090c08091302094d26050d2605082605032605006e9c008698006e9800689800848800788400768000607000786c00946800605800945400724c00463400782000781c005c10002008001e080008080028040026041a79291579291a6f29218d25208d25227109217109207109077109218cf11b8cf1208ced2078ed077ce14d06dd371e9d37189d432699342699371e993718993842893c34853c3481307a7146406d307a593c345539864d34864d37203d02203d372035230835371e313c06213c1e1d2e4611259c0d3c200d37200d106e09044609148605138605009c94008c84007084008c80007080007a70007868006e68007a5800865000864c007840006e4000783c006e3c007c1c004610004a0c003204228525228519216f19206d190371090700f9206cf51600f51a6ef1087ce1037ce1216ee1206ce10402b9373a9d372a9d4302994e049503049504028d495a89465a89425a892752753d00714b0e6d3752693740693740554b0e55430e5143184d430e4d390e4d43084d3c50413750413c503d37503d39861d3c2a1d1330110c8605194c05144c05104c050d4c050c4c052e46053e62013d6201073601007cc4007ac40092b4008cb40084b4006ea40078a0006ea0006e84006e80006c80005274008c6c007868007a58007854009638008630007c2000861c00721c00441c00361c002a1c003010007c0c009c08000608004c040046042d85252185252085252d85192185192085192d7109077109087af9037af9286ef1216ef1206ef1206ced2d7ce12184dd2084dd4d08dd2084d93e04c53d04c53e00c53d00c54240b53732a53708a5373aa13732a13c08a13708a137289d37089d373a99372899431a99010a994308993708992932753d04714b0e6d46086d373e693c0869294e65373a654308653d0459373e554b0e553c0855373a51431a51430851010a4d4308414208413c084137084143083d3c083d37083d4b0e394308314208313708313c08213d06213c062139861d221c1d1b1c1d151c1d431a1d130e15291e11281e11181e11151e11141e114d18112718112618110818113d9c0d4e70090370090d86052364053e04013d0401009cf4009ce00092b4007cb4007ab0008484008480006e7c006e74005264004e6400523c004e3c008634007a2000702000701c00261c001c1c004c14009a10003610003410003210002010001e10001810007a0c00780c00700c007c08007a080064042185252085252185192085190309190309094e6ef5086ef5036ef5078cf1048cf14e6ee1086ee1076ee1036ee1387add1f68dd1d68dd1968dd1468dd387ad94958b53e04b53804b53d04b13c02a14e66954940854640854240854958814658814258812728754b0e693734652928652728654a1055294e5127284d4b0e4d284c3d29203d29183d27183d460835430835420835370835294e310e9a293c8e213836213c0a213c06210e9a1d37341d22341d1b341d15281d13281d3c0a1d2608151b4c111a4c11194c11104c110f4c110d4c110c4c114d1a11271a114d0611041a0d3c0a0d387a093e6e093d6e093c8c05328605073401008ef0008cf0008cec007cdc007adc007ad8009ccc0086c80092b0008cb00084b0006e68006e54005250004e5000524000503c004c3c009a38009634005230004e30004420003620002a2000401c00341c00281c007814004c10001a10130f2d2c8b252c85252c85192c6909216909206909136909476ef1466ef1056ef1466ced3e8cdd3d8cdd3484dd1a84dd1584dd3d8cd94e64cd4384c93e6ac53d6ac52f5a8137047538006d4b0e694234554a1055291051271051291a4128183d27183d26183d4d1a394d1039294e354b0e35439a31284c31271a312910312710310c9a21221c211b1c21151c2137062120321d1b321d1a321d22301d20301d222e1d201a1d1a1a1d141a1d131a1d0e1a1d2628110d281124120d22120d386201073201001e10005030003230001e30009cdc008edc008cdc008cd8007cd4007ad40084d0009cc80084c80070c4008ab00068b0005e84005a80008468009a34004e34009a30004c30004824004424005220004e20001c2000441c00321c00301c002e1c001a1c006e14007810002810006e0c003a08007c00007a00 3 57 0 3 56 0 (.R 257 0x3972549400d49200d4b1c0d00924000963800400c4984414948414b1439208c0d205e0d49420d2f180d008440004840005e30001c28008c0c00420c0c60bd0c4ebd2f609d304c9d2f4c9d302a9d2f2a9d30269d2f269d2f1a9d30189d2f7a993070993026992f26992f1a99301899104a912f60553028552f26552f1a553070513026513018512f844d30704d2f604d30184d30044d427041257041241a41248c352f6035244a353018352518352f84312f7a313070312570313d4c310e0429215e0d49480d461a0d3046091344091340090070c0007a9800709400929000608c00605400605000844c00704c00444c00404c007040008c34004a34008430007a30007030006030005e30005e0c00480c004a08004408001c081396e13d7099494491301a8d300e55384c51300e51420e4d380e4d300e4d2f0e4d220e4d200e4d381e41381841420241380241384c3d38183d4684353084352f84352584352484353d7031384c31420e31300e312f0e3142023138023130841d2f841d22841d20841d2f600d244a0d228409221a092506092206090e06090096e0007a98007098008c9000928800705000843400603400483400463400443400703000841c00701c00600c004a0c008408004008000608002004001804248d25228d252279250207094b1ae14b0ee13d58993d4099381a993d0499380299464491265881381a513810513802514b10394270354b103542063530063524063522063523043538103142701d4b361d381a1d30840d2f840d25840d24840d22840d21840d20840d0e9a094d6e09036e09265809134c09201a09131a09031a091318091050052632051432051032050c3205009adc005898008c8800788800966c00964c00703400962000702000840c006e0c00600c004c08001c08001a08001808005004003204226f194d06dd035cc14248bd0132a12c68990d048d3c36894b346d3034554b2a4d380635420235380235021a314b2a2138062138022142700d371a0d38020d0e6e090d6e090d2009032009261e09131e090c1e09089a05198605108605031a0500700c 73 3 30 75 3 30 (.LM 1 0x960c 3)))) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L0_R2_pm1012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 0 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 2, 0 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {0 + 2 - 1, 0 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 1 0 1 2 0 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 1 0 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k → Wc n (b p₂) false (1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k₁ → Wc n (b p₂) false (1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (2) k → Wc n (b p₂) true (0) (2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (2) k₁ → Wc n (b p₂) true (0) (2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (e) k → Wc n (b p₂) true (1) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm1012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm1012_R2_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm1012_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm1012_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 8) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (e) k₁ → Wc n (b p₂) true (1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 1) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_R2_pm1012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L0_R2_pm2012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 0 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 2, 0 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {0 + 2 - 1, 0 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 0 1 2 0 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 2 0 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k → Wc n (b p₂) false (1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k₁ → Wc n (b p₂) false (1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (2) k → Wc n (b p₂) true (0) (2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (2) k₁ → Wc n (b p₂) true (0) (2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (e) k → Wc n (b p₂) true (1) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm2012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm2012_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (k) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm2012_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 8) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (e) k₁ → Wc n (b p₂) true (1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 2) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_R2_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 7) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L0_R2_pm3012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 0 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 2, 0 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {0 + 2 - 1, 0 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 1 2 0 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 3 0 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k → Wc n (b p₂) false (1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k₁ → Wc n (b p₂) false (1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (2) k → Wc n (b p₂) true (0) (2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (2) k₁ → Wc n (b p₂) true (0) (2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (e) k → Wc n (b p₂) true (1) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_R2_pm3012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm3012_R2_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm3012_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (k) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_R2_pm3012_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 1) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 1) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 8) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (e) k₁ → Wc n (b p₂) true (1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 3) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_R2_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 2) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 7) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
set_option maxHeartbeats 800000 in
private lemma solve_L0_R2 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hce : 0 + 2 + 4 < e) (hr2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 2, 0 + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {0 + 2 - 1, 0 + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 + 2 - 1 < m) ^^ decide (e - 1 < m))) : False := by
  have Y := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 2) + 2) < 4 := by
    have := lt_lt (b x) (2 * 0 + 2); have := lt_lt (b x) (2 * (0 + 2) + 2); omega
  have my_lt : lt (b y) (2 * 0 + 2) + 2 * lt (b y) (2 * (0 + 2) + 2) < 4 := by
    have := lt_lt (b y) (2 * 0 + 2); have := lt_lt (b y) (2 * (0 + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (0 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b x') (2 * (0 + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (0 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b y') (2 * (0 + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hm1 : lt (b y) (2 * 0 + 2) + 2 * lt (b y) (2 * (0 + 2) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_R2_c1_0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0x962176215621462163219711871196117611571156114711461193117311631143119211721162113211930173014301620132017101610131012101972087209620762057205620472046207320632097108710961076105710561047104610731063109210721062103210930073004300920072006200320071006100310021000612061302020203 1) 1 = true ∧ ei (cd 0x962176215621462163219711871196117611571156114711461193117311631143119211721162113211930173014301620132017101610131012101972087209620762057205620472046207320632097108710961076105710561047104610731063109210721062103210930073004300920072006200320071006100310021000612061302020203 1) 4 = 0 ∧ b1 (cd 0x962176215621462163219711871196117611571156114711461193117311631143119211721162113211930173014301620132017101610131012101972087209620762057205620472046207320632097108710961076105710561047104610731063109210721062103210930073004300920072006200320071006100310021000612061302020203 1) 0 = false := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 2) + 2) ≠ 0 := by
    intro h0
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_R2_c0_nz
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x92003200210002020203 0) 1 = true ∧ ei (cd 0x92003200210002020203 0) 4 = 0 ∧ b1 (cd 0x92003200210002020203 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [h0]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x92003200210002020203 1) 1 = true ∧ ei (cd 0x92003200210002020203 1) 4 = 0 ∧ b1 (cd 0x92003200210002020203 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
  have hm2 : lt (b x') (2 * (0 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_R2_c2_1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 1) 1 = true ∧ ei (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 1) 4 = 0 ∧ b1 (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 2) 1 = true ∧ ei (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 2) 4 ≠ 0 ∧ b1 (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 2) 0 = true := by decide
      have heq8 : ei (cd 0x9621762156214621632197118711961176115711561147114611731163117211621173014301920182016201320171013101210197208720762057204720732097108710961076105710561047104610931073106310921072106210930073009200720062003200610021000612061302020203 2) 8 = 7 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * (0 + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
  have hm3 : lt (b y') (2 * (0 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_R2_c3_2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 0) 1 = true ∧ ei (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 0) 4 = 0 ∧ b1 (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 0) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 1) 1 = true ∧ ei (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 1) 4 ≠ 0 ∧ b1 (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 1) 0 = true := by decide
      have heq8 : ei (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 1) 8 = 7 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 2) 1 = true ∧ ei (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 2) 4 ≠ 0 ∧ b1 (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 2) 0 = false := by decide
      have heq8 : ei (cd 0x9611761156114611631162116201962076205620462063206210620032002100061206130202 2) 8 = 7 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (0 + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
  rcases (show lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 2) + 2) = 1 ∨
      lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 2) + 2) = 2 ∨
      lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 2) + 2) = 3 by omega) with hm0_1 | hm0_2 | hm0_3
  · exact branch_L0_R2_pm1012 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_1, hm1, hm2, hm3⟩
  · exact branch_L0_R2_pm2012 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_2, hm1, hm2, hm3⟩
  · exact branch_L0_R2_pm3012 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy' ⟨hm0_3, hm1, hm2, hm3⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near e hce hr2 hem full x y x' y' hxy hxy'
  exact solve_L0_R2 hn d b bd rev tri anti isl fit hce hr2 full hxy hxy'
