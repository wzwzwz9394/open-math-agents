import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
H4.R1.H3: 2 <= a, a + 5 < e, e + 1 = n - 2 (layout L2_M2_R1).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3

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



def FT : ℕ := 137438953471

lemma FT_tb (t : ℕ) : FT.testBit t = decide (t < 37) := by
  have : FT = 2 ^ 37 - 1 := by norm_num [FT]
  rw [this, Nat.testBit_two_pow_sub_one]

lemma lor_tb (a b t : ℕ) : (Nat.lor a b).testBit t = (a.testBit t || b.testBit t) := Nat.testBit_or ..
lemma land_tb (a b t : ℕ) : (Nat.land a b).testBit t = (a.testBit t && b.testBit t) := Nat.testBit_and ..
lemma xor_tb (a b t : ℕ) : (Nat.xor a b).testBit t = (a.testBit t ^^ b.testBit t) := Nat.testBit_xor ..
lemma shr_tb (a k t : ℕ) : (Nat.shiftRight a k).testBit t = a.testBit (k + t) := Nat.testBit_shiftRight ..
lemma shl_tb (a k t : ℕ) : (Nat.shiftLeft a k).testBit t = (decide (t ≥ k) && a.testBit (t - k)) :=
  Nat.testBit_shiftLeft ..

def cm (x : ℕ) : ℕ := Nat.xor FT (Nat.land x FT)

lemma cm_tb (x t : ℕ) : (cm x).testBit t = true ↔ t < 37 ∧ x.testBit t = false := by
  rw [cm, xor_tb, land_tb, FT_tb]
  by_cases h : t < 37 <;> simp [h]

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
  rv : ∀ p q, R p q → ∀ t, t < 37 → Z q p t = !(Z p q t)
  tr : ∀ p q r, R p q → R q r → R p r → ∀ t, t < 37 → Z p q t = true → Z q r t = true → Z p r t = true
  fl : ∀ p q, p < P → q < P → R p q → ∃ e < 36,
    ((∀ t, t < 37 → Z p q t = decide (e < t)) ∧ U.testBit (40 * (8 * p + m p) + e) = true ∧
      D.testBit (40 * (8 * q + m q) + e) = true) ∨
    ((∀ t, t < 37 → Z p q t = decide (t ≤ e)) ∧ D.testBit (40 * (8 * p + m p) + e) = true ∧
      U.testBit (40 * (8 * q + m q) + e) = true)
  ip : ∀ p q, p < P → q < P → im p q = true → 4 ≤ m p → 4 ≤ m q
  rl : ∀ a b t p q s, a < P → b < P → p < P → q < P → t < 37 → s < 37 →
    R a b → R p q → ex a b t p q s = true → Z a b t = true → Z p q s = true
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (5120 * i + 40 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (5120 * i + 40 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 37 ∧ st.testBit (5120 * i + 40 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 128) (hq : q < 128) (hx : ∀ s, x.testBit s = true → s < 37)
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

lemma en_tb {T k t : ℕ} (ht : t < 37) (h : T.testBit (40 * k + t) = true) : (en T k).testBit t = true := by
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

lemma un_tb {T r p c t : ℕ} (ht : t < 37) (hr : r.testBit c = false)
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

lemma ru_tb {A B e : ℕ} (he : e < 36) (h1 : ∀ t, A.testBit t = true → e < t) (h2 : ∀ t, B.testBit t = true → t ≤ e) :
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

lemma nw_lt {X Y t : ℕ} (h : (nw X Y).testBit t = true) : t < 37 := ((cm_tb _ _).mp h).1

lemma nw_up {X Y e t : ℕ} (he : e < 36) (hX : X.testBit e = true) (h : (nw X Y).testBit t = true) : e < t := by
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
  have Bt : ∀ t, (rd st j i).testBit t = true → t < 37 ∧ Z i j t = false := by
    intro t ht
    have a := S1 j i hj hi (C.rs _ _ hr) t ht
    have b := ((rd_tb _ _ _ _).mp ht).1
    rw [rv t b] at a
    exact ⟨b, by simpa using a⟩
  have At' : ∀ t, (rd st i j).testBit t = true → t < 37 := fun t ht => ((rd_tb _ _ _ _).mp ht).1
  generalize hX : ru (rd st i j) (rd st j i) = X
  generalize hY : ru (rd st j i) (rd st i j) = Y
  generalize w8 rm i = ri at *
  generalize w8 rm j = rj at *
  -- the conclusion from the two words and the two pairs of slot sets
  have fin : ∀ ri' rj' Fu Fd : ℕ, (∀ s, ri'.testBit s = true → s < 8) → (∀ s, rj'.testBit s = true → s < 8) →
      ri'.testBit (m i) = false → rj'.testBit (m j) = false →
      (((∀ t, t < 37 → Z i j t = decide (e < t)) ∧ Fu.testBit e = true) ∨
        ((∀ t, t < 37 → Z i j t = decide (t ≤ e)) ∧ Fd.testBit e = true)) →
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
  have l37 : e < 37 := by omega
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
  have b : ∀ a c d f s, (Nat.land (rd st a c) (rd st d f)).testBit s = true → s < 37 := by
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
        (Nat.blt t 37 && (Nat.blt s 37 && (df a b && (df p q &&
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

lemma hs_tb {a t : ℕ} (ht : t < 37) : (hs a).testBit t = decide (a ≤ t) := by
  rw [hs, land_tb, shl_tb, FT_tb, FT_tb]
  by_cases h : a ≤ t
  · simp [h]; omega
  · simp [h]

def p1 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 4 + 3 + 2 * (c % 2) else 3 * ei q 4 + 2 + c % 2
def p2 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 8 + 3 + 2 * (c / 2 % 2) else 3 * ei q 8 + 2 + c / 2 % 2
def p3 (q c : ℕ) : ℕ := bif b1 q 1 then 1 else 3 * ei q 12 + 2 + c / 4 % 2

def wd (q c : ℕ) : ℕ :=
  Nat.xor (bif b1 q 0 then FT else 0) (Nat.xor (hs (p1 q c)) (Nat.xor (hs (p2 q c)) (hs (p3 q c))))

lemma wd_tb {q c t : ℕ} (ht : t < 37) : (wd q c).testBit t =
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
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 36

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)

def pmTarget (pmCode : ℕ) (isAdj s : Bool) : ℕ :=
  bif Nat.beq pmCode 1 then (bif isAdj then (bif s then 2 else 0) else (bif s then 1 else 2))
  else bif Nat.beq pmCode 2 then (bif isAdj then (bif s then 3 else 0) else (bif s then 1 else 2))
  else (bif isAdj then (bif s then 3 else 0) else (bif s then 2 else 1))

def bad (S A pmCode q c : ℕ) : Bool :=
  bif b1 q 1 then
    Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) ||
    (!Nat.beq pmCode 0 && !Nat.beq c (pmTarget pmCode (Nat.beq (ei q 8) (A + 1)) (b1 q 0)))
  else
    ((aj S (p1 q c) (p2 q c) || aj S (p2 q c) (p1 q c)) || ((aj S (p1 q c) (p3 q c) || aj S (p3 q c) (p1 q c)) ||
      (aj S (p2 q c) (p3 q c) || aj S (p3 q c) (p2 q c))))

def M1 : ℕ := bits (fun t => !Nat.beq (t % 3) 2) 37
def M2 : ℕ := bits (fun t => Nat.beq (t % 3) 2 || Nat.blt t 2) 37
def mk (q : ℕ) : ℕ := bif b1 q 1 then M2 else M1

def df (Q p q : ℕ) : Bool :=
  !Nat.beq (Nat.land (Nat.land (Nat.xor (wd (cd Q p) 0) (wd (cd Q q) 0)) (mk (cd Q p))) (mk (cd Q q))) 0

lemma mk_tb {q c t : ℕ} (_hc : c < 8) (h : (mk q).testBit t = true) : t < 37 ∧ (wd q c).testBit t = (wd q 0).testBit t := by
  have ht : t < 37 := by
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

def is_ae (A E e : ℕ) : Bool := Nat.beq e A || (Nat.beq e (A + 1) || Nat.beq e E)

def im (Z A E Q p q : ℕ) : Bool := (fun a b =>
  !b1 a 1 && (!b1 b 1 && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Nat.blt (ei a 4) (ei a 8) && (Nat.blt (ei a 8) Z &&
      (Nat.ble (ei a 12) (ei b 12) && (Nat.blt (ei b 12) Z &&
        ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
          ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
            (!b1 a 0 || (!(is_ae A E (ei a 4) && is_ae A E (ei a 8)) ||
              (Nat.blt (ei b 12) A || ((Nat.blt (A + 1) (ei a 12) && Nat.blt (ei b 12) E) || Nat.blt E (ei a 12))))))))))))))))
  (cd Q p) (cd Q q)

def wn1 (A e : ℕ) : Bool := (Nat.beq e A || Nat.beq e (A + 1)) || Nat.beq e (A + 2)
def wn2 (A E e : ℕ) : Bool := (Nat.beq e A || Nat.beq e (A + 1)) || (Nat.beq e (E - 1) || Nat.beq e E)

def nx (A E q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) (A + 1) && Nat.beq (ei q 12) E)) ||
    ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) (A + 1))) ||
      (Nat.beq (ei q 4) (A + 1) && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) A)))))

def okc (Z A E q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) A && (Nat.beq (ei q 8) (A + 1) || Nat.beq (ei q 8) (E - 1)) else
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
  z1 : Z ≤ 12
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

lemma SL_tb (t : ℕ) (ht : t < 36) : (SL Z f).testBit t = sf Z f t := by
  rw [SL, bits_tb, decide_eq_true ht]; rfl

lemma ps_zero (Y : Lay n Z f κ) {t : ℕ} (ht : t < 36) (h : (SL Z f).testBit t = false) : ps n Z κ (t + 1) = ps n Z κ t := by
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
  lt fx (2 * a + 2) + 2 * lt fx (2 * (a + 1) + 2) = c0 ∧
  lt fy (2 * a + 2) + 2 * lt fy (2 * (a + 1) + 2) = c1 ∧
  lt fx' (2 * a + 2) + 2 * lt fx' (2 * (e - 1) + 2) = c2 ∧
  lt fy' (2 * a + 2) + 2 * lt fy' (2 * (e - 1) + 2) = c3

def PmFor (pmCode a e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  if pmCode = 0 then True
  else if pmCode = 1 then PmAt 2 0 1 2 a e fx fy fx' fy'
  else if pmCode = 2 then PmAt 3 0 1 2 a e fx fy fx' fy'
  else PmAt 3 0 2 1 a e fx fy fx' fy'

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
      pmTarget pmCode (Nat.beq (ei q 8) (A + 1)) (b1 q 0)) :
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

lemma Mm.rd (Y : Lay n Z f κ) {S A pmCode q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S A pmCode κ q g m) {t : ℕ} (ht : t < 37) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 36 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 36 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S A pmCode q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S A pmCode κ q g m) {e d : ℕ} (he : e < 36)
    (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    g d = (wd q m).testBit e ∧ g (d + 1) = (wd q m).testBit (e + 1) := by
  have b : ps n Z κ (e + 1) ≤ 2 * n - 1 := by
    have := ps_mono Y (show e + 1 ≤ 36 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 36 by have := Y.z1; omega)] at this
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


lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {a e A E q : ℕ} (hA : A + 2 < Z) (hE : A + 3 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (E - 1) = e - 1 ∧ κ E = e)
    (h : nx A E q = true) (h48 : ei q 4 < ei q 8) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z)
    (n1 : ei q 12 ≠ ei q 4) (n2 : ei q 12 ≠ ei q 8) :
    ¬ (b1 q 0 = true ∧ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ) = {a, a + 1, e}) := by
  have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
    intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
  rintro ⟨hs, heq⟩
  have mem : ∀ z ∈ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ), z = a ∨ z = a + 1 ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (κ (ei q 4)) (by simp)
  have m2 := mem (κ (ei q 8)) (by simp)
  have m3 := mem (κ (ei q 12)) (by simp)
  have e1 : ei q 4 = A ∨ ei q 4 = A + 1 ∨ ei q 4 = E := by
    rcases m1 with m1 | m1 | m1
    · exact Or.inl (iq (by omega) (by omega) (m1.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq (by omega) (by omega) (m1.trans kA.2.1.symm)))
    · exact Or.inr (Or.inr (iq (by omega) hE.2 (m1.trans kA.2.2.2.2.symm)))
  have e2 : ei q 8 = A ∨ ei q 8 = A + 1 ∨ ei q 8 = E := by
    rcases m2 with m2 | m2 | m2
    · exact Or.inl (iq h8 (by omega) (m2.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h8 (by omega) (m2.trans kA.2.1.symm)))
    · exact Or.inr (Or.inr (iq h8 hE.2 (m2.trans kA.2.2.2.2.symm)))
  have e3 : ei q 12 = A ∨ ei q 12 = A + 1 ∨ ei q 12 = E := by
    rcases m3 with m3 | m3 | m3
    · exact Or.inl (iq h12 (by omega) (m3.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h12 (by omega) (m3.trans kA.2.1.symm)))
    · exact Or.inr (Or.inr (iq h12 hE.2 (m3.trans kA.2.2.2.2.symm)))
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;> omega

def HasCode {N : ℕ} (n : ℕ) (b : Fin N → ℕ → Bool) (κ : ℕ → ℕ) (A : ℕ) (x y x' y' : Fin N) (q : ℕ) (z : Fin N) (m : ℕ) : Prop :=
  if b1 q 1 then
    if ei q 8 = A + 1 then
      if b1 q 0 then z = x ∧ m = lt (b x) (2 * κ A + 2) + 2 * lt (b x) (2 * (κ A + 1) + 2)
      else z = y ∧ m = lt (b y) (2 * κ A + 2) + 2 * lt (b y) (2 * (κ A + 1) + 2)
    else
      if b1 q 0 then z = x' ∧ m = lt (b x') (2 * κ A + 2) + 2 * lt (b x') (2 * κ (ei q 8) + 2)
      else z = y' ∧ m = lt (b y') (2 * κ A + 2) + 2 * lt (b y') (2 * κ (ei q 8) + 2)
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

lemma hc_std_m {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    {s : Bool} {u v k : ℕ}
    (h : b1 q 1 = false ∧ b1 q 0 = s ∧ ei q 4 = u ∧ ei q 8 = v ∧ ei q 12 = k)
    (hc : HasCode n b κ A x y x' y' q z m) :
    Wc n (b z) s (κ u) (κ v) (κ k) ∧ m = lt (b z) (2 * κ u + 1) + 2 * lt (b z) (2 * κ v + 1) + 4 * lt (b z) (2 * κ k + 1) := by
  simp only [HasCode, h.1, Bool.false_eq_true, ↓reduceIte, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] at hc
  exact hc

lemma hc_x {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 8 = A + 1 ∧ b1 q 0 = true)
    (hc : HasCode n b κ A x y x' y' q z m) : z = x := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte] at hc; exact hc.1

lemma hc_y {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 8 = A + 1 ∧ b1 q 0 = false)
    (hc : HasCode n b κ A x y x' y' q z m) : z = y := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte, Bool.false_eq_true] at hc; exact hc.1

lemma hc_x' {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 8 ≠ A + 1 ∧ b1 q 0 = true)
    (hc : HasCode n b κ A x y x' y' q z m) : z = x' := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte] at hc; exact hc.1

lemma hc_y' {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 8 ≠ A + 1 ∧ b1 q 0 = false)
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
    (∀ a b t, (a, b, t) ∈ L → a < P ∧ b < P ∧ t < 37 ∧ (R a b → Z a b t = true)) →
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
    {a e : ℕ} (hae : a + 3 < e) (hen : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))
    {A E : ℕ} (hA : A + 2 < Z) (hE : A + 3 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (E - 1) = e - 1 ∧ κ E = e)
    {pmCode : ℕ} (hpm : PmFor pmCode a e (b x) (b y) (b x') (b y'))
    {P Q : ℕ} {rmX : List (ℕ × ℕ)} {stX : List (ℕ × ℕ × ℕ)} {rlX : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {T : Tr}
    (hrmX : ∀ p mask, (p, mask) ∈ rmX → p < P ∧ mask < 256 ∧
      ∀ z m, HasCode n b κ A x y x' y' (cd Q p) z m → mask.testBit m = false)
    (hstX : ∀ u v t, (u, v, t) ∈ stX → u < P ∧ v < P ∧ t < 37 ∧
      ∀ z₁ m₁ z₂ m₂, z₁ ≠ z₂ → HasCode n b κ A x y x' y' (cd Q u) z₁ m₁ →
        HasCode n b κ A x y x' y' (cd Q v) z₂ m₂ → Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true)
    (hrlX : ∀ u v t p q s, (u, v, t, p, q, s) ∈ rlX →
      ∀ z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄, z₁ ≠ z₂ → z₃ ≠ z₄ →
        HasCode n b κ A x y x' y' (cd Q u) z₁ m₁ → HasCode n b κ A x y x' y' (cd Q v) z₂ m₂ →
        HasCode n b κ A x y x' y' (cd Q p) z₃ m₃ → HasCode n b κ A x y x' y' (cd Q q) z₄ m₄ →
        Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true → Zo (2 * n - 1) (d z₃ z₄) (ps n Z κ s) = true)
    (h : ckA Z f A E pmCode P Q rmX stX rlX T = true) : False := by
  have wnk : ∀ e1 e2, ((wn1 A e1 && wn1 A e2) || (wn2 A E e1 && wn2 A E e2)) = true →
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1} := by
    intro e1 e2 hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, wn1, wn2, Nat.beq_eq] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | rfl <;> simp [kA.1, kA.2.1, kA.2.2.1]
      · rcases h2 with (rfl | rfl) | rfl <;> simp [kA.1, kA.2.1, kA.2.2.1]
    · right
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      have he1 : e - 1 + 1 = e := by omega
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.2.1, kA.2.2.2.2, he1]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.2.1, kA.2.2.2.2, he1]
  have ex : ∀ r, okc Z A E r = true → ∃ z m, Mm n Z (SL Z f) A pmCode κ r (b z) m ∧ HasCode n b κ A x y x' y' r z m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr.2 with hr2 | hr2
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x, _, mm_x Y (i := a) (j := a + 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)
            (fun hp => by
              rw [hr2, t0, Nat.beq_refl]
              unfold PmFor at hpm
              rw [if_neg hp] at hpm
              split_ifs at hpm with h1 h2
              · subst h1; exact hpm.1
              · subst h2; exact hpm.1
              · rw [pmTarget, beqf.mpr h1, cond_false, beqf.mpr h2, cond_false]; exact hpm.1), ?_⟩
          simp [HasCode, t1, hr2, t0, kA.1]
        | false =>
          refine ⟨y, _, mm_x Y (i := a) (j := a + 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)
            (fun hp => by
              rw [hr2, t0, Nat.beq_refl]
              unfold PmFor at hpm
              rw [if_neg hp] at hpm
              split_ifs at hpm with h1 h2
              · subst h1; exact hpm.2.1
              · subst h2; exact hpm.2.1
              · rw [pmTarget, beqf.mpr h1, cond_false, beqf.mpr h2, cond_false]; exact hpm.2.1), ?_⟩
          simp [HasCode, t1, hr2, t0, kA.1]
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        have hne : ei r 8 ≠ A + 1 := by omega
        have hneE : E - 1 ≠ A + 1 := by omega
        have kE1 : κ (ei r 8 + 1) = e - 1 + 1 := by
          rw [hr2, show E - 1 + 1 = E by omega, kA.2.2.2.2]; omega
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x', _, mm_x Y (i := a) (j := e - 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.2.1) kE1
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x') (anti x' 0)
            (fun hp => by
              rw [show Nat.beq (ei r 8) (A + 1) = false from beqf.mpr hne, t0]
              unfold PmFor at hpm
              rw [if_neg hp] at hpm
              split_ifs at hpm with h1 h2
              · subst h1; exact hpm.2.2.1
              · subst h2; exact hpm.2.2.1
              · rw [pmTarget, beqf.mpr h1, cond_false, beqf.mpr h2, cond_false]; exact hpm.2.2.1), ?_⟩
          simp [HasCode, t1, hr2, hneE, t0, kA.1, kA.2.2.2.1]
        | false =>
          refine ⟨y', _, mm_x Y (i := a) (j := e - 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.2.1) kE1
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y') (anti y' 0)
            (fun hp => by
              rw [show Nat.beq (ei r 8) (A + 1) = false from beqf.mpr hne, t0]
              unfold PmFor at hpm
              rw [if_neg hp] at hpm
              split_ifs at hpm with h1 h2
              · subst h1; exact hpm.2.2.2
              · subst h2; exact hpm.2.2.2
              · rw [pmTarget, beqf.mpr h1, cond_false, beqf.mpr h2, cond_false]; exact hpm.2.2.2), ?_⟩
          simp [HasCode, t1, hr2, hneE, t0, kA.1, kA.2.2.2.1]
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hA hE kA h7 h1 h2 h3 h4 h5)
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
  have Zmax : 3 * Z ≤ 36 := by have := Y.z1; omega
  have top : ps n Z κ 36 = 2 * n - 1 := ps_top Y Zmax
  have le : ∀ t, t < 37 → ps n Z κ t ≤ 2 * n - 1 := by
    intro t ht; rw [← top]; exact ps_mono Y (by omega)
  have slot : ∀ e₀ < 2 * n - 1, ∃ e < 36, ps n Z κ e ≤ e₀ ∧ e₀ < ps n Z κ (e + 1) := by
    intro e₀ he
    by_contra g
    have : ∀ e, e ≤ 36 → ps n Z κ e ≤ e₀ := by
      intro e
      induction e with
      | zero => intro _; rw [ps_0]; omega
      | succ e ih =>
        intro h
        have ih' := ih (by omega)
        by_contra hlt
        exact g ⟨e, by omega, ih', by omega⟩
    have := this 36 le_rfl
    omega
  have dm : ∀ u, (8 * u + m u) / 8 = u ∧ (8 * u + m u) % 8 = m u := by
    intro u; have := m8 u; constructor <;> omega
  have main_fl : ∀ u v, u < P → v < P → pt u ≠ pt v → d (pt u) (pt v) < 2 * n - 1 → ∃ e < 36,
      (∀ t, t < 37 → Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t) = decide (e < t)) ∧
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
        rcases i12 with i12 | i12 | i12
        · rw [hs] at i12; cases i12
        · have u_mem : κ (ei (cd Q u) 4) ∈ ({a, a + 1, e} : Finset ℕ) := by rw [← hset]; simp
          have v_mem : κ (ei (cd Q u) 8) ∈ ({a, a + 1, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at u_mem v_mem
          have iu : is_ae A E (ei (cd Q u) 4) = true := by
            unfold is_ae; simp only [Bool.or_eq_true, Nat.beq_eq]
            rcases u_mem with h' | h' | h'
            · exact Or.inl (iq (by omega) (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq (by omega) (by omega) (h'.trans kA.2.1.symm)))
            · exact Or.inr (Or.inr (iq (by omega) hE.2 (h'.trans kA.2.2.2.2.symm)))
          have iv : is_ae A E (ei (cd Q u) 8) = true := by
            unfold is_ae; simp only [Bool.or_eq_true, Nat.beq_eq]
            rcases v_mem with h' | h' | h'
            · exact Or.inl (iq i7 (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq i7 (by omega) (h'.trans kA.2.1.symm)))
            · exact Or.inr (Or.inr (iq i7 hE.2 (h'.trans kA.2.2.2.2.symm)))
          rw [iu, iv] at i12; cases i12
        · have k_mem : k ∈ ({a, a + 1, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at k_mem
          rcases i12 with hlt | ⟨hgt, hlt⟩ | hgt
          · have : κ (ei (cd Q v) 12) < a := by rw [← kA.1]; exact Y.inj hlt (by omega)
            omega
          · have : a + 1 < κ (ei (cd Q u) 12) := by rw [← kA.2.1]; exact Y.inj hgt (by omega)
            have : κ (ei (cd Q v) 12) < e := by rw [← kA.2.2.2.2]; exact Y.inj hlt hE.2
            omega
          · have : e < κ (ei (cd Q u) 12) := by rw [← kA.2.2.2.2]; exact Y.inj hgt (by omega)
            omega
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


lemma lay_of {n Z f : ℕ} {l : List ℕ} (hl : l.length = Z) (h : 0 < Z ∧ Z ≤ 12) (g : Gd l f) (h0 : l.getD 0 0 = 0)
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



private theorem cert_pm_L2_M2_R1_m1 : ckA 10 33 2 8 0 21 0x943154319421542143211431142104310421942084205420932083204320143014200430042003220323 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 9 0x280400240400265200224a00264000224000203c001a3e001a00 1) (.LM 13 0x604000a0f000c1400240400224a00224000203800121800183a001427001628001800001600 1)) (.LM 9 0x604000404000a0f00080b000c14000c10000e1b00101c001000 1)) = true := by decide +kernel

private theorem cert_pm_L2_M2_R1_m0 : ckA 10 33 2 8 0 7 0x9320832043201320032003220323 [(0, 12), (1, 254)] [] [] (.LM 6 0x80c000a1300040e000c14000404000c00 3) = true := by decide +kernel

private theorem cert_pm_L2_M2_R1_2_m2 : ckA 10 33 2 8 0 51 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 [(0, 251), (1, 254), (2, 2)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 42 0x2b50952b4e9500569c004e940050940056a0005aac005eb70060bc0064c000640c000e0c00181f001e3000363c1b243d00100c001a2300203400364000386c00243c0052ae004c9e003a73001c3e005298004c8c003c74001c2400449600408e000826003e78003648002648004408003e08005004000804004000002600 37 43) (.LM 21 0x5094004e940056a000549c005aac0058a8005eb7005cb30052ae004c9e0060bc0060b8005298004c8c00449600408e0062c000620c004408005004004000 37)) (.LM 25 0x100c000e0c000c0c000a0c001a2300181f00161b001417002034001e3000202c001e2800244000243c002a48002e57001c3e00305c001c24000826003460002648003408000804002600 3)) (.LM 28 0x100c000e0c000c0c001a2300181f00161b002034001e3000202c00244000223c00620c0062c00060b8002a480028440058ba002e57002c530058a800549c004e9000305c003058004292003260004208003208 3)) = true := by decide +kernel

private theorem cert_pm_L2_M2_R1_2_m3 : ckA 10 33 2 8 0 25 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 [(0, 251), (1, 254), (2, 253), (3, 4)] [] [] (.LM 24 0x816000c1400080c000e1800300c00260c00305c002e5800264800244400101c002a5a002046001223002a5000203c002838001e38001c34001424001836001628001808001608 5) = true := by decide +kernel

private theorem cert_pm_L2_M2_R1_3_m2 : ckA 10 33 2 8 0 48 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 [(0, 247), (1, 254), (2, 6)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 3 1 (.L 39 0x284a89284889005090004888004a880050940054a00058ab005ab0005eb4005e0c000e0c000c0c00161f00141b001c2c001a28002e38002e3400325c004ca2004692003467001836004c8c004684003668001820003e8a003c8600082200386c00305c003e08003808004a04000804003c00003000 34 40) (.LM 21 0x4a88004888005094004e900054a000529c0058ab0056a7004ca2004692005ab0005aac004c8c004684003e8a003c86005cb4005c0c003e08004a04003c00 34)) (.LM 28 0xe0c000c0c000a0c00161f00141b001217001c2c001a28001c24002038001e34005c0c005cb4005aac00244000223c0052ae00284b00264700529c004e90004880002a50002a4c003a82002c54003a08002c08 3)) = true := by decide +kernel

private theorem cert_pm_L2_M2_R1_31_m3 : ckA 10 33 2 8 0 25 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 [(0, 247), (1, 254), (2, 253), (3, 4)] [] [] (.LM 24 0x816000c1400080c000e1800300c00260c00305c002e5800264800244400101c002a5a002046001223002a5000203c002838001e38001c34001424001836001628001808001608 5) = true := by decide +kernel

private theorem cert_pm_L2_M2_R1_32_m3 : ckA 10 33 2 8 0 30 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 [(0, 247), (1, 254), (2, 251), (3, 2)] [] [] (.LM 33 0x2840002640002e50002c4c00325c00305800366700346300386c003868003a70003a0c000a0c00080c000e17000c1300101c001018001220001424002a5e00244e00162b002a4800244400182c001e46001c42001a30001c08001a08002804001e00 16) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm2012_R0_pos3 : ckA 10 32 2 8 1 17 0x97308730683058308430932083204320183018201320082003200722072303220323 [] [(5, 0, 12), (0, 7, 12)] [] (.LM 21 0x16200b0e210b0021080a01001014001420001828001a30001c37001e3800161c00122e00203c00101c001218000e14000c10000a0c002008000804001600 8) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm2012_R0_pos1 : ckA 11 66 3 9 1 19 0xa8409840794069409540a4309430543029402930243019401930093004300832083304320433 [] [(5, 0, 15), (0, 6, 15)] [] (.LM 36 0x14180a0019061a01001a18001400000c000d0e190a1a01060e01001a28001a1c000e000d12290d001d0d1219070a01000e1400141f001828001c30001e38001a24001a0000203f001636002240001424001620000a26000822002444001218000e18000a0c002408000804 6) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm2012_R0_pos2 : ckA 11 65 3 9 1 18 0xa8409840794069409540a430943054302940293024301930093004300832083304320433 [] [(6, 0, 15), (0, 8, 15)] [] (.LM 22 0x18240c10250c0025090c01001218001624001a2c001c34001820001e3b00143200203c00141c000a22000a1a00081e002240001220000a0c002208000804001800 9) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm2012_R0_pos0 : ckA 12 133 4 10 1 20 0xb950a9508a507a50a650b540a54065403a503a4035402a502a401a400a4005400942094305420543 [] [(6, 0, 18), (0, 7, 18)] [] (.LM 37 0x161c0b001d071c01001c1c001600000e000e101d0b1c01071001001c2c001c200010000e142d0e00210e141d080c01001018001623001a2c001e3400203c001c28001c0000224300183a002444001628001824000a2a000a1a00082600264800141c00101c000a0c002608000804 7) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm2012_BASE : ckA 10 33 2 8 1 31 0x9821972187216721572174217321173107319730873068305830943084309420842093208320732043201830182013200830082003200722072303220323 [] [] [(0, 8, 12, 0, 5, 12)] (.R 55 0x1e0635112031111e31112025111e250f18250d10250d10150b1801081801000c0c00121b001824001820002030002024003a0c003a7000386c002440001e30001a30001c2c00182c001a20001a0c001a0000180000346e00264b00143600142e00346400326000305c00284c00182000122000141c002c5e000a2200081e003c74002a5000224000223c001e38001014000c14003c0c000a0c002c08002a08000804001e00 0 8 12 0 5 12 (.LM 36 0x1214090015051a01001a14000a000d0c15050c01001a18000c000d001906060100060003220103160100220c00160c0316450b3a0d003a2c0b3c75111c2d1e182d111a01002238002234003c300012001116391112351e1a3111182d091a01003c34002230002224001a24 5)) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R0_pos3 : ckA 10 32 2 8 2 25 0x9431543198218721682158218421542193214321143104319730873068305830843083201830182008200722072303220323 [] [(4, 1, 2), (1, 5, 5)] [] (.L 33 0x180c05003004000c04182005060a05060805000c10000e1800304000244000101c00264800122000284f001427002a50001628002e6200224a002c54002e3c00223c001e38001c3400182c003018000c14002c0c00080c001808002004000804001a00 1 24) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R0_pos1 : ckA 11 66 3 9 2 26 0xa5416541a93198317931693195316531a431543125410541a8409840794069409540943029401940193009300832083304320433 [] [(4, 1, 2), (1, 5, 5)] [] (.L 34 0x190c05003204000c04192205060a05060805000c10000e1b00101c00324400264400122000284c001424003066002a5300244e00162b002c5400304000244000203c00182c001c3e002e58001a30003218000c14002e0c00080c001a08002204000804001c00 1 25) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R0_pos2 : ckA 11 65 3 9 2 26 0xa5416541a93198317931693195316531a431543125410541a8409840794069409540943029402930193009300832083304320433 [] [(5, 1, 5), (1, 6, 8)] [] (.L 34 0x190e05003204000e04192205070c05070a05000e1400101c00324400264400122000284c001424003066002a5300244e00162b002c5400304000244000203c00182c001c3e000816002e58001a3000321c000e18002e0c00080c001a08002204000a04001c00 1 25) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R0_pos0 : ckA 12 133 4 10 2 27 0xb6517651ba41a9418a417a41a6417641b541654136510651b950a9508a507a50a650a5403a502a502a401a400a400942094305420543 [] [(5, 1, 5), (1, 6, 8)] [] (.L 35 0x1a0e05003404000e041a2405070c05070a05000e1400101f001220003448002848001424002a5000162800326a002c5700265200182f002e58003244002644002240001a30001e4200081600305c001c3400341c000e1800300c00080c001c08002404000a04001e00 1 26) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R1_pos3 : ckA 10 1 2 8 2 44 0x98719431843174316431543198218721682167215821572184217421932173216321532143211731143108310731043197309430843054309720872068205820842083205320432018201320082003200722072303220323 [] [(2, 33, 7), (35, 2, 7)] [] (.LM 95 0x464c232c4d23124d002c4c002624161e4d163a3d130425091e09004658003a58003a3c004624001e24002c082304591d023d2304250f0425163e09004608003e08001208001e041d043d233a091f3a090902090f5605095405023a05003a0800560400540423044d1d42090942091f38092b3a052a3a05005674005474003e74003e7000427c004674001e080046870054a40052a000509c004e9800488c004688004480004078003c7000386c003668004c6400346400386000325c00563c001e38001c34001a3000182c00162800422400202400122000141c001018002a6200285e002243000a1e00081a004a90004274003e5800244400263c005424004a0c000a0c003808002c08002a08002608003a04000804002800002400 19) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R1_pos1 : ckA 11 65 2 9 2 37 0xa4315431a92198217921692159219421a3218321432118311431093108310431a8309830a43094305430a820982079205920942093205320432019201320092003200822082303220323 [] [(2, 30, 7), (31, 2, 7)] [] (.L 96 0x1f1a25003e34001a241f2e351728350d2825002e50002824171e5117383d140425140225091e09003e5c00385c00383c003e24001e24002e080028041f045d1c023d1f04250f0425173a09141e05003e08003a08001208001e041c043d01043d1f38091d38090902090948050238050038080048041f3a71141c351f04351c3c09093c091d36090d2609243805004870003a70003a6c001e08003c74002838001e38002634001c3400469200407f00407b00346e00183600428000466800366400346000182c001628003c2400202400122000141c001018002c66002a62002243000a1e00081a004484003e74003c70003a5c00284c00244400283c00482400440c000a0c003608002e08002c08002808002608003804000804002a00002400 9 31) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R1_pos2 : ckA 11 33 2 9 2 37 0xa981a4315431a92198217921782169215921582194218421a3218321432118311431093108310431a830a820982079205920942093206320432019201320092003200822082303220323 [] [(2, 29, 7), (31, 2, 7)] [] (.L 90 0x1f2025003e400020241f2641100425091e09002640003e24001e24131e4113303d1f04250f0425003e4c00304c00303c0026080012081f044d18023d093a09133409003e08003a08003408001e0418043d1f30091d30091a30090902090f48050946050230050030080048040046041d34611f0441183a091a2e09243005233005004860004660003e6000346000345c001e08003e7800386800483c001e38001c3400448e003e7300367a002c5e00183600102600407c00366400325c004458002e54002c5000182c00162800141c001018002456002252000a1e00081a004280003a68003a6000344c00203c004624003a2400420c000a0c002e08002608002408002008003004000804002200 9 31) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R1_pos0 : ckA 12 161 2 10 2 35 0xb4315431ba21a9218a217a216a215a21a421b32193214321193114310a3109310431b930a930b920a9208a205a20a420a320632043201a2013200a2003200922092303220323 [] [(2, 28, 7), (29, 2, 7)] [] (.LM 96 0x1a240d3a250d2225003a340022241d2835142235110425091e09002844003a24001e24141e4514323d1d04250f0425110225003a5000325000323c0028080012080022041d045119023d093809143409111e05003a08003808003408001e0419043d01043d1d32091c32091a32090902090944050232050032080044041d34651c3465111c351d04351938091a30090d2009223205004464003464003460001e08003668002238001e38002034001c3400428a003c77003c6f002e62001836001026003e7800425c003058002e5400182c00162800141c00101800265a002456000a1e00081a00407c003a6800386800386400345000224000223c00442400382400400c000a0c003008002808002608002208002008003204000804002400 9) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R2_pos3 : ckA 10 1 2 8 2 31 0x9431843174316431543198218721682158218421932173216321532143211731143107310431943084306430543053204320132003200722072303220323 [] [(1, 8, 12), (9, 1, 12)] [] (.L 44 0x80e0500101c000e0408021d073c05003c04000e041e2805071205003c50002a50002c54002e5b003c74003a7000386c00366800305c002a4c00264800244400344000224000263c00203800121c000e18000c14001a3e00183a001427001423000816003260001628003c1c00320c001a08002804001204001004000804001800001600 1 8) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R2_pos1 : ckA 11 65 2 9 2 23 0xa4315431a92198217921592194215421a321432114310431a4309430643054305320432013200320082203220323 [] [(1, 7, 12), (8, 1, 12)] [] (.L 36 0x70c05000e18000c04070219062c05002c04000c04161c05061005002c38002038002240002a5a002447001e42002648002a34001e34001a30001018000c14000a1000163200122300121f00061200284c001424002c18002808001c04001004000e04000604001600001400 1 7) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R2_pos2 : ckA 11 33 2 9 2 34 0xa4315431a92198217921592194215421a321432114310431a830983079305930a43094308430743064309320832073206320432019201320092003200822082303220323 [] [(1, 13, 12), (14, 1, 12)] [] (.L 60 0x91c05091a05001c24001a240e1e250f14250d0225001e280012040f202910162909420500202c00420410182d213205091c0500426400366400203000386c002440001c24004086003a7300346e00264b00102e00102a001026003c7400406000346000305c00284c00181c001018002c5e00203f00203b000a1e00081a003e78002a5000224000203c001e3800182c001628004224001424003e0c000a0c002a08003204001c04001a04000804002c00002200 1 9) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_R2_pos0 : ckA 12 161 2 10 2 26 0xb4315431ba21a9218a215a21a4215421b321432114310431b430a430743064305430632043201430132004300320092203220323 [] [(1, 10, 12), (11, 1, 12)] [] (.L 54 0xa10110014200010100a02210816110016100014100010040b12110a12110b02110832050432050012100032040a0211090211192205081605091405003244002644000804000c1300284c001620000e18003066002a5300244e000e22002c5400304000244000203c00121c000e14001c3e00182f001827000616002e58001a30001624001424003220003210002e08002204001604001404000604001c00001a00 4 10) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3012_BASE : ckA 10 33 2 8 2 68 0x98719731873167315731943174315431982197218721682167215821572194218421742154219321732143211731143117210731043197308730683067305830573094308430743064305430972087206820672058208420542083207320632043201870183017301430182014201320087008300730043008200720042003200722072303220323 [] [] [(7, 1, 2, 14, 1, 5), (31, 1, 12, 30, 1, 12), (2, 54, 7, 2, 56, 7)] (.R 575 0x1e60f91760f91e60d11e60cd3e66c10866c13e5aad341485051485301081330281300281300275303c5d3010552540511f40511e4051301051301041346629056629301025307c211f40212028212028052110052010051610051510051410051110051010050e1005071005051005007ccc007cc0007cb4006ca0006078004054004050004040006628004024006c20006620004020003a04002c04002a040028040022040020040012040010043e02cd1e66c13e02c13e66b53e02b53e02ad3668a13068a1341a5d2844592742552042551e4255204251212a513002512042413360293302292742252042253302252042212112213602213302213002212b86051d8605218405167c05157c05147c05117c05107c050f7c050a7c05097c05087c052b60050066b40060ac007ca00068a000848400667800506c00685c004458004254004250004240002e34006028004224004220001008008604008404007c040972dd1e0acd3466c13e66b53360b5335eb5305aad015aad3e04a13704a13404a13004a1284e854212853302813302792804751e0475284e6d1e4e6d28386d341a5d274259224259272a59274255212c552540511f4051212c512838491e3849173849212a41212241173c3517183528382d1e382d17382d340629300629274225272a25212a25211425370c252114210e0a213774193474193302191e1a150a10150910150e0e1530680d3e6609346609306609086609375e09335e091b4e090b3a090674053666054360054260053e60052d60050e060500422800842400722400140c00120400222b0020270060b4002c44002a44002a40002840002c38002a24002a180086c00084c0007cc00070c0006cc00066c00066bc00385c004258004254004054007050004050004244004040004228008424004024007c20006c20006620003c20001420001220007418003a08007404006604001004001e230085040083000074e40074dc0072dc0070dc0074d0006cd0006ccc0068cc006cc80066c00066bc004884004680007c78006878008674005674005070003c70003a70004e6c003c6c00386c00365c007c58005058004458007c54004e54004254003654002c54007c50004050003650002c50002a50007c44002a44007c40002840007c3c00263c006834002e30007c28007c24007c20007c18006e1800681800661800681400661400680c006804007f020078fa0070db006ade0062d20062ce0062ca005cbe004c93004a8f00326e00265a002656002652007ef40072e00074dc0072dc0074d0006ac8007abc006ebc0064bc0078b80062b80060b4005eb4005cb0004e98004e94004e84006080005080004e80006078005078004e78004a78003c74003c70003c6c003c68003260003c5c004e58004258003058003c54003c50003c4c003c48004244003c3c002c38002238003c34003c30002630001e30001a30003c2c003c10003c08005a04004204004004003e04003c040054b60052b200428300427f00427b000e3a000832008504008300007ef40076e80076e40074e40072e00074dc0072dc0070dc007cd00074d0006cd0007ccc006ccc0068cc006cc8006ac80086c00084c0007cc00070c0006cc00068c00066c0007abc006ebc0066bc0064bc0062b80060b4005eb4005cb00086ac005aac006ea00060a000509c004e98004e94005088005084004e84004884004484006080005080004e80004a8000468000428000407c006078005078004e78004a78004278004078008674005674005074003c74005070003c70003a70004e6c004a6c003c6c00386c003c68003668003260003c5c00385c00365c00345c007c58004e58004258003058007c54004054003c54003654002c54007c50007050003e50003c50003650002c50002a50005048003c48003848002e48007c44004244002c44002a44007c40004040002a40002840002240007c3c00263c002c38002238006834001e34003c30002430001e30001a3000502c003c2c003a2c00382c002e2c00242c007c28004228008424007c24007224004024002a24002024001424007c20006c20006620002c20002a20002820002220002020001c20001620001420001220001c1c00101c007c18007418006e18006818006618004018003c18002a18001218006814006614001c14001a14001414001214001014000e14000c14003c1000181000161000840c00760c00740c00680c001c0c00140c00120c000e0c000c0c006e08006008005e08005408005008004e08003c08003a08002408001608008604008404007c04007404006c04006804006604006004005a04004204004004003e04003c04001c04001804001004000e04000c04000a04000804000604005200004400 7 1 2 14 1 5 (.R 109 0x4e80005058004e58003654005050004e50003c50003624006618001214003e04142aa1282a81272a81282a59272a59284e551b4e551e6051272a510566251b4e25272a253340193312191f2805006680005054004e54006050006624002804336081283c55273c55304051336025304025144005006080003c54004004302a81302081301281307c551e7c55306855344255302055301255307c41306841344241301241307c253068253442251e7c193e1219094215202a05202005006884007c54006854007c40006840007c24006824004214002a040020043402853e02553402553e02413402413e0225340225210215154205104205094205004204212c0521220500607000606c002c040022041b38c13e5675303a71161c05111c051f1005007cd0007cc0007cac006884006074007c5c003e50003e20004214000c14001c04000a04 31 1 12 30 1 12 (.R 181 0x3850093650093636093624093616090070a0006ca0006c6c006c48006c2c386ea13860a13660a13828a136606d30506d36106d366049303849301649361049301049307c2d36602d30382d36102d30102d386009366009006ea00060a000607000606c005050006048007c2c00602c0036200024200016200060083774a13068a1303aa13712a1370ca1307c7530047530687134507130686d34506d08506d28405128365130684934504908504930682d3e502d34502d08502d287c21283c21280a21286815283c15306809007ca00074a00068a0005080005078007c7400687000686c003650006848007c2c00682c0050240050200036200024200050180050140068083e3ca13a3ca1343ca1063ca13a0ca1370ca1282a813a6879286879283a792804791e7c753e0475343c71342e71343c6d34346d342e6d343c69342e69343c5d284255284e511b4e511b4a51342e49341849343c31342e313e2e2d342e2d3e082d34082d284225282a25280a25283c211b3c21123c210b3c211e6819282a19280a191e0a19283c15063c153e3c11343c113e2e11342e111718111702111e68093e3c09343c091e1009006814001a17001e34001014005084007c78006878007c5c00685c005054004e50004a50003c3c002e30003c20003c18003c14002e04282c852828813e02793402793e025d34025d284e59283655274051253c511b3c511e023d1702312836251e02211e66191e0215170211173c05003c04 2 54 7 2 56 7 (.LM 1 0x7008 2)))) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R0_pos3 : ckA 10 32 2 8 3 21 0x973187316831673158315731843174315431932173214321183114311821043108210722072303220323 [] [(0, 4, 12), (6, 0, 12)] [] (.LM 27 0x1000080c01080801001010001620001420001c2c001a28002038001e3400244300223f00264800264400183a00122a00284c00182400121c001018000e14000c1000280c000808001604000c00000a00 0) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R0_pos1 : ckA 11 66 3 9 3 43 0xa84198417941784169416841954185416541a431843154312941254119411931094105410931a840984078406840a540954085406540a930983079306930953094308430543028402430084004300832083304320433 [] [(0, 24, 15), (27, 0, 15)] [] (.LM 98 0x341c0712691a30251a2c1d1a241d003448003024002c1c0938611a144916141d003428002c28002428003824093671160e29120e291a042916121d003624002c2400241c0014080226291a12291624251c20251a20251620251b002512161d12121d0b121d132e09003860003408003c73003c6b00427800407800141c004884004680002628001628001624002e08004c90004a8c002e58002c5400182c00242400120000509b004e97004492003e82002856001a3300102a0010260052a000529c00447c003e74002844001c3400222400202400121c001018003276002443000a1e00081a0054a400386c003460003458002e4c002c48002648003840003440002c40001e3800242c00142400540c000a0c003008001e08004204000804003200002600 7) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R0_pos2 : ckA 11 65 3 9 3 22 0xa84198417941784169416841954185416541a431843154312941254129311931054109310832083304320433 [] [(0, 6, 15), (7, 0, 15)] [] (.LM 28 0x1200090e01090c01001218001824001624001e30001c2c00223c002038002647002443001a3e00142e00284c002848001a28001420000e00000a2200081e00081a002a5000121c002a0c000808001804000a00 0) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R0_pos0 : ckA 12 133 4 10 3 56 0xb951a9518a5189517a517951a65196517651b541954165413a51395136513a412a512a411a410a51095106510a41ba50b950a9508a5089507a507950b650a65096507650ba40a9408a4089407a407940b640a64096407640a540954065403a5039503540095005400942094305420543 [] [(0, 37, 18), (38, 0, 18)] [] (.LM 408 0x4e20273221273021272821270e21272a1d27281d14241d004e64004e60004e54004e50003220002820004e1c00241c074c9d271e65271c65271665271661271461271455271451273c3927482d19302d193021140e21270c2126281d12281d14141d270c1d004e78004e50004c50004e3c003c3800482c00302c004e28002a28002828003020004e1c004c1c002a1c00281c004e18000e18004c001e4c9d144c9d0a4c9d074c9d064c9d261479271c61261451271c3d27003d2740391e14391e0e3927402d24402d18142d180e2d24042d273c29263c29153c29143c291e3029181421180e21153c1d143c1d1e301d26141d1e141d261419071419260019264e01061a01004e3800403800482c00402c004c28003c2800302800301c001c1c004c18001a18001418001018001608004e00001a00000c00262a79262879260079273e65273a61273861270455262a5127003d1e3039202a3927143920143906183520322d02322d202a2d24142d20142d180e2d1e3029272c29242c29202c291e2c29142429181c290612292600291916211816211416210a1621180e211e301d181c1d14161d0e161d18141d12141d0e141d26121d15121d14121d0a2c19081619260019274a09193e090b2a09191e09274a01264a01274601264601063e011e30010d1e010618010d14010c1401004e94004e80004880004e54004e18004e0800480800460000569f00569300548f005cac005aac005aa8003c58003c5400162000161c0016180062b80060b4004e80004880004078003c74003c54001e3800322c00302c001c2c001c28003e08001e08003e00001e00003676001c3e0066c40064c0005aac004e7c004e78004c78004078003e78004e74003c70003a70003c60003860003660004c50002a50002848003238002a3800223800322c002a2c003028002828001c2800162800142000121c001818001218001608001400006acf0068cb005ec6005ec20058b600347200264700204a00122e00122a006cd4006cd0005eb00058a40056a0004c9400345c004e58004858004058003c5800284c002848002034002c3000282c002e28002c28002828002428001a28001828002c2400142400161c00141c00121c004e18002c18001218001018000e18000c000044a60042a200429a00429600305f00305b000a1e00081a006ed8006cd4006cd00066c40064c00062b80060b4005cac005aac005aa80058a40056a0004e98004e94004c94004e90004e8c004c8c004e80004880004e7c004e78004c78004078003e78004e74003c74004e70003c70003a70004e64004064003e64004e60003c60003a6000386000366000326000345c004e58004858004058003c58004e54004c54004054003c54004c50003c50002a5000284c00284800323c003c38003238003038002a38002238001e38002034001e34002c30001a3000302c002a2c00282c001c2c004c28002e28002c28002a28002828002428001c28001a28001828001628004c24002a2400282400142400302000282000162000142000241c00161c00141c00121c00101c004e18003e18002c18001018000e18006e0c000a0c004e08004a08004808004608004208004008003e08002a08001e08001608005c04000804004e00004c00004a00004600004400003e00003c00003200003000001e00001a00001800000c00 8) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R1_pos3 : ckA 10 1 2 8 3 25 0x8431743164315431942184217421642154219321432114310431943084306430543053204320132004300320072303220323 [] [(1, 8, 12), (9, 1, 12)] [] (.LM 58 0x1e080f30090f100900303c00100818083d0f0e110f0e09080c09001e1c0010180f281d14121d0f021d080e1907100500282400101c1410250f282108021d002820000e0414022514022107120500280400305c002e58002c5400284c002648002444002240002a38002038001c3400121c000e18000c1400183600142700142300061600283c001628001220003010000e10003008000e08000c08001e04001204001004000604001800001600 2) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R1_pos1 : ckA 11 65 2 9 3 20 0x94315431a4215421a321432114310431a43094306430543053204320132004300320082303220323 [] [(1, 8, 12), (9, 1, 12)] [] (.LM 53 0x1e080f26090f100900263c00100813083d0f0e110f0e09080c09001e1c0010180f221d11121d0f021d080e1907100500222400101c1110250f222108021d002220000e0411022511022107120500220400244e002046002438002038001c3400121c000e18000c1400183600142700142300061600223c001628001220002610000e10002608000e08000c08001e04001204001004000604001800001600 2) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R1_pos2 : ckA 11 33 2 9 3 36 0xa83198317931593194315431a4215421a321432114310431a43094308430743064305430a92098207920592094206420832073206320432018301320083003200822082303220323 [] [(1, 19, 12), (20, 1, 12)] [] (.LM 77 0x2408123609003608023e6d1b1809003e6c0036301b12311b28250036500028241b3a51142a25151425003a50002a280c026d1d24511b3a49152c29161629003a48002c2c0018041d02511d0249161a2d1226050c2605001a2c00407c001c34003a04004283003c7e003876001e3b00102e00102a001026004484003c6800386800346400203c00161c001018003066002c57002c53002c4b000a1e00081a004688003a6c002e58002c54002a50002848002648002240002c3400263000162800182400142400460c000a0c003e08002208001808003604002804002604000804003000002e00 2) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_R1_pos0 : ckA 12 161 2 10 3 22 0xa4315431b4215421b321432114310431b430a430743064305430642063204320132004300320092303220323 [] [(1, 10, 12), (11, 1, 12)] [] (.LM 63 0x2208112a09111209002a44001208150845110e11092609110e0900221c00260811021d13100907140500262000141c130e210a261d00261c11261d13161d00262c00262813122d13122911262500262408024d13022d13022913022509140508140500161c00260400285600244e000c1e00284000244000203c000c14001c3e00182f001827000616002644001a3000162400142400142000101c002a10000e10002a08001008000e08002204001604001404000604001c00001a00 2) = true := by decide +kernel

private theorem cert_L2_M2_R1_pm3021_BASE : ckA 10 33 2 8 3 60 0x973187316831673158315731943184317431543193217321432118311731143118210831073104310821072198309730873068306730583057309430843074306430543098208720682067205820572094208420742093208320732063204320183017301430132008300730043003200722072303220323 [] [] [(0, 39, 12, 0, 43, 12), (27, 1, 12, 26, 1, 12)] (.R 685 0x1f0c05272201271c01004e4400403c004e38003e38003e3400402c003e28003e182e14812e227d01227d2e14712e54452754452e48452a1c45241c45270445201c3d20143d2754392a40392440391f40392e14392714391f4035201c35201c2d2e142d20142d2e54292754292e48292a40292440291f40292704291f40191148090a1c09115405200605005480004880005c44005444004844005438004838004038005c2800542800482800402800401800400c001c080014080020002e24812a24812424812e1c812a1c812e227d2e1c712e54492a14492414492e46452a46452746452446452a3a45243a452a1c45241c452e4a392a4a392a3a39243a392024392014392704392024352e142d2e46292a46292446292a3a29243a29202429021c2920241920240d0e4a09114609114605202405103c01005474004874005448004048004644003e44003c40003c3c004a38003834003634003c2c0046282e1e792e1e752a1e75241e752e1c712022492a04492340451f40452324452e1e411e1e412e543d1e3a3d253a392530391f38351b38351c1c351e3a2d241e29231e290a30091c0c05004a74004848004648004644004044003a44005c4000543c00483c00463c003a3c003838003038003834003a2c0038280030280038180024082e24752a24752524752e4a492a4a49241c49231c49231449231c45201c451d1c452400452e1e412e4a3d2a4a3d241c3d231c3d1d1c3d23143d20143d1d143d2a043d2e46392a4639274639254639244639184639233a39203a391f3a391c3a391c3a351d1c351d1c2d20142d1d142d184629233a29203a291f3a291c3a29231c29203a191f3a191c3a19203a0d124a090e46091e0c051d0c05120c05100c050f0c050e0c050b0c050a0c05010c01005c48005448004a48005c3c00543c004a3c004638003a38003a34003a28002428003a18003a0c001e08000c040022003a68b9004cad2b4e9927328d27308d2e44812a44812444812e48792e44752a44752544752444752e42752a4275254275273261253261243c49233a49203a492532492e1c492a1c49251c49202a451e0041253c3d243c3d023c3d25323d2e1c3d2a1c3d251c3d23143d20143d1d143d233a39203a392e34392a3439253439233439182c391d24392400391f38351d2435121c35201e2d1e1e2d1d1e2d0e1e2d20142d1d142d233a29203a291d2429181e29121e291f1c291d1c291c1c29121c29181829203a191e24191d24191f1c191d1c191c1c19121c19010a19203a0d1d240d1d1c0d121c0d1e48092332091832091232090f32091e26090a18092b62051d42051e2405121c05100e050f0e050b0e051006050e06050b06050a06050706050606052e52012b5201275201265201015201112601111c01061c012b0401005c94005494000e0c005408000e04005200005cab005aa700161f0062b80060b80060b40062ac004668004664001e2c001e28004a08004608001e040068c40066c00068b8005c94005494004a8c00468800466400463c00403c003c3c003a3c00243c002438002434000c14004808004608003008002608002408006804000a0400480000260000408a00244e001217006ed0006ccc0060b8005c90005c8c00548c004e8c004a8c00488c005c88005488004a88004888004684004484004680004674004274004074003e74006a68004e60003260003058003c48003248002a48002a44003c3c00323c00203c003a38003038002438001e38007434003834002434001c34001c2c001828001824001a0c001e08002000001c000072df0070db0064d60064d20064ce005ec2003e86002e5700285a00184200183e00183a0018360074e40074e00064bc0074b80068b8005eb0005cac005c70003e70005c68005468004a6800466800305c003058003e44003a4400284400303c003e38003838003438003038002238003430001e28001c28001828001820001220003a0c003a040038040036040034040050b2004eae003a73003a6f003a6b000c2a0008220076e80074e40074e00074d0006ed0006ad0006ccc0068c40066c00074b80068b80062b80060b80060b4005eb0005cac005ca8005ca40056a400569c00549c00529c005698005298004e98005c94005494005c90005c8c00548c004e8c004a8c00488c005c88005488004a88004888004688005c84005484004a84004684004484005c80005480004880004680004480005c7c00407c005c78004a78004878005c74005474004a74004874004674004474004274004074003e74003c74005c70003e70003a7000386c005c68005468004a68004668004e64004a64004664004e6000466000326000305c003058004054003c4c004648004048003c48003a48003248002a48004e44003e44003a44002a44002844002644002444003c4000463c00403c003a3c00323c00303c00243c00203c004e38003e38003838003438003038002c38002438002238001e38007434003634002434001c3400303000402c003a2c001e2c001c2c007428003e28003828001e28001c2800182800162800182400122000201c001e1c00161c003e18003818002018001e18001c18001618001418000c1400760c00740c00200c001c0c001a0c00160c00140c000e0c000c0c005608005408005208004e08004c08004a08004808004608003208003008002608002408002208001e08001c08001808006a04006804006204005c04005404005204004604004204004004003e04003c04003a04003804003604003404000a04000804000604005c00005600005200005000004e00004c00004800003c00002600002200002000000400000200 0 39 12 0 43 12 (.R 75 0x36041b1a05001a04011a6d0d5c05005c340d74b90d06b92e3e352e38352e740d0d3e050d38050074b8005c7c005c70005c0c003e040038043a14b92e1c7d2e147d2e1c712e14712e140d1f1c051c1c051f14051c1405005c38005c28001c040014043a14b92e40392e3a392e40292e3a292e400d2e3a0d0e40050a40050e3a050a3a05005c80005c74004004003a042e1e812e16812e1e752e1675201e051d1e052016051d1605005c3c005c2c001e040016042e3c3d2e3c2d0f3c050b3c05005c78003c042e20791e2005005c400020042e00411000052e5601015601005600 27 1 12 26 1 12 (.LM 10 0x62b83168b93156b90062ac0068c43402c5346a05006a04353405003404 46))) = true := by decide +kernel

private lemma pm_cases_L2_M2_R1 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR1 : e + 1 = n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) :
    PmAt 2 0 1 2 a e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 1 2 a e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 2 1 a e (b x) (b y) (b x') (b y') := by
  have Y := lay_of (n := n) (Z := 10) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have mx_lt : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) < 4 := by
    have := lt_lt (b x) (2 * a + 2); have := lt_lt (b x) (2 * (a + 1) + 2); omega
  have my_lt : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 1) + 2) < 4 := by
    have := lt_lt (b y) (2 * a + 2); have := lt_lt (b y) (2 * (a + 1) + 2); omega
  have mx'_lt : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b x') (2 * a + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b y') (2 * a + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hm1 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 1) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_m1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0x943154319421542143211431142104310421942084205420932083204320143014200430042003220323 1) 1 = true ∧ ei (cd 0x943154319421542143211431142104310421942084205420932083204320143014200430042003220323 1) 8 = 2 + 1 ∧ b1 (cd 0x943154319421542143211431142104310421942084205420932083204320143014200430042003220323 1) 0 = false := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 2 ∨
      lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_m0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9320832043201320032003220323 0) 1 = true ∧ ei (cd 0x9320832043201320032003220323 0) 8 = 2 + 1 ∧ b1 (cd 0x9320832043201320032003220323 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; have h2 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) ≠ 2 := fun h => hne (Or.inl h); have h3 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) ≠ 3 := fun h => hne (Or.inr h); rcases (show lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 0 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 1 by omega) with hv | hv <;> (rw [hv]; decide)
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x9320832043201320032003220323 1) 1 = true ∧ ei (cd 0x9320832043201320032003220323 1) 8 = 2 + 1 ∧ b1 (cd 0x9320832043201320032003220323 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
  rcases hm0 with hm0_2 | hm0_3
  · have hm2 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_2_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 0) 1 = true ∧ ei (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 1) 1 = true ∧ ei (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 1 = true ∧ ei (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 0 = true := by decide
        have heq8 : ei (cd 0x982197218721682167215821572184217421542193217321432118311721142108310721042198308730683058308430982097208720682067205820572094208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    have hm3 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_2_m3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 0) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 1) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 0 = true := by decide
        have heq8 : ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 8 ≠ 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 0 = false := by decide
        have heq8 : ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact Or.inl ⟨hm0_2, hm1, hm2, hm3⟩
  · 
    have hm2 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨
        lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_3_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 0) 1 = true ∧ ei (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 1) 1 = true ∧ ei (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 1 = true ∧ ei (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 0 = true := by decide
        have heq8 : ei (cd 0x982197218721682167215821572184217421542193217321432118311431172108310431072198308730683058309430843097208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; have h1 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 1 := fun h => hne (Or.inl h); have h2 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 2 := fun h => hne (Or.inr h); rcases (show lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 0 ∨ lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 by omega) with hv | hv <;> (rw [hv]; decide)
    rcases hm2 with hm2_1 | hm2_2
    · have hm3 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_31_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 0) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 1) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 0 = true := by decide
          have heq8 : ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 2) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 1 = true ∧ ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 8 ≠ 2 + 1 ∧ b1 (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 0 = false := by decide
          have heq8 : ei (cd 0x9731873167315731743197218721672157217421732117310731973087306830583084308320183008300722072303220323 3) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inl ⟨hm0_3, hm1, hm2_1, hm3⟩)
    · have hm3 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 1 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R1_32_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 0) 1 = true ∧ ei (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 1) 1 = true ∧ ei (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 2) 1 = true ∧ ei (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 2) 0 = true := by decide
          have heq8 : ei (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 2) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_2]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 3) 1 = true ∧ ei (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 3) 8 ≠ 2 + 1 ∧ b1 (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 3) 0 = false := by decide
          have heq8 : ei (cd 0x972187216821672158215721842174215421932173214321143118210431082198208720682058208420832018301820083008200722072303220323 3) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inr ⟨hm0_3, hm1, hm2_2, hm3⟩)


set_option maxHeartbeats 2400000 in
private lemma branch_L2_M2_R1_pm2012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR1 : e + 1 = n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 0 1 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 1 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k → Wc n (b p₂) false (a) (e) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 32) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 66) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 133) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k₁ → Wc n (b p₂) false (a) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R1_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
  intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
  have e_hc1 := hc_x (by decide) hc1
  have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
  have e_hc3 := hc_x (by decide) hc3
  have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
  rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_M2_R1_pm3012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR1 : e + 1 = n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 1 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 2 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k → Wc n (b p₂) false (a) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 32) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 66) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 133) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k₁ → Wc n (b p₂) false (a) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k → Wc n (b p₂) true (a) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (a) + 1) = true → Zo (2 * n - 1) (d x' p₂) (2 * (a) + 1) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (a) + 1) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (a) + 1)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 161) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 10) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k₁ → Wc n (b p₂) true (a) (e) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (a) + 1) = true → Zo (2 * n - 1) (d x' p₂) (2 * (a) + 1) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (a + 2) k → Wc n (b p₂) false (a + 1) (a + 2) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 161) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR2 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (a + 2) k₁ → Wc n (b p₂) false (a + 1) (a + 2) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R1_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 8) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 4) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_M2_R1_pm3021 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR1 : e + 1 = n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 2 1 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 3 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k → Wc n (b p₂) true (a) (e) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d x p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d x p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x) (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev x p₂ hne2.symm) (bd x p₂ hne2.symm) (bd p₂ x hne2)]
      cases h : Zo (2 * n - 1) (d x p₂) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 32) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 8) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 66) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 2) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 133) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 4) (v := 10) (k := 2) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k₁ → Wc n (b p₂) true (a) (e) k₂ →
      Zo (2 * n - 1) (d x p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d x p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (a + 2) k → Wc n (b p₂) false (a + 1) (a + 2) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 161) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R1_pm3021_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (a + 2) k₁ → Wc n (b p₂) false (a + 1) (a + 2) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R1_pm3021_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 4) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit _gr near a e ha2 hae hR1 _hem full x y x' y' hxy hxy'
  have hen : e < n - 2 := by omega
  rcases pm_cases_L2_M2_R1 hn d b bd rev tri anti isl fit ha2 hae hen hR1 full hxy hxy' with h1 | h2 | h3
  · exact branch_L2_M2_R1_pm2012 hn d b bd rev tri anti isl fit ha2 hae hen hR1 full hxy hxy' h1
  · exact branch_L2_M2_R1_pm3012 hn d b bd rev tri anti isl fit ha2 hae hen hR1 full hxy hxy' h2
  · exact branch_L2_M2_R1_pm3021 hn d b bd rev tri anti isl fit ha2 hae hen hR1 full hxy hxy' h3

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3.sol
