import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
H4.R1.H4: 2 <= a, a + 5 < e, e + 1 < n - 2 (layout L2_M2_R2).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4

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

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (2816 * i + 44 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (2816 * i + 44 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 40 ∧ st.testBit (2816 * i + 44 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 64) (hq : q < 64) (hx : ∀ s, x.testBit s = true → s < 40)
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

lemma oC_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {i j st rm : ℕ} {k : ℕ → ℕ → Bool} (hi : i < P) (hj : j < P)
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

lemma oT_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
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

def f6 (c a : ℕ) : ℕ := Nat.land (Nat.shiftRight c a) 63

/-- One step of a certificate, 24 bits. -/
def stp (P U D : ℕ) (df im : ℕ → ℕ → Bool) (c st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun o i j l => Nat.blt i P && (Nat.blt j P && (
    bif Nat.beq o 0 then df i j && oC U D i j st rm k else
    bif Nat.beq o 1 then Nat.blt l P && (df i j && (df j l && (df i l && k (oT i j l st) rm))) else
    bif Nat.beq o 2 then im j i && (Nat.beq (Nat.land (w8 rm j) 15) 15 && k st (aw rm i 15)) else
    im i j && (Nat.beq (Nat.land (w8 rm j) 240) 240 && k st (aw rm i 240)))))
  (f6 c 0) (f6 c 6) (f6 c 12) (f6 c 18)

lemma mask_lt (x n s : ℕ) (hx : x < 2 ^ n) (h : x.testBit s = true) : s < n := by
  by_contra g
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp g)))] at h
  cases h

lemma t15 : ∀ c < 8, (15 : ℕ).testBit c = decide (c < 4) := by decide
lemma t240 : ∀ c < 8, (240 : ℕ).testBit c = decide (4 ≤ c) := by decide

lemma stp_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {c st rm : ℕ} {k : ℕ → ℕ → Bool}
    (S : Snd P R Z m st rm) (h : stp P U D df im c st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  unfold stp at h
  generalize f6 c 0 = o at h
  generalize f6 c 6 = i at h
  generalize f6 c 12 = j at h
  generalize f6 c 18 = l at h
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

lemma run_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {k : ℕ → ℕ → Bool} : ∀ (n c st rm : ℕ),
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

lemma ck_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) : ∀ (T : Tr) (st rm : ℕ),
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
  Nat.ble P 64 && (allb P (fun p => okc Z A E (cd Q p)) &&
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

lemma addSt_ok {P : ℕ} {R : ℕ → ℕ → Prop} {Z : ℕ → ℕ → ℕ → Bool} (hP : P ≤ 64) :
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



private theorem cert_pm_L2_M2_R2_m1 : ckA 11 545 2 8 0 19 0xa4315431a421542143211431142104310421a4205420a3204320143014200430042003220323 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 9 0x1204001004001148200f40201138000f38000e34000b34200b000 1) (.LM 12 0x30400050c300614001004000f40200f38000e30000818000a30200920300a000009000 1)) (.LM 8 0x30400020400050c3004083006140006100007183007000 1)) = true := by decide +kernel

private theorem cert_pm_L2_M2_R2_m0 : ckA 11 545 2 8 0 6 0xa32043201320032003220323 [(0, 12), (1, 254)] [] [] (.LM 5 0x40c00051030020c2002040005000 3) = true := by decide +kernel

private theorem cert_pm_L2_M2_R2_2_m2 : ckA 11 545 2 8 0 55 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 [(0, 251), (1, 254), (2, 2)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 45 0xbaa9c1ba99c102ea400299c002a9c002ea80030b80032c03033c80035cc0036d430360c00070c000c1c300f30001c3c07123c10080c000d20301034001c40001d70001e74301f7800123c002cb82028a4200e3c202ca000289400207c000e24002ba830249c202294202180301348300424201c48002408002108002b040004040022000013000 39 46) (.LM 22 0x2a9c00299c002ea8002da40030b8002fb40032c03031bc302cb82028a42033c80033c4002ca00028940034cc302ba830249c20229420340c002408002b040022000 39)) (.LM 26 0x80c00070c00060c00050c000d20300c1c300b18300a14301034000f3000102c000f2800124000123c00154800175430185c000e3c201a60000e24001b68301348300424201b080004040013000 3)) (.LM 28 0x80c00070c00060c000d20300c1c300b18301034000f3000102c00124000113c00340c0033d02033c4001548001444002fc4201754301650302fb4002da400299800185c0018580023982019603023080019080 3)) = true := by decide +kernel

private theorem cert_pm_L2_M2_R2_2_m3 : ckA 11 545 2 8 0 25 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 [(0, 251), (1, 254), (2, 253), (3, 4)] [] [] (.LM 24 0x41420061400040c00071800180c00130c00176020124c20175800124400081c00155820104420092030155000103c001438000f38000e34000a24000c34200b28300c08000b080 5) = true := by decide +kernel

private theorem cert_pm_L2_M2_R2_3_m2 : ckA 11 545 2 8 0 51 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 [(0, 247), (1, 254), (2, 6)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 3 1 (.L 42 0xaa68c1aa58c102a9400258c00268c002a98002ca8002eb0302fb80031bc0032c430320c00070c00060c000b1c300a18300e2c000d2800173800173400195c001a64301b680028a8202494200c34202890002488001c6c000c2000279830208c201f88201d7030185c300420202008001d08002704000404001f000018000 35 42) (.LM 22 0x268c00258c002a98002994002ca8002ba4002eb0302dac3028a8202494202fb8002fb40028900024880030bc30279830208c201f8820300c002008002704001f000 35)) (.LM 28 0x70c00060c00050c000b1c300a18300914300e2c000d28000e24001038000f3400300c002fc0202fb400124000113c002bb4201448301344302ba400299400258400155000154c001e84201654301e080016080 3)) = true := by decide +kernel

private theorem cert_pm_L2_M2_R2_31_m3 : ckA 11 545 2 8 0 25 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 [(0, 247), (1, 254), (2, 253), (3, 4)] [] [] (.LM 24 0x41420061400040c00071800180c00130c00176020124c20175800124400081c00155820104420092030155000103c001438000f38000e34000a24000c34200b28300c08000b080 5) = true := by decide +kernel

private theorem cert_pm_L2_M2_R2_32_m3 : ckA 11 545 2 8 0 32 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 [(0, 247), (1, 254), (2, 251), (3, 2)] [] [] (.LM 35 0x1544001444001954001850001b64001a60001d6c301c68301e74001e70001f78301f0c00050c00040c00071430061030081c000818000920000a24000b28300c2c00176420135020174c001348000d30001654301048200f44200e34300f08000e080016040010000 17) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R0_pos3 : ckA 11 544 2 8 1 18 0xa7308730683058308430a320832043201830182013200830082003200722072303220323 [] [(6, 0, 12), (0, 9, 12)] [] (.L 26 0x30614100c18000c14030018130814130014114900100914000b24000d2c000e34000f3830103c000c20000c00000900001140300a30200920000a1c00081400061400071000050c0011080004040 5 12) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R0_pos1 : ckA 12 1090 3 9 1 19 0xb8409840794069409540b4309430543029402930243019400940093004300832083304320433 [] [(6, 0, 15), (0, 7, 15)] [] (.LM 31 0xd14034614134014114700100d1800070003401813491411ca00100714000a1c300c28000e30000f38000d24000d00000a0000103c300b34201140000a24000b20001244300524200420200a1c00091400061400050c0012080004040 5) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R0_pos2 : ckA 12 1089 3 9 1 19 0xb8409840794069409540b4309430543029402930243019401930093004300832083304320433 [] [(7, 0, 15), (0, 10, 15)] [] (.L 28 0x34718100d1c000d1803401c134918134018118a00100a18000c28000e30000f38000d24000d00000a0000103c300b34201140000a24000b2000124430052420051820042020091800071800050c0012080004040 6 13) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R0_pos0 : ckA 13 2181 4 10 1 20 0xc950a9508a507a50a650c540a54065403a503a4035402a501a501a400a4005400942094305420543 [] [(7, 0, 18), (0, 8, 18)] [] (.LM 32 0xe18038718138018118800100e1c00080003801c138a18120b00100818000b20300d2c000f3400103c000e28000e00000b00001140300c38201244000b28000c24001348300528200518200424200b20000a1800071800050c0013080004040 6) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R1_pos3 : ckA 11 33 2 8 1 20 0xa7309730873068305830a4308430a420a32093208320432018301320083003200722072303220323 [] [(3, 10, 12), (11, 3, 12)] [] (.LM 34 0xe2c03852c13832c100e14000b14000e0c038d1413831412c314138c0c130a0c100d1400050c00071430091c000d24000f34000c28000b0c00103c30082c200828201140000818001244300418201348000e34000e30000a0c001308000404000c00000b000 11) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R1_pos1 : ckA 12 1057 2 8 1 21 0xb730873068305830a4308430b420a420a320932083207320432018201320082003200722072303220323 [] [(3, 11, 12), (12, 3, 12)] [] (.L 37 0x40c0c10103000100c04033014090c10100c000c0c00090c040f2413ca24140d0c134b0c130b0c124b0c100f2800113c000d2c00124430082c200824201348000a1c00081800144c300e3430051c20041820103c001034000c2c000b24000a24000b0c00050c001408000404000e000 3 16) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R1_pos2 : ckA 12 545 2 8 1 20 0xb730a730873068305830b4308430b420b320a3208320432018301320083003200722072303220323 [] [(3, 10, 12), (11, 3, 12)] [] (.LM 34 0xe2c03852c13832c100e14000b14000e0c038d1413831412c314138c0c130a0c100d1400050c00071430091c000d24000f34000c28000b0c00103c30082c200828201140000818001244300418201348000e34000e30000a0c001308000404000c00000b000 11) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R1_pos0 : ckA 13 2593 2 8 1 21 0xc730873068305830b4308430c420b420b320a32083207320432018201320082003200722072303220323 [] [(3, 11, 12), (12, 3, 12)] [] (.L 37 0x40c0c10103000100c04033014090c10100c000c0c00090c040f2413ca24140d0c134b0c130b0c124b0c100f2800113c000d2c00124430082c200824201348000a1c00081800144c300e3430051c20041820103c001034000c2c000b24000a24000b0c00050c001408000404000e000 3 16) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R2_pos3 : ckA 11 513 2 8 1 12 0xa73087306830682058208420832018200820072207230322 [] [(7, 0, 17), (0, 8, 20)] [] (.L 16 0x2470010090000070002480011c80010091c000a24000718000614000510000b2830031020092000081c000308000b040 0 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R2_pos1 : ckA 12 1089 2 9 1 13 0xb830983079306930692059209420932019200920082208230322 [] [(7, 0, 17), (0, 8, 20)] [] (.L 17 0x2470010090000070002480011c80010091c000a24300b28000718000614000510000c2c30031020092000081c000308000c040 0 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R2_pos2 : ckA 12 1057 2 9 1 13 0xb830983079307920692059209420932019200920082208230322 [] [(8, 0, 20), (0, 9, 23)] [] (.L 17 0x28800100a00000800028900120900100a20000720200b28000718000614000510000c2c300310200a24000920000308000c040 0 10) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R2_pos0 : ckA 13 2209 2 10 1 14 0xc930a9308a307a307a206a205a20a420a3201a200a20092209230322 [] [(8, 0, 20), (0, 9, 23)] [] (.L 18 0x28800100a00000800028900120900100a20000b28300720200c2c000718000614000510000d30300310200a24000920000308000d040 0 10) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R3_pos3 : ckA 11 513 2 8 1 58 0xa8219821a72187216821672158215721a421842174216421542173216321532143211731142107310421a7308730683067305830573084307430672058205720a420842074205420a320832073206320532043201830173018201720142013200830073008200720042003200722072303220323 [] [(2, 26, 24), (28, 2, 24)] [(0, 15, 12, 0, 9, 12)] (.R 369 0x86dc1086d014b3c8189c681c92681d0c6818135c181e4c175e481793481cd048169830175e20108c1816821415c214189a081318081817081757081dd2081d12081c920813920813120812120811920813800813d50013950010227000325c001e4c003248001d4800334000153c001538001830001e20001a080018080017080012080005080236d01486d016b5c815f5c814b5c81d74c81171c81cb3c4188270189b681d13681d52681d126818185c1d525c181e4c18184c17984c17944c1d084c1757481697481097481794481dd3481cc140154d3c149338154d38154c381d0838155434169330161330149330160d30154d301d06301dc3241798201613201493201789201d06201d37181493181170081d2c081cac081c2c0818a308182308176308169c08161c0815dc08139c08121c0815da0816000815c0081480081cf004149700149400138f00120900101e24003620000e20000e1800090c000900000f24300e203030b000143c00133c0037380013380018340014340013300013200013180030040035c80033c40033c0001e60001d5c001e5000374c001d4c001e24001d200032140031140030140035cc300b143036d40037d00036d00033c40032c4002078001f7400226c00206000133c00123800153400343000102c00122000371800341800311400301400370c001004001500001400001200000f000036dc202dc420228030217c3010542038d80037d00036d00035d00034c80033bc0032bc0030bc002fb8002eb40034b00032b00030b0002fb0002cac002ba8002da4002aa4002ca000299c00238800238400238000237400226c002060001c60001b60001a6000185c001e5000185000155000184c00144c001748001448001348001244003340001640001140001834001434000f34000e34001028000b280039e03026a020259c20248c30196030195c3019583007342004282038d80036d40037d00036d00035d00035c80034c80033c80033c40032c40033c00033bc0032bc0030bc002fb8002eb40034b00032b00030b0002fb0002cac002ba8002da4002aa4002ca000299c002388002384002380002078002374001f74001e7400227000226c001c68001b68002060001e60001c60001b60001a60001d5c001c5c001a5c00185c001e5000185000155000374c001d4c001a4c00184c00174c00144c00374800354800344800174800144800134800124400334000164000124000114000153c00143c00133c003738001c38001538001338001238000f38001834001434000f34000e34003430001a30001330001230000e30000d3000102c000b28001e24003620001d20001c20001320001220000e20000920003718003418001318001218000e18000c1800091800081800321400311400301400390c00370c00090c00080c00070c00060c003408003208002c08002608002408002308002208002008001d08001c08001a080033040031040030040005040004040025000019000018000017000015000014000012000002000 0 15 12 0 9 12 (.L 50 0xd1a0810346800340806b2d010b2d01d37081c9a081c97081d08081d060810326800325c00370800080800060806b2d010b2d01092c81c92681c85681c925c1c855c16a20815e008149d08121d081dce081d0e08120e08118e081dc0081200081180081dc90012090011890010226800205c003248001d48001d20001a14001714003708002208002008001d08000e080006080009000 2 52)) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R3_pos1 : ckA 12 1089 2 9 1 29 0xb8309830793069306830593058309430682059205820b42094208420542093208320732043201930143019201320092003200822082303220323 [] [(2, 18, 27), (20, 2, 27)] [] (.LM 97 0x608008818121408101420051820101820061220101220049620160620101620001818058f20158620161218101848000f2000161806194815973c13d52015921810194800173c00153c00152000121806544815cc3c154b3c15d530154c2c15462014821810195000153000151800081800120806425011944816534815d03c155030154d30154920154d18134a18120a1814940810153400152400175400194c001740001030000f2c000a18001a64301a5c300a30200a2c201b68001340001034000e28000d1c00091c001418000a18001c6c30114030113c30113830051c20041820196000175800185000164800144800134800154000103c000f30000d30000c2c000d28000a2000092000050c001c080019080014080006080004040011000 2) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R3_pos2 : ckA 12 1057 2 9 1 56 0xb921a92198217921782159215821b421942184215421832143211831142108310421b8309830793078305930583094308430792078206920682059205820b420a420942084205420b320a320932083207320432019301430192014201320093004300920042003200822082303220323 [] [(2, 27, 27), (29, 2, 27)] [(0, 13, 12, 0, 8, 12), (19, 3, 12, 18, 3, 12), (26, 1, 17, 28, 1, 20), (26, 1, 17, 30, 1, 23)] (.R 312 0x4290194270104270191d6c17826c10426c194268104268181054180f5418103c17493015093016c22419021418021416c21416821415c21415421414821413c214191b08171b08169908180f08171b0416990410850416c20416420413530010247400205c002040001f3c001334001424000c24001e08001b08001908001708001508001208000f08000508090274196470194270125d6c191c6c18226819426818115c18115410914815564418164018114017d53c10953c18113c14cb34150e3014d12c150e24130e24116f08106f081bec0819250818250817a508179d08171d0816dd08169d08165d0815dd08155d08149d08145d08165b08155b0818110818000815c00815400814800814400813c0081bf00419250414570013d50018110013d10010080c000800000d20302fb000113400103400112c0032bc00205c002058001f54002044001f40000c1c002f1400050c0005040020000034c8300c1c300a143035d00035cc0034cc0032b8002fb000228000217c002578002570002470001d70001d5c00174400134400124400164000114000153c00113c001034000e3000132c000e28000e24002f1400130c003004001300001200001100000f00000d000031cc202dc0202dbc202db8202bb0202488302384301a78201a70200e4c200e48200e44200e40200e3c2036d40031b8002eb0002dac002ca8002ba400259000258c002580002568001d68001d5c001a58001958001654002044001d4400164400143800143000112c000d2c002324001d24000e24000c24000a240009080025040037d83028a82027a420269430185c30185830185430185030062c2004242036d40035d00035cc0034cc0032bc0030bc0032b80031b8002fb0002eb0002dac002ca8002ba400259000258c00248c00258000228000217c002578002474002374001e74002570002470001d7000236c001e6c001d6c001c6c002568002268002068001d68001d64001b64001a6400205c001d5c002058001a58001958002054001f54001d54001b54001654001d48001748002044001d44001744001644001544001344001244001f4000164000154000114000153c00113c00103c001438001334001134001034000e3000112c000d2c000e28002324000c24000a24000c1c002f1400071400370c00080c00060c00050c002c08002808002608002508002408002008001d08001b08000908003004002f04002504002404000704000504000404000204002700002000001800001700001500001300001200001100000f000002000 0 13 12 0 8 12 (.R 40 0x1e74001d7000236c00203c00231c00231400130c07427018e46c10c04c18153c18c51c18e414191b14181514180f1417250817250416a504191b0410c80010257000246c001e6c002568002054001430001b24002414002014001b14001a14001714001514000f14001c08001c04001b04001a040008000 19 3 12 18 3 12 (.R 15 0x1a04068504101a1406a01410201408c93018171410232400171408db2415d214180f14148314101d3000120c0 26 1 17 28 1 20 (.R 0 0x0 26 1 17 30 1 23 (.LM 20 0x908008c24131d08101d3007633010233008c73018c51c18db1416c11416e404101b14002404001b04015e6c105e6c178114191c04101e04001c040 2))))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R3_pos0 : ckA 13 2209 2 10 1 58 0xca21ba21a9218a2189215a215921c421a42194215421932143211931142109310421c930a9308a3089307a3079305a305930a43094307a2079206a2069205a205920c420b420a42094205420c320b320a3209320832043201a3014301a20142013200a3004300a20042003200922092303220323 [] [(2, 27, 30), (29, 2, 30)] [(0, 13, 12, 0, 8, 12), (19, 3, 12, 18, 3, 12), (26, 1, 17, 28, 1, 20), (26, 1, 17, 30, 1, 23)] (.R 313 0x429019c270104270191d6c17826c10426c19c268104268181054180f5418103c17493015093016c22419021418021416c21416821415c21415421414821413c214191b08171b08169908180f08171b0416990410850416c20416420413530010247400205c002040001f3c001334001424000c24001e08001b08001908001708001508001208000f0800050809027419e47019c270125d6c191c6c18226819c26818115c18115410914815564418164018114017d53c10953c18113c14cb34150e3014d12c150e24130e241171081071081c6e08192708182708179d08171d0816dd08169d08165d0815dd08155d08149d08145d08165b08155b0818110818000815c00815400814800814400813c0081c720419270414570013d50018110013d10010080c000800000d203031b800113400103400112c0034c400205c002058001f54002044001f40000c1c00311400050c0005040020000036d0300c1c300a143037d80037d40036d40034c00031b800228000217c002770002470001d70001d5c00174400134400124400164000114000153c00113c001034000e3000132c000e28000e2400311400130c003204001300001200001100000f00000d000033d4202fc8202fc4202fc0202db820269030258c302688302584301a78201a70200e4c200e48200e44200e40200e3c2038dc0033c00030b8002fb4002eb0002dac002798002794002790002780002768001d68001d5c001a58001958001654002044001d4400164400143800143000112c000d2c002324001d24000e24000c24000a240009080027040039e0302ab02029ac20289c30185c30185830185430185030062c2004242038dc0037d80037d40036d40034c40032c40034c00033c00031b80030b8002fb4002eb0002dac00279800279400279000248c00278000228000217c002474002374001e74002770002470001d7000236c001e6c001d6c001c6c002768002268002068001d68001d64001b64001a6400205c001d5c002058001a58001958002054001f54001d54001b54001654001d48001748002044001d44001744001644001544001344001244001f4000164000154000114000153c00113c00103c001438001334001134001034000e3000112c000d2c000e28002324000c24000a24000c1c00311400071400390c00080c00060c00050c002e08002a08002808002708002408002008001d08001b08000908003204003104002704002404000704000504000404000204002900002000001800001700001500001300001200001100000f000002000 0 13 12 0 8 12 (.R 39 0x1d7000236c00203c00231c00231400130c07427018e46c10c04c18153c18c51c18e414191b14181514180f1417270817270416a704191b0410c80010277000246c001e6c002768002054001430001b24002414002014001b14001a14001714001514000f14001c08001c04001b04001a040008000 19 3 12 18 3 12 (.R 15 0x1a04068504101a1406a01410201408c93018171410232400171408db2415d214180f14148314101d3000120c0 26 1 17 28 1 20 (.R 0 0x0 26 1 17 30 1 23 (.LM 20 0x908008c24131d08101d3007633010233008c73018c51c18db1416c11416e404101b14002404001b04015e6c105e6c178114191c04101e04001c040 2))))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R4_pos3 : ckA 11 33 2 8 1 28 0xa73097308730683058308430a7209720872068205820a42094208420a3209320832043201830182013200830082003200722072303220323 [] [(26, 3, 29), (3, 27, 32)] [] (.LM 57 0xc18018d30135b18130218118308101b34001b1800030806c03410903016d418150f1813cb1816c31810db0810da0814150816c20010060c000918300b2400162c001508001758001b5000155000144c001348001030000f2c000d0000185c301148200a34200a30200a2c201960001138000e2c000b20000a1c001a6430052020041c201b6800154000143c00103c000d30000b18001b0c00050c001b08001a080004040010000002000 6) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R4_pos1 : ckA 12 1057 2 8 1 24 0xb730a73097309720872068205820b4209420842054208320732043201830173018201320082003200722072303220323 [] [(21, 3, 29), (3, 22, 32)] [] (.L 60 0x54818101520001518055620158920155418150a1810142800162405072815832415031c15160c10081800160c059424150f2413cc2415532014ce20138b20120a1815950c10165000154c00144c001348000f30000e2c000a1c000a18001148200a30200a2c201138000e30000d28000c1c000a1800175830175430103c30103830103430051c20041820165400155000143c001338000c24000b20000a2000092000090c00070c00050c0017080004040010000 6 21) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R4_pos2 : ckA 12 545 2 8 1 53 0xb821a8219821b7218721672157217421732117310731b730a7308730683067305830573084307430b720a7209720872068205820b420a4209420842074205420b32083207320432018701830173014301820172014201320083007300820072003200722072303220323 [] [(40, 3, 32), (3, 41, 35)] [] (.L 446 0xd1f081d1e0810347c0034780034080083d01d1c7c1d1c781d317017d37017d27017cf4c17ce4817e93c17e93817cd3817e23417d53417d13417c63417c134135118144318145f0c1d310810e0081c5d081c500817d104100d1800227c003174003170001f54001f4400314000293c00293800223400153400200c001f08001e08001d08001008001f040d037c18837c1c45741c43741c45701c437017cc5417cc441c45401c43401a543c17d43c1a483c1a543817d4381a4738188e3418893415493417c3301a43201a431c17c318141714174b14170b1415cb1417e90c17e70c17670c14270c18020c17c30817830817430814030817e9041349041a430410295000143c002238001438001d2c001c2c00172c002224001524000d2400292000291c00290c00270c001f0c001d0c001c0c00100c0031080003080703d01083c410df80189d7c155d7c145d7c19dc7c18937c18927c1d037c1d037818a7741c4b7410e77017dd70179d701c4b7017da501a405017de4c17d84c17984c17dd4818974817d74817574817174817d648175648189348150c3c18973815d238188f38150c38150b38155134188f34151330155130154a3017c33017572c17172c15d22c15cc2c150c2c15512818a72418932415512414d1241351241a43201a431c144c18134c1817c31817571417171415d2141a680c19e80c17e80c17a80c17680c14280c17980c17530c17130c16130c140f0c14cc0c144c0c18020c10e90810e80817e00817a0081760081420081a4200100f20000e1c000f0c00080c00070c000f20300e1c30133c00123c00123800173000133000122c00132400121400130c00297c00207c001f6800225c001d58001d5400224c002148001d4400223c00312c000d1800311400310c0020080030c4201d80201d7c2030bc002488002384001f78001f74001e74002770001d70001e60002950001f4c001e4c00184c00144c001f48001d4800174800134800123c00113400143000113000112800112400111800110c001104001400002ebc20269030258c301b7020115020114c2011482032c0002eb4002db0002cac00289c002798002794002788002878002874001d5c001c5c001b5c001f58001d58001f54001d5400224c001d4c001c4c00174c00154400134400284000223c00103c001534000f34001730001530001330001130000f30000e30000d30001528000c28002724002224001124000d24000a240033c8302aac20289c30196030195c3019583019543006302004242034cc0034c40032c00030bc002eb4002db0002cac0029a000289c00279800279400278800248800238400297c00287c00277c00227c00207c002878002078001f78002874002774002274002074001f74001e74002770001f70001e70001d70001f68001a64001f60001e6000225c001f5c001d5c001c5c001b5c001f58001d58001f54001d54002950001f50001a5000224c001f4c001e4c001d4c001c4c00184c00174c00144c002148001f48001d48001748001648001348001f44001d4400154400134400284000274000204000174000223c00143c00133c00123c00103c001438001238000f38001134000f34000e34001730001530001330001130000f30000e30000d3000312c00122c000e2c000c2c001128000c28002724002224000d24000a24000f20000e1c001118000d18000c18003114001214000b1400340c00310c00290c00280c00270c00220c001d0c001c0c00130c00110c00100c000f0c000c0c00080c00070c00060c00050c002a08002908002808002008001f08001e08001d08001008002904000904000404000304002900001a000014000002000 2 52) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R4_pos0 : ckA 13 2593 2 8 1 37 0xc730b730a7308730683067305830573084307430a7209720872068205820c420942084207420542083207320632043201830173014301820142013200730082003200722072303220323 [] [(34, 3, 32), (3, 35, 35)] [] (.L 317 0x88f0c10223c000f0c089a3c188b3c189a2c13da0c10223c001a3c001a2c068b3c18873c16a32c16982c18872c13d21c10232c00182c00221c00121c068a2c160a2c18c12c16812c169c28169128161128168d28168528168128149c1c189a1c168d1c128d14134314135a0c168d04100a14002368001c68001c48001a44001a3400232c001c28001128001a1c002304001a0408c368170368170f48170e48168944170f3816893418c62c170b2817072814472816832416811c18c31816831416a30c18a10c16a10c16a30412c70412870418c304101c3c001c2c001c1c00111c000b1c000a1c00231800230c00210c001a0c071868145868135868185768171068170f6817216016985c17104816994016944016544014934016983c17133c16933c16133c16923c16123c17103c17103817132c16132c14cf2c170c2c144d28170c28144d24144824168324144d2017211c17101c144d1c140d1c13cd1c12cd1c128d1c18c31813491412891416831418e20c18620c16a20c13c90c13490c100b1800060c000b18300f2c000f2400121c00101c000f0c002368001c4c001b48001848001844001c40001b3c001834001c30000a14001868201e70001d6c001a64001a6000196000215c00185c001950001a40001940001440001a3c00183c00133c00103c001238001038000d2c000d28000d24000d20000d1c000d14000d0c000d04002078301f7430165c200d40200d3c200d3820228400218000217c00217000236800184c00164c001a48001848001348001a44001844001c40001340001134001034000f34001c30000d2c001128000c28001124001024000f24000d24000c24000a2400112000092000221c00211c001c1c000d1c000b1c000a1c00081c00230c00230400248c30248830248430155030154c30154830154430052420041c20238800228400218000217c002170001e70001d6c002368002268002168001c68001a64002160001c60001a6000196000215c001a5c00185c001a50001950001c4c001a4c00184c00164c001c48001b48001a48001848001348001a44001844001c40001a40001940001440001340001240001b3c001a3c00183c00133c00123c00103c001238001038000f38001a34001834001134001034000f34001c30000f2c000d2c000c2c000d28000c28000b28001124001024000f24000d24000c24000a24000d2000092000221c00211c001c1c000b1c000a1c00081c000b18000d14000a1400091400230c00220c00210c001c0c000f0c000d0c00090c00060c00050c0024080023040007040004040003040015000 3 34) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R5_pos3 : ckA 11 513 2 8 1 25 0xa73087306830583084306820672058205720a420842074208320732063205320432018201320082003200722072303220323 [] [(17, 2, 0), (2, 19, 0)] [(2, 16, 24, 2, 18, 24)] (.R 42 0x142c001608001008059140154e34150e2c150c2c149308159108141108101430001550001644001538001654301758001138000e30000e2c000b28000a24000920000c1c00081800185c300f3830051c200418201654001348001240001140001438001034000e34000d2c000c2c00050c001808001108000404000f000 2 16 24 2 18 24 (.L 9 0x59534159034101640001534040258154b3415542c1412081012080 13 22)) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R5_pos1 : ckA 12 1089 2 9 1 24 0xb830983079306930593094306920682059205820b4209420842093208320432019201320092003200822082303220323 [] [(15, 2, 0), (2, 17, 0)] [(2, 14, 27, 2, 16, 27)] (.R 41 0x1224001408000e08050f3814cc2c148c24148a24141108150f08138f0810122800134800143c001330000c2400155030154c300824201654000f30000c28000a1c000818001758300d3030051c20041820144c001140001038000f38001230000e2c000c2c000b24000a2400050c001708000f08000404000d000 2 14 27 2 16 27 (.L 9 0x5132c150e2c10143800132c03825014c92c14d2241390081010080 11 20)) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R5_pos2 : ckA 12 1057 2 9 1 30 0xb830983079305930a430943079207820692059205820b420a42094208420b320a3209320832043201930192013200930092003200822082303220323 [] [(21, 2, 0), (2, 23, 0)] [(2, 19, 27, 2, 22, 27), (0, 9, 12, 0, 6, 12), (14, 3, 12, 13, 3, 12)] (.R 53 0x1c58001c54001930000e24001b0800130807175817025416583016513013882415970816d50814d50810060c000918300c24001830001a60001c5c001b54001130000e20000e00001b6830145c201454200a38200a30200a2c201c6c001440001030000c20000a1c001d7030124430052020041c20196000175800154c001944000d30000d2c000c2c00092000050c001d08001c080015080004040012000 2 19 27 2 22 27 (.R 7 0x59c54158254164c34164c2c155b08124e001016080 0 9 12 0 6 12 (.R 13 0x190c000e0c064b0c134b0c13800c10c600100b0c000f2c00133c00164c3016540019340006000 14 3 12 13 3 12 (.L 2 0x64d0c100d0c0 3 25)))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_R5_pos0 : ckA 13 2209 2 10 1 33 0xc930a9308a307a305a30b430a4308a2089207a2079206a205a205920c420b420a4209420c320b320a320932043201a301a2013200a300a2003200922092303220323 [] [(21, 2, 0), (2, 23, 0)] [(2, 19, 30, 2, 22, 30), (0, 9, 12, 0, 6, 12), (14, 3, 12, 13, 3, 12)] (.R 56 0x1f60001b30000e24001d0800130807d96016da3016d13013882415970817550814d50810060c000918300c24001a30001c68001f64001d54001130000e20000e00001e74301e70301464201454200a38200a30200a2c201f78001440001030000c20000a1c00207c30124430052020041c201e74001b68001960001d5c00185800175800154c001b44000d30000d2c000c2c00092000050c002008001e080015080004040012000 2 19 30 2 22 30 (.R 7 0x79f6017425816cc3416cc2c15dd08124e001016080 0 9 12 0 6 12 (.R 11 0x1e58000e0c079d5817825810c03815970810c600101d58001b340017080006000 14 3 12 13 3 12 (.L 11 0x6cd0c101b0c000d0c06cb0c134b0c100b0c000f2c00133c00184c301e600796601 3 27)))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm2012_BASE : ckA 11 545 2 8 1 61 0xa821982187216821672158215721842174215421a3219321732143211731142107310421a730973087306830673058305730943084307430a72097208720682058205720a42094208420742064205420a32093208320732063204320183017301430182014201320083007300820042003200722072303220323 [] [] [(2, 29, 0, 2, 28, 0), (0, 14, 12, 0, 8, 12), (20, 3, 12, 19, 3, 12), (3, 42, 32, 3, 41, 29)] (.R 494 0x575b813f5b812b5b81275b81d71b81d70b81902b814c0b81ba8941a8280155e7c19576c18926c181f641892641b806419626018d9601b806019215c18d95c19585c18925c1b805c18d958195858185758189258124f581958541d4f5416194c1b924c18d24c18e24818d94816d84815d8481598481b804819624418e2441a5e441958441898441798441597441892441b804418e24019214019174018574016d7401556401892401b81401b804015953c18923c1d413c1b813c18e23818d93817d938165238150b3818e234189834179834161134188e3418e230154f30188e3015122c154f281b812818e92419682418a82418e224189224154f24148f24140f24138f24134f24130f241d4a241b812418e22018d92017d92016522018e21c1a5e1c18981c17981c16111c18881c17d90c16520c15910c160b0c148b0c144b0c19680819280818a80817680817e00818920818800816400816000815c0081480081400081bb10418e90419680414cf04144f04140f041285041499001458001417001892001452001412001b82001031b8002220000e20000d1c00080c00070c000704000800000e20300d1c3035c40035c000123800113800113400182c00122c00112c00352400182400172400122400122000111c00180c00120c00110c0035040037d400226400226000215c001e5400224800214400223800222000050c0020080005040022000020000039dc301e80200a14303ae4003ae00039e00037d00035c40035c000258800248400207c002978001f78002874001e74001f64002560001948001448001348001844001244001b40001740001240001138000f38000f34000f3000142c003528000f28000f2400140c000f04001400001300001200001100001000000e000036e02033d42033d0202fc0202794302690301c74200f50200f4c200f48200f44200f40203be80036d00035c40034c00033bc0031b80030b8002fb400289c002898002894002890002888002978002560001e60001c60001b6000196000195c00185c001958001858001758001f54001e54001b5400185400175400165400224800184800353c00163c00153c00133c00123c00113c00103c002238000f38000f34001530000e3000182c00122c00112c000e2c001528003524002e24002924002824002424002324002224002124000f24000e24000d24000c24000a24000908002e04002904002804003cec3032c4302cb8202bb4202aa4302aa0301a64301a60301a5c301a58301a5430062c200424203be8003ae4003ae00039e00037d40037d00036d00035c40035c00034c00033bc0031b80030b8002fb4002ea000289c002898002e94002894002e90002890002590002e8c00298c002888002588002388002484002284002a8000207c002978001f78002874001e7400256c00246c00226c001c6c002364002264002064001f64002560002360002260001e60001c60001b6000196000245c00235c00225c00215c001b5c00195c00185c002358002258002158001b58001958001858001758001f54001e54001b5400185400175400165400234c001f4c00194c00184c002248001b48001948001848001748001648001448001348002144001b44001844001744001644001244001b4000174000164000154000124000114000353c00163c00153c00133c00123c00113c00103c002238001438001238001138000f38001134000f34000e34000f30000e30000d3000182c00122c00112c000e2c003528000f28000c28003524002e24002924002824002524002424002324002224002124000e24000d24000c24000a24002220001220000e2000111c000d1c00081c000a14003c0c00180c00160c00120c00110c000b0c00080c00070c00060c00050c002e08002c08002a08002808002508002408002208002008001f08000908003504003204003104002e04002904002804002504002404002304000a04000904000504000404000304002b00002200002000001a000019000018000017000014000013000012000011000010000002000 2 29 0 2 28 0 (.R 66 0x5c2b81402b818916c18906c1b826c18d26018d16018d25c19515c18915c18d05c18905c18d25818915818d0581890581b8f5418d24c1962441b974418d24418624018d24018914018623c18913c18ce3418ce30188d3018c93018893015c93015493018c928154928162224188d2418c81c16dc0818ce04138904134904130904139400102264002e5c002e54002348002244002140002e3c002338001438002234002e28002324002224001624001524000e24000d24000c24002320001c080017080010080 0 14 12 0 8 12 (.R 74 0x256c00245c002458002158002454002344002240002334001e34002530001b3000173000232800212400172400231c00140c00c0b81b938c10c08019576c19255c19625c1925581957581b95581910581850581925541957541b8a5410c05018d8441962401921401957401897401b954018d83417cc34178c3419623015e23017d53017953016d53015d53018cc2815e224185024184f2418d81c12000810c00818d80414d80416090410c800100c2800236000255c00225c002e5400234c00214000213c0023300022300017300015300023280015280018240008000 20 3 12 19 3 12 (.R 165 0xaa00c1a820c10e00810200c08020c10df08101f0800030808020c10ee0817d90817c80810c808102e0c00190800080800d3b8166208122208102e4c00220800c2801ba34c10d808189608102e8c0018080016080b968c1b908c1b96401b980c16250815a408102e60002e580025080024080ba5601ba458195b08191b08189b08159b0815a404102e94002e90001b080024040007040597b81b9b941b97941b9b901b97901b908c1b826c1b9b5c1b89581b9b401b822419490819090818890816c90815890819160411cd04190a04102e6c002958002358002428000908001604000d040b818c1b816c1a505818d0581050581a6340190c2816cc24108c24131b0814230413630411e30418d00416cc04102340002430001b3000180c00160c0023040b81941a574018d74016e53019093019092819562419162418962417ce201b990c18190c16190c15990c10c00819560419160414160418d30415890410d90010295c00235c002558002258001f38002530002424001624001f0c00190c0013040b95901b918c10518c10d37c18a56c10d3641a515c18d15c18d05c19215818d15819505818d0581890581916541a634419624018d14017cd3817de3419573019173015a1241957241917241890241a631c18900819570419170414570418cd0418ca0415c90414c30410130c0 3 42 32 3 41 29 (.LM 11 0x29040a56041a47041a450410295800291c0029140a43581a431c1a431410290c0 1))))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R0_pos3 : ckA 11 513 2 8 2 42 0xa82198218721682158218421a321932173216321532143211731143107310431a730873068305830a430843074306430543064205420832073206320532043201820142013200820042003200722072303220323 [] [(34, 15, 7), (16, 34, 7)] [] (.L 77 0x9052c12d11410242c00112c04522c19012c10122c000b0404932c19122c14cc2c12e20410244800133000222c09224814d430150d3018922c102248001434089048190148150e3414481410248800240400259000143800269430279800165000175830289c00248400218000207c001f78002174001e7000185c000d3000122c000c2c000b28000e24001120000a1c00081c0029a0302388301b74201a7020196030155030154c30154830154430062420041c20144c001348001244001240000e3400241400081400290c00060c001b08001908002304002204001204000404001a000015000 11 36) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R0_pos1 : ckA 12 1089 2 9 2 26 0xb921a92198217921592194215421b321a321432114310431b4306430543064205420532043201420132004200320082203220323 [] [(17, 9, 7), (10, 17, 7)] [] (.L 52 0x50420120b10101420000b2002d420150120101420000804050c20121104101430001120051130144c2010113000142c02c450144a3015013015012c12c61010144400140400155000165430175800135020185c00134000103c000c2000081c000b18000714000614001960301244300e3c200d30300d2c300314200c28001410000610001908001204001104000c04000b04000304000e00000d000 8 20) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R0_pos2 : ckA 12 1057 2 9 2 35 0xb921a92198217921592194215421b321a321432114310431b830983079305930b430943084307430742064209320832073206320432019201320092003200822082303220323 [] [(26, 13, 7), (14, 26, 7)] [] (.LM 56 0xd04035a04101a34068934168f24100f2403d024140a24101028041128144b28101a3c00112c068e3c144c2c101d68001e74001130001f7830207c001344001c7420144c30082c200828200824202180001c64001960001550000c1c000818002284301b6830176020165430124430124030123c30051c20041820114000103c000f38000c2c000b28000d24000a2400220c00050c001608001b04001a040004040017000012000 1) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R0_pos0 : ckA 13 2209 2 10 2 26 0xca21ba21a9218a215a21a4215421c321b321432114310431c4307430543074206420542063205320432013200320092203220323 [] [(17, 9, 7), (10, 17, 7)] [] (.L 58 0x2c604100604000818000920300c24000b1803112412c118101124000b0400060404412412c80411880410090400080400492012540410142405072410141c050c1c101430051130101130025150144a30150130101444001404001550001654301758000c1c00135020051c20185c00134000103c000b20000510001960301244300e3c200d30300d2c300310200c2800092000091c000818001908001204001104000c04000304000e00000d000 1 11) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R1_pos3 : ckA 11 33 2 8 2 15 0xa821a72197218721672157217421a3217321173107310870072207230322 [] [(12, 3, 23), (3, 13, 23)] [] (.LM 21 0xd0c00c734134e0c100e0c00070c00cc3810cc1c100c1c000e30000c2c000b28000928200920000818000614000414200e34000d1c000e080004040007000 3) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R1_pos1 : ckA 12 1057 2 8 2 17 0xb821a821a72197218721672157217421b321a3217321173107310870072207230322 [] [(13, 3, 23), (3, 14, 23)] [] (.LM 23 0xe0c00c738138f0c100f0c00070c00cd3c10cd1c100d1c000f34000d30000c2c000a2c200a2400091800061400103c30081c300414200f38000e1c0010080004040008000 3) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R1_pos2 : ckA 12 545 2 8 2 15 0xb821b721a7218721672157217421b3217321173107310870072207230322 [] [(12, 3, 23), (3, 13, 23)] [] (.LM 21 0xd0c00c734134e0c100e0c00070c00cc3810cc1c100e30000c1c000b30200b28000928200920000818000614000414200e34000d1c000e080004040007000 3) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R1_pos0 : ckA 13 2593 2 8 2 17 0xc821b821b721a7218721672157217421c321b3217321173107310870072207230322 [] [(13, 3, 23), (3, 14, 23)] [] (.LM 23 0xe0c00c738138f0c100f0c00070c00cd3c10cd1c100f34000d1c000c34200c2c000a2c200a2400091800061400103c30081c300414200f38000e1c0010080004040008000 3) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R2_pos3 : ckA 11 33 2 8 2 33 0x94215421a3219321432114310431a730973087306830673058305730a430943084307430643074206420832073206320432018201320082003200722072303220323 [] [(29, 12, 7), (12, 30, 7)] [] (.LM 63 0x1d24076024174e24102024000e24081e24178f24138f24101e3c001d38000f24078d3c174c3813d024140a24101e34001d30001028078c34175e30140b28175e24178c24100f3400102c00207800144000133c001f8020165030154c300828200824201f70001c6c001758001754000b1c000818001a6c20185c30114030113c30051c200418202074001e7400196000124400103c000f38001e30000e30000d30000b28000c24000a2400050c001908001e04000404001a000012000 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R2_pos1 : ckA 12 1057 2 8 2 32 0x94215421b321a3219321432114310431b73087306830673058305730b43084307430643074206420832073206320432018201320082003200722072303220323 [] [(27, 12, 7), (12, 28, 7)] [] (.LM 62 0x1b2406df2416ce24101f24000e2407dc24170f24138f24101c3c001b38000f24070d3c16cc3813d024140a24101c34001b30001028070c3416dc30140b2816dc24170c24100f3400102c001f7000134000123c001e7c20154c301448300828200824201e68001a64001654001650000b1c000818001d7030186420175830114030113c30051c200418201f6c001c6c00103c000f38001c30000e30000d30000b28000c24000a2400050c001708001d040004040018000011000 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R2_pos2 : ckA 12 545 2 8 2 33 0xa4215421b321a321432114310431b730a73087306830673058305730b430a43084307430643074206420832073206320432018201320082003200722072303220323 [] [(29, 12, 7), (12, 30, 7)] [] (.LM 63 0x1d24076024174e24102024000e24081e24178f24138f24101e3c001d38000f24078d3c174c3813d024140a24101e34001d30001028078c34175e30140b28175e24178c24100f3400102c00207800144000133c001f8020165030154c300828200824201f70001c6c001758001754000b1c000818001a6c20185c30114030113c30051c200418202074001e7400196000124400103c000f38001e30000e30000d30000b28000c24000a2400050c001908001e04000404001a000012000 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R2_pos0 : ckA 13 2593 2 8 2 32 0xa4215421c321b321a321432114310431c73087306830673058305730c43084307430643074206420832073206320432018201320082003200722072303220323 [] [(27, 12, 7), (12, 28, 7)] [] (.LM 62 0x1b2406df2416ce24101f24000e2407dc24170f24138f24101c3c001b38000f24070d3c16cc3813d024140a24101c34001b30001028070c3416dc30140b2816dc24170c24100f3400102c001f7000134000123c001e7c20154c301448300828200824201e68001a64001654001650000b1c000818001d7030186420175830114030113c30051c200418201f6c001c6c00103c000f38001c30000e30000d30000b28000c24000a2400050c001708001d040004040018000011000 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R3_pos3 : ckA 11 513 2 8 2 13 0xa871a82198218721682158215721742173211731073107220723 [] [(7, 12, 17), (12, 8, 20)] [] (.L 17 0x30818100c20000c18030720130718100818000920000a2400061400051000040c000b2830020c20081c000718000b040002000 6 12) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R3_pos1 : ckA 12 1089 2 9 2 14 0xb981b921a92198217921692159215821842183211831083108220823 [] [(7, 13, 17), (13, 8, 20)] [] (.L 18 0x34818100d20000d18034720134718100818000920300a24000b2800061400051000040c000c2c30020c20081c000718000c040002000 6 13) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R3_pos2 : ckA 12 1057 2 9 2 14 0xb981b921a92198217921692168215821842183211831083108220823 [] [(8, 13, 20), (13, 9, 23)] [] (.L 18 0x3491c100d24000d1c03482413481c10091c000a2400061c200b2800061400051000040c000c2c30020c20092000081c000c040002000 7 13) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R3_pos0 : ckA 13 2209 2 10 2 15 0xca91ca21ba21a9218a217a216a2169215921942193211931093109220923 [] [(8, 14, 20), (14, 9, 23)] [] (.L 19 0x3891c100e24000e1c03882413881c10091c000a24300b2800061c200c2c00061400051000040c000d3030020c20092000081c000d040002000 7 14) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R4_pos3 : ckA 11 544 2 8 2 60 0xa871a7318731673157317431a8219821a721972187216821672158215721a4219421842174215421a3219321732143211731143107310431a73087306830673058305730a4308430743054308320732063204320183017301430182014201320087008300730043008200720042003200722072303220323 [] [(10, 1, 12), (1, 17, 12)] [(11, 51, 23, 11, 50, 23), (59, 48, 20, 59, 46, 17)] (.R 289 0xeb1bc1069bc12e5bc1ee5a410eb981aea981be398106a8c1be58c1aa58c1a658c1d032c1cc32c19c3281c831c1c431c1c811c1c411c1047181047141c740c1bb40c1ab40c19ec0c12ca0c1d350411b3041d6c041d2c041cac041c6c041c2c041bec041bac041aac041a6c041c6a041c2a041bea041baa041a6a0418e60413d10411d10411c30410268c000b28003a2400111c000a0c001104000904001128301024302a98002a94001544001444001440001340002a040034b8002ea8002ea400185400175000174c003a20000f14002e0c0008040030b8300f203031c00032bc0031bc001b60001a5c00123c003a2400321c00311c00331800330c00320c00310c0033040039e82031cc201d6c301c683039e00034c80034c40032c40032bc0031bc0030bc0034b80034a8002ba8002ea4002aa4002a98002a9400268c001e74001e7000174c00164800144400134000252c002c0c002b0c002a0c002c040023040037e02035d0302dbc2028b02028ac2028a82028a4202798302494201f7830196030195c30195830125420125020124c203be80039e00037d80035d0003ac80034c8003ac40034c40032c40031c00032bc0031bc0030bc0034b80035b00034b00032b00031b00030b0002fb0002eb00034a80031a80030a8002fa8002ea8002ca8002ba8003ba4002fa4002ea4002da4002ca4002aa4003b9c00329c00319c00309c002f9c002e9c002c9c002a9c00299c003298003198002f98002e98002b98002a98002798003b94003694002f94002a94002994002890003b8c002f8c00298c00278c00268c00258c002488002384002280001e74001e70001b60001a5c00185400175000154400144400144000134000123c00113c001538001138000f34001230000f30000d30003b2c00342c002f2c00252c000f2c003b28000b28003a24000a24003a20000b20000a2000321c00311c00111c000e1c000b1c000a1c003318000918000718000f14000d14000814000714000c10003b0c003a0c00350c00340c00330c00320c00310c002e0c002c0c002b0c002a0c00270c00260c000b0c000a0c00090c00070c00060c002108001f08003b04003a04003504003404003304003204003104003004002f04002e04002c04002a04002904002704002604002304001104000a040008040007040006040005040004040003040020000019000 11 51 23 11 50 23 (.R 179 0xecbe81ecbc01ee6b81ee6a81ee3a41ee68c1eb22c1eb12c1eaf2c1caf2c1c6f2c1c2f2c103ac8003ac4003abc003aa8003b98002f2c0ea6c81ea6c41ea3bc1ec3b81ea6a81ec3a81ec3981ea68c1ec38c1bf12c103a98003b2c00312c000f2c003b0c002e0c002a0c00260c00230c0e81c81e81c41e81bc10cab810caa81e81a81e81981ee68c10ca8c1e818c1c742c1c4a2c1bca2c13c12c1c66281be6281ba6281aa62818e6281ee70c198a0c10270c003bc0003bb8003ba8003aa8003b9c003b98003a98003a8c00342c000f2c002628002720003a04000b040e89c81e89c41ecac01ec1c01e89bc1ecab81ec1b81ecaa81e89a81ec1a81e81a81ecaa41eca9c1eca981e89981e81981eca8c1e898c1e818c1d322c1c722c1bf22c1c4a2c1c0a2c1bca2c1d012c1c412c1c012c1bc12c13c12c1c67281c27281be7281ba7281aa7281a672819a72818e7281c41281c01281bc1281b81281a81281a412819812818c1281ca7241c67241be7241aa72419a72418e72419ca241c81241c41241bc1241a812419c12419812418c12419ca2019c1201eca0412ca041e89041e880412c80410322c003128002f28002e28002a28002728002628002328002720000b04000a040009040008040c872c1c472c1c41281bc1281b81281a812819c12819812818c12819c12012c70412870412460413c504120504100f3400322c00272800321c00311c000f14000d14000f040007040006040005040 59 48 20 59 46 17 (.L 9 0xeeaa4103ba8003ba40efaa81ee3a81eeea4103be8003bb8003b8c0 41 59))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R4_pos1 : ckA 12 1090 3 9 2 61 0xb981b8419841784168418541b931a931b831a83198317931783169316831b531a531953185316531b431a431843154312841254108410541b84098407940784069406840b54095408540654094308430743054302940284025402930243019401540098009400840054009300830053004300832083304320433 [] [(10, 1, 15), (1, 13, 15)] [(11, 52, 26, 11, 51, 26), (60, 49, 23, 60, 47, 20)] (.R 304 0xef2c0106ac012e6c01f26a810ec9c1b2b9c1c249c106b901c26901ae6901aa6901d432c1d032c1a03281cc31c1c831c1cc11c1c811c1047181047141cb50c1bf50c1af50c1a2d0c12ca0c1d760411b4041dad041d6d041ced041cad041c6d041c2d041bed041aed041aad041cab041c6b041c2b041beb041aab04192704130d0411cd0411c304102790000b28003b24000d1c000a0c000d04000904001234301228301124302b9c002b98001648001548001544001444002b040035bc002fac002fa8001958001854001850003b24003b2000331c00321c003418000c1400340c00330c00320c002f0c003404000804003aec2032d02031bc301030301020303ae40035c80033c80032c40033c00032c00031c00035ac002cac002fa8002ba8002b9c002b98001c64001b6000185000154800144400134000262c002d0c002c0c002b0c002d040038e4202ec02029b42029b02029ac2029a8202598201e70301d6c3013582013542013502038dc0035cc0035c80035bc0035ac0030a8002ea8002b9c003c98003798003098002a98002994003c9000279000269000258c001f78001f7400195800174c00163c00123c0013380010380024040036d430289c30229020218c20207c301a64301a60301a5c30073c200438203cec003ae40038dc0036d4003bcc0035cc003bc80035c80033c80032c40033c00032c00031c00035bc0036b40035b40033b40032b40031b40030b4002fb40035ac0032ac0031ac0030ac002fac002dac002cac003ca80030a8002fa8002ea8002da8002ba8003ca00033a00032a00031a00030a0002fa0002da0002ba0002aa000339c00329c00309c002f9c002c9c002b9c00289c003c98003798003098002b98002a98002994003c90003090002a9000289000279000269000258c001f78001f74001c64001b6000195800185400164800154800154400144400134000163c00123c001038000d30003c2c00352c00302c00262c000c2c003c28000b28003b24000a24003b20000b20000a2000331c00321c000d1c000b1c000a1c003418000918000718000c14000814000714003c0c003b0c00360c00350c00340c00330c00320c002f0c002d0c002c0c002b0c00280c00270c000b0c000a0c00090c00070c00060c002208002008003c04003b04003604003504003404003304003204003104003004002f04002d04002b04002a04002804002704002404000d04000a04000804000704000604000504000404000304002100001a000 11 52 26 11 51 26 (.R 177 0xf0bec1f0bc41f27bc1f27ac1f24a81f27901ef32c1ef22c1ef02c1cf02c1cb02c1c702c103bcc003bc8003bc0003bac003c9c00302c0ee7cc1ee7c81ee4c01f03bc1ee7ac1f03ac1f039c1ee7901f03901c322c103b9c003c2c00322c000c2c003c0c002f0c002b0c00270c00240c0ec1cc1ec1c81ec1c010cabc10caac1ec1ac1ec19c1f279010ca901ec1901cb52c1c8a2c1c0a2c13012c1ca7281c27281be7281ae7281927281f280c19ca0c10280c003cc4003cbc003cac003bac003ca0003c9c003b9c003b9000352c000c2c002728002820003b04000b040ec9cc1ec9c81f0ac41f01c41ec9c01f0abc1f01bc1f0aac1ec9ac1f01ac1ec1ac1f0aa81f0aa01f0a9c1ec99c1ec19c1f0a901ec9901ec1901d732c1cb32c1c332c1c8a2c1c4a2c1c0a2c1d412c1c812c1c412c1c012c13012c1ca8281c68281c28281be8281ae8281aa82819e8281928281c81281c41281c01281bc1281ac1281a812819c1281901281ce8241ca8241c28241ae82419e8241928241a0a241cc1241c81241c01241ac1241a012419c1241901241a0a201a01201f0a0412ca041ec9041ec80412c80410332c003228003028002f28002b28002828002728002428002820000b04000a040009040008040cc72c1c872c1c81281c01281bc1281ac1281a012819c1281901281a012012c70412870412460413050412050410332c00282800331c00321c000c14000c040007040006040005040 60 49 23 60 47 20 (.L 9 0xf2ba8103cac003ca80f3bac1f24ac1f2fa8103cec003cbc003c900 42 60))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R4_pos2 : ckA 12 1089 3 9 2 62 0xb981b8419841784168418541b931a931b831a83198317931783169316831b531a5319531853175316531b431a4318431743154312841254108410541b84098407940784069406840b5409540854065409430843074305430294028402540293024301980194019300980094008400540093004300832083304320433 [] [(11, 1, 15), (1, 17, 15)] [(9, 53, 26, 9, 52, 26), (61, 50, 23, 61, 48, 20)] (.R 321 0x6bc41266c41f66ac1c2ba81f65a810ed9c1b6c9c1c639c1f6694106c8c1b278c1c668c1b268c1ae68c1aa68c13ce281d83241d43241a03201cf60c1c360c1b360c1a2e0c12480c1db7041dee041dae041d2e041cee041cae041c6e041c2e041b2e041aee041aae041cec041cac041c6c041c2c041aec041aac0418e70413d10412910412830410278c001128000b20000920003c1c000b0c00080c00110400080400070400112c30112030101c302c9c002c98001544001444001440001340002c040036c00030b00030ac00185400175000174c003c2c000f28003c1c002e1800071800350c00330c00300c000604003bf02033d42032c0300f18303be80036cc0034cc0033c80034c40033c40032c40036b0002db00030ac002cac002ca8002ba8002c9c002c98002694001b60001a5c00174c00144400134000123c002624002e0c002d0c002c0c002e040039e8202fc42029b82029b42029b02029ac2029a8202498202494201d6c301c6830125420125020124c2039e00036d00036cc0036c00036b00031ac002fac002c9c003d98003898003198002b98002a98002990003d8c00278c00268c002488001e74001e7000185400164800113c001538001138000f38001234000f340023040037d830289c30218c202088201f7830196030195c301958300538200528200434203df0003be80039e00037d8003cd00036d0003ccc0036cc0034cc0033c80034c40033c40032c40036c0003db80037b80036b80034b80033b80032b80031b80030b80036b00033b00032b00031b00030b0002eb0002db0003dac0031ac0030ac002fac002eac002cac003da8002ea8002ca8002ba80034a00033a00032a00031a00030a0002ea0002ca0002ba0002aa000349c00339c00319c00309c002d9c002c9c00289c003d98003898003198002c98002b98002a98003d94002a94002694002990003d8c00318c002b8c002a8c00288c00278c00268c002488001e74001e70001b60001a5c00185400175000154400144400144000134000123c00113c001538001138000f38000f34000f30003d2c003c2c000c2c001128000f28000e28000c28000b28003d24003624003124002624000b24003d20000b20000920003c1c000b1c00081c002e18000b18000818000718003d0c003c0c00370c00360c00350c00330c00300c002e0c002d0c002c0c00270c000b0c000a0c00090c00080c00070c00050c002108001f08003d04003c04003704003604003404003304003204003104003004002e04002c04002b04002a04002804002704002304001104000b04000a040006040004040003040020000019000 9 53 26 9 52 26 (.R 194 0xf49c81f6cc01f7cb01f63b01cb124103df0003d8c0031240f74f01f73f01f67c01f67b01f63ac1f63a81f678c1c7324103cd0003dcc003ccc003cb0003d9c0033240f27d01f27cc1f49cc1f43cc1f43c01f27b01f43b01f439c1f438c1cf6241cc8241c48241ce7201c6720103d24000c24303d9c003c9c000f30003624002720003d0c00330c00300c002c0c00270c00230c0f07d01f01d010cbcc1f49cc1f48cc1f07cc1f01cc1f48c810cbc01f48c010cbb01f48b01f07b01f01b01f48ac1f48a81f489c1f079c1f019c1f6c8c10cb8c1f488c13c1301ce72c1c272c1b272c18e72c1db4241cf4241c74241cc8241c88241c48241cc1241ce8201ca8201c68201c28201b28201ae8201aa82019e82018e8201cc1201c412019c1201d281c1ce81c1b281c19e81c1a081c1a061c1a2e181a08181f6e0c19cb0c103dd0003dcc003dc8003dc0003db8003db0003cb0003c9c000f3000272c003424003324003320003120002820002720002e18000b0c003c04000c040009040008040006040f41d01f41cc1f41c81f41c01f41b81f41b01f01b01f019c13c1301cc12c1c012c1b012c19c12c18c12c1d81241d01241cc1241c81241c41241cc1201c81201c41201c01201b01201ac1201a81201a012019c12018c1201d011c1cc11c1b011c1a011c19c11c1b81181a011812c10c1f4b041f0b04130b04124b04120b0411cb04118b0410332c00302c002c2c00272c00232c000c2c000c04000b040d09f41cc12c1c012c1b012c19c12c18c12c13ca04130a0412ca04102c8c003424002820000f04000a040 61 50 23 61 48 20 (.LM 8 0x3dac003da80f70ac1f6cac1f70a81f6ca8103dc0003db00 43))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R4_pos0 : ckA 13 2181 4 10 2 64 0xca91c951a951895179519651ca41ba41c941b941a9418a4189417a417941c641b641a641964186417641c541b5419541854165413951365109510651c950a9508a5089507a507950c650a65096507650a5409540854065403a50395036503a4035402a5026501a901a501a400a900a50095006500a4005400942094305420543 [] [(11, 1, 18), (1, 14, 18)] [(9, 55, 29, 9, 54, 29), (63, 52, 26, 63, 50, 23)] (.R 318 0x6dcc1268cc1fe8b41cadb01fe7b010efa41beea41ce5a41fe89c106e941ba9941ce8941ba8941b68941b28941e03241dc3241a83201d780c1cb80c1bb80c1ab00c12480c1e39041e70041e30041db0041d70041d30041cf0041cb0041bb0041b70041b30041d6e041d2e041cee041cae041b6e041b2e04196904134e04128e04128304102994000e28000b20000920003e1c000b0c00080c000e0400080400070400133830132c30132030121c302ea4002ea000174c00164c001648001548002e040038c80032b80032b4001a5c001958001954003e2c000d28003e1c00301800071800370c00350c00320c000604003df82035dc2034c8301134301118303df00038d40036d40035d00036cc0035cc0034cc0038b8002fb80032b4002eb4002eb0002db0002ea4002ea000289c001d68001c6400195400164c00154800144400282400300c002f0c002e0c003004003bf02031cc202bc0202bbc202bb8202bb4202bb02026a020269c201f74301e7030145c201458201454203be80038d80038d40038c80038b80033b40031b4002ea4003fa0003aa00033a0002da0002ca0002b98003f9400299400289400269000207c002078001a5c00185000174000134000143c00113c0025040039e0302aa4302394202290202180301b68301b64301b6030054020052820043c203ff8003df0003be80039e0003ed80038d8003ed40038d40036d40035d00036cc0035cc0034cc0038c8003fc00039c00038c00036c00035c00034c00033c00032c00038b80035b80034b80033b80032b80030b8002fb8003fb40033b40032b40031b40030b4002eb4003fb00030b0002eb0002db00036a80035a80034a80033a80032a80030a8002ea8002da8002ca80036a40035a40033a40032a4002fa4002ea4002aa4003fa0003aa00033a0002ea0002da0002ca0003f9c002c9c00289c002b98003f94003394002d94002c94002a9400299400289400269000207c002078001d68001c64001a5c00195800174c00164c00164800154800144400174000134000113c000e34000d30003f2c003e2c000c2c000e28000d28000c28000b28003f24003824003324002824000b24003f20000b20000920003e1c000b1c00081c003018000b18000818000718003f0c003e0c00390c00380c00370c00350c00320c00300c002f0c002e0c00290c000b0c000a0c00090c00080c00070c00050c002308002108003f04003e04003904003804003604003504003404003304003204003004002e04002d04002c04002a04002904002504000e04000b04000a04000604000404000304002200001b000 9 55 29 9 54 29 (.R 194 0xfc9d01feec81ffeb81fe5b81d3324103ff8003f940033240ff6f81ff5f81fe9c81fe9b81fe5b41fe5b01fe9941cf524103ed8003fd4003ed4003eb8003fa40035240fa9d81fa9d41fc9d41fc3d41fc3c81fa9b81fc3b81fc3a41fc3941d78241d48241cc8241d69201ce920103f24000c24303fa4003ea4000d30003824002920003f0c00350c00320c002e0c00290c00250c0f87d81f81d810cbd41fc9d41fc8d41f87d41f81d41fc8d010cbc81fc8c810cbb81fc8b81f87b81f81b81fc8b41fc8b01fc8a41f87a41f81a41fee9410cb941fc8941341301d692c1ca92c1ba92c19692c1e36241d76241cf6241d48241d08241cc8241d41241d6a201d2a201cea201caa201baa201b6a201b2a201a6a20196a201d41201cc1201a41201daa1c1d6a1c1baa1c1a6a1c1a881c1a861c1ab0181a88181ff00c1a4b0c103fd8003fd4003fd0003fc8003fc0003fb8003eb8003ea4000d3000292c003624003524003520003320002a20002920003018000b0c003e04000c040009040008040006040fc1d81fc1d41fc1d01fc1c81fc1c01fc1b81f81b81f81a41341301d412c1c812c1b812c1a412c19412c1e01241d81241d41241d01241cc1241d41201d01201cc1201c81201b81201b41201b01201a81201a41201941201d811c1d411c1b811c1a811c1a411c1c01181a811812c10c1fcb041f8b04130b04124b04120b0411cb04118b0410352c00322c002e2c00292c00252c000c2c000c04000b040d89fc1d412c1c812c1b812c1a412c19412c134a04130a0412ca04102e94003624002a20000d04000a040 63 52 26 63 50 23 (.LM 8 0x3fb4003fb00ff2b41feeb41ff2b01feeb0103fc8003fb80 45))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R5_pos3 : ckA 11 33 2 8 2 61 0xa8719871a8319831873168316731583157319431843174315431a8219821a7219721872168216721582157219421842174215421a32193217321432117311431172107310431a730973087306830673058305730a430943084307430543083207320432018301820132008700830082003200722072303220323 [] [(33, 3, 0), (3, 34, 0)] [(7, 45, 23, 7, 44, 23)] (.R 241 0xcc3b41c83b41f22b01bee981f22981b43981ee1941b43941cc3881eaf841be68410e68419a5841ce5781ca57819617818a17819607818837818a170185e7010de701b431c1b031c19831c19431c1cc3181bc3181983181883181843181cef0c1b2f0c19af0c1cae0c196e0c18660c1ee10c1ce10c1ca10c1b210c19a10c19610c17a10c11c60c102178002f1800071800060c000a18303b84003384003284002584002580000d28000c28002d98002d94002894002c88001034000f30002d0c002c0c002aa03039e00038d80037d80033c80035c40033bc0032b8003cb40033b40032b4002fb0002db0002cac002ba8002ba4002aa4002f98002d98002e94002d94002694002890002688002c8400258400258000144000133c000c2800331800330c00320c00260c00250c0034d82030cc2030c82030c42027a4202398202394202390201f8020165030154c300b34200b302034c4002eb0002eac002e98002e9400279000318000248000307c00237c003b78002278002178002078001f74001758001754001034000e2c000d24000a24000b20001b78201a7420185c30114030113c301138300524200420203cec003ae40039e00038dc0038d80037d8003bcc0035c80033c80035c40034c4003abc0033bc0032b8002fb8003cb40033b40032b4002fb0002eb0002db0002eac002cac002ba8002ba4002aa4002f98002e98002d98003394003294002e94002d94002894002694002890002790003c88003388002c88002688003b84003384003284002c8400268400258400228400318000258000248000237c003b78002278002178002078001f74003c70003b70001e7000196000175800175400124400144000133c001034000f30000d28000c28000d24000a24003c1c003318002f18000718003c0c003b0c003a0c00330c00320c002f0c002e0c002d0c002c0c00260c00250c00220c00210c00070c00060c00050c001b08001908002204000404001a000012000 7 45 23 7 44 23 (.LM 110 0x3b780ef2781ee5781edc781ef3701ef2701c9e70103bcc003bc8003b940033840032780033700efccc1ee1cc1efcc81f33c81ee1c81efc941f26941cf2841ca1781cfc701ca1701cde70103ccc003c98002688003384003284003378003c700f22cc1f07cc1f03cc1f07c81f03c81f07981f03981f07941f03941986881cb3841ce2841ce2781ce2701f03701ced1c1cad1c19ad1c196d1c19af181f2d0c1032940035c80037d43038dc0039e0003ae4003cb40033b40032b4003388002270002d1c002f18002618003a0c001c0c0886cc1f2cb41f03b41cc3b41c83b41f07b01cc3881ce5781ca5781883701b6c1c1cc31c1c831c1be11819a1181cc318173b0c11ec0c1f260c18a60c1ea10c17210c1033b40032b4002d98002d94003a84002578002170002d1c002c1c003318002218002118003b0c00330c00320c002c0c00260c00250c001c0c0 30)) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R5_pos1 : ckA 12 1057 2 8 2 59 0xb871b731873167315731943174315431b821a8219821b72197218721682167215821572194218421742164215421b321a3219321732163214321187118311731143107310431b73087306830673058305730b43084307430543083207320432018301820132008700830082003200722072303220323 [] [(33, 3, 0), (3, 34, 0)] [(7, 47, 23, 7, 46, 23), (58, 44, 20, 58, 42, 17)] (.R 304 0x71dc01d43bc1e43b81bc3b01bc3a81ae69c1bc39c1ea0981aa6941e9f941d43881adb841e43841ea07c1c2d741e43701d676c19e16c18a16c1ae06c19e06c19a06c19606c18836c1c031c1bc31c1b831c1b431c1b031c1ac31c1a831c19c31c18431c17031c16c31c1d43181c03181b43181ac31819c31818831818431816c3181d710c1bb10c1a310c1b700c1b300c1ab00c19f00c18680c1d610c1ba10c1b610c1b210c1ae10c1aa10c1a210c19e10c17210c16e10c16a10c11c60c10217000216c00216800301800071800060c000a18303584002784002780000d28000c28003abc0035bc002fb00030a8002fa8002f9c002a9c002a98002d84002c84002a84001034000f3000390c002f0c002e0c002d0c002c0c002a0c0038e4202dbc202ca83038dc0035c40035bc0031b8002fb80030b4002eb40030b0002fb0002db0002eac002dac002cac0031a000309c002f9c002a98002798002794002694002888002e8400278400278000207c00134000123c000c2800351800350c00280c00270c0036dc2033d42029ac2024a020249c202498202494201e80201e7c20154c301448300b34200b302036d00030b80030b40030b00030a800309c002b98002998002888002d84002c84002b84002a84002784003a80003480002b80002680002580003378002478002170003a6c00226c00216c00206c002168001e68001654001650001034000e2c000d24000a24000b20001b1c0032c43032c030238830238430196c20186820175830114030113c301138300524200420203ae40038dc0036d00035c4003abc0035bc0039b80031b80030b8002fb80030b4002eb40030b0002fb0002db0002eac002dac002cac0030a8002fa80031a000359c00309c002f9c002b9c002a9c003a98002b98002a98002998002798003a94002794002694003588002888003584003084002e84002d84002c84002b84002a84002884002784002284003a80003480002b80002780002680002580003a7c00257c00207c002478002d74002a70002770002170001d70003a6c002b6c00266c00256c00226c00216c00206c001c6c002168001e68001c6800165400165000134000123c001034000f30000d28000c28000d24000a24003a1c00301c002b1c001b1c003518003018000718003a0c00390c00350c00320c00310c00300c002f0c002e0c002d0c002c0c002b0c002a0c00280c00270c00220c00210c00070c00060c00050c0019080017080023040004040018000011000 7 47 23 7 46 23 (.R 118 0xe87b01e9b9c1e9b981e9b941b2b1c103a6c002b1c0e9ca81e83a81e9c9c1e839c1e9b981e9b941eb9701e83701eb56c1e836c1aed1c1ae71c17300c103ae4003ad400397000307000356c002d1c00271c003a0c0eaee41e87d41e83d41e87b01e83b01e87a81e83a81e879c1e839c1e47701c07701e83701e43701d626c1e836c1b701c1d6f1c1b2f1c1aaf1c19ef1c1e6e1c19db1c171b1c1b461c19c61c17031c1b701819f0181eaf0c103abc0035bc003ab80039b800358800301c002f1c001b1c003018002d18002718001c0c00c7e81886d41eaebc1d43bc1e61b81e87b81d43881d676c1c2e1c1bee1c1b6e1c1aee1c16e11c1c061c1b461c1ac61c19c61c16c61c1d431c1c21181b61181ae11819e11816e1181d431811ee0c18a80c171a0c1035bc002fb0002fa8002f9c00398400397000276c002f1c002e1c00211c00351800221800211800350c002e0c002c0c002a0c00280c00270c001b0c001a0c0 58 44 20 58 42 17 (.LM 8 0x3a98003a940eaa981ea7981eaa941ea794103aa8003a9c0 38))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R5_pos2 : ckA 12 545 2 8 2 61 0xb871b7318731673157317431b821a8219821b721a721972187216821672158215721a42194218421742164215421b321a3219321732163214321187118311731143107310431b730a73087306830673058305730b430a43084307430543083207320432018301820132008700830082003200722072303220323 [] [(36, 3, 0), (3, 37, 0)] [(7, 51, 23, 7, 49, 23), (7, 51, 23, 7, 50, 23), (60, 47, 20, 60, 45, 17)] (.R 325 0x743ec179fd01f25c81ec3c41cc3bc1cc3b41f25ac1cc3ac1ba8a41cc3a41f22a01b689c1f219c1b9d8c1ec38c1ae9881ae9841f22841a62841d307c1ec3781ae9741a637410e3741ba2741a62741a227419e2741ec37410e37017461c1d031c1cc31c1c831c1c431c1c031c1bc31c1b831c1b431c1ac31c1a431c18c31c17831c17431c1763181d03181c03181b83181a431818c3181743181cb60c1af60c1c340c1bf40c1b740c1a740c18ea0c1ca40c1c640c1c240c1be40c1ba40c1b640c1ae40c1aa40c1a640c18e40c17a40c17640c17240c11c60c10237800237400237000341800071800060c000a1830298c002988002984000d28000c28003ccc0036c80033c80033bc0034b40033b40033ac0033a4002fa4002da4002da0003294001034000f30003b0c00330c00320c00310c00300c002f0c002d0c003aec2030cc2030c8202fb4303ae40033c40032c40034c00031c00034bc0033bc0030bc0031b80030b8002fb80036ac0033ac0034a40033a4002ba4002da00029a000299c00289c002b9400298c00298800298400228400144000133c000c28002b0c002a0c00290c0038e4202cb82026ac2026a82026a42026a020269c20208820208420165030154c300b34200b302038dc0034c40034c00034bc0034b40034a4002ea0002ca000298c00248c003c88003788002e88002888002788002680002478002378003c74002474002374002274002470002370002070001758001754001034000e2c000d24000a24000b20001d1c0035d030248c301b74201a7020185c30114030113c301138300524200420203cec003ae40038dc0036d4003ccc0036c80033c8003bc40034c40033c40032c40034c00031c00034bc0033bc0030bc0031b80030b8002fb80034b40033b40036ac0033ac0034a40033a4002fa4002ea4002da4002ba4003ca0002ea0002da0002ca00029a0003c9c00299c00289c003c94003294002b94003290003190003090002f90002e90002d90002b90002a9000299000259000348c00318c00308c002e8c002a8c00298c00248c003c88003788002e88002988002888002788003c8400298400278400228400268000307c002d78002978002478002378001f78003c74002e74002874002774002474002374002274001e74002470002370002070001e7000196000175800175400124400144000133c001034000f30000d28000c28000d24000a24003c1c00341c002e1c001d1c003418000718003c0c003b0c00360c00340c00330c00320c00310c00300c002f0c002e0c002d0c002b0c002a0c00290c00240c00230c00070c00060c00050c001b08001908002504000404001a000012000 7 51 23 7 49 23 (.R 0 0x0 7 51 23 7 50 23 (.R 117 0xf07bc1f1da41f1da01f1d9c1bee1c103c74002e1c0f29bc1f29b41f1eb41f03b41f2ba41f1ea41f03a41f22a01f1da01f219c1f1d9c1f2b881f2b841f3b781f03781f3b741f2b741f03741bb01c1ba91c17b40c103cec003cac003b7800347800301c00291c003c0c0f31ec1f07bc1f03bc1f07b41f03b41f07ac1f03ac1f07a41f03a41ec7781d07781f03781ec3781ec7741f03741c341c1bf31c1b731c1af31c1a731c1ef11c1a5d1c179d1c1c061c1a461c17831c1c34181a74181f330c103ccc003cc4003bc400341c00331c001d1c003418003018002918001e0c0f32cc1f31cc1f03cc1f07c81ee3c41f07c41ee3741cf21c1d311c1cf11c1cb11c1c311c1bb11c17631c1d061c1c061c1b861c1a461c17461c1d23181c23181ba3181a63181763181f2b0c179c0c1033bc0033b40033ac0033a4003b8c003b7800331c00321c00311c00231c002318002f0c002d0c002b0c00290c001d0c001c0c0 60 47 20 60 45 17 (.LM 8 0x3ca0003c9c0f2da01f29a01f2d9c1f299c103cb4003ca40 40)))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_R5_pos0 : ckA 13 2593 2 8 2 59 0xc871c7318731673157317431c821b8219821c721a72197218721682167215821572194218421742164215421c321b321a3219321732163214321187118311731143107310431c73087306830673058305730c43084307430543083207320432018301820132008700830082003200722072303220323 [] [(34, 3, 0), (3, 35, 0)] [(7, 49, 23, 7, 47, 23), (7, 49, 23, 7, 48, 23), (58, 45, 20, 58, 43, 17)] (.R 299 0x6c3e4171dc81e43bc1c43b41c43ac1b27a01c43a01ea09c1ae7981e9f981b1b841e43841ea07c1cae741e437010e16c1b206c1a206c19e06c19a06c1e436c10e16816c61c1c831c1c431c1c031c1bc31c1b831c1b431c1b031c1ac31c1a031c18431c17031c16c31c16e1181c83181b83181b03181a031818431816c3181c330c1bb20c1b720c1af20c1a320c18690c1c220c1be20c1ba20c1b620c1b220c1ae20c1a620c1a220c18620c17220c16e20c16a20c11c60c10217000216c00216800321800071800060c000a18302884002880000d28000c28003ac40033c00031c00031b40032ac0031ac0031a0002ba0002b9c001034000f3000390c00310c00300c002f0c002e0c002d0c002b0c0038e4202ec4202ec0202dac3038dc0031bc0030bc0032b8002fb80032b40031b4002eb4002fb0002eb0002db00032a00031a0002b9c00289c00289800279800288400288000207c00134000123c000c2800290c00280c0036dc202ab02025a42025a020259c202598201e80201e7c20154c301448300b34200b302036d40032bc0032b80032b40032ac0032a0002c9c002a9c002f88002e88002d88002c88002b88002988002888002884002284003a80003580002c80002780002680002578002270002170003a6c00226c00216c00206c002268002168001e68001654001650001034000e2c000d24000a24000b20001b1c0034cc3034c830248830248430196c20186820175830114030113c301138300524200420203ae40038dc0036d4003ac40033c00031c00039bc0032bc0031bc0030bc0032b8002fb80032b40031b4002eb4002fb0002eb0002db00032ac0031ac0032a00031a0002ca0002ba0003a9c002c9c002b9c002a9c00289c003a98002898002798003088002f88002e88002d88002c88002b88002988002888003284002f84002e84002c84002984002884002284003a80003580002c80002880002780002680003a7c00267c00207c002578002e74002b70002870002270002170001d70003a6c002c6c00276c00266c00226c00216c00206c001c6c002268002168001e68001c6800165400165000134000123c001034000f30000d28000c28000d24000a24003a1c00321c002c1c001b1c003218000718003a0c00390c00340c00330c00320c00310c00300c002f0c002e0c002d0c002c0c002b0c00290c00280c00220c00210c00070c00060c00050c0019080017080024040004040018000011000 7 49 23 7 47 23 (.R 0 0x0 7 49 23 7 48 23 (.R 104 0xe87b41e9ba01e9b9c1e9b981b6c1c103a6c002c1c0e9cac1e83ac1e9ca01e83a01e9b9c1e9b981eb9701e83701eb96c1e836c1b2e1c1b281c17320c103ae4003970003270002e1c00281c003a0c0eafe41e87b41e83b41e87ac1e83ac1e87a01e83a01e47701c87701e83701e43701e476c1e836c1bb21c1b711c1af11c1a311c1e6f1c1a1b1c171b1c1b861c1a061c17031c1bb2181a32181eb10c103ac4003abc0039bc00321c00311c001b1c003218002e18002818001c0c00c7e81eb0c41eafc41e87c01e61bc1e87bc1e616c1c701c1caf1c1c6f1c1c2f1c1baf1c1b2f1c16e11c1c861c1b861c1b061c1a061c16c61c1ca1181ba1181b21181a211816e11811ef0c171a0c1031b40031ac0031a000398400397000311c00301c002f1c00211c002118002f0c002d0c002b0c00280c001b0c001a0c0 58 45 20 58 43 17 (.LM 8 0x3a9c003a980eab9c1ea89c1eab981ea898103aac003aa00 39)))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3012_BASE : ckA 11 545 2 8 2 52 0xa821982187216821672158215721a4219421842174215421a3219321732143211731143107310431a73087306830673058305730a4308430743054308420742064205420832073206320432018301730182014201320083007300820042003200722072303220323 [] [] [(8, 1, 12, 13, 1, 12), (3, 39, 0, 3, 38, 0), (38, 18, 7, 38, 19, 7), (38, 19, 7, 39, 19, 7)] (.R 210 0x1820000d2000080c000804000704000d20300c1c302a98001134001034001030000f3000112c001424001124001024000f2400112000101c002a04002ea800175000174c00184400184000174000173c00183400173000182000171c0030b83031c00031bc0030bc0032a8002ca8002ba8002ea4002a98001b60001a5c001b5400184000114000173c00113c001034000f30002c2c001224002c18002a14002c0c002b0c002a0c002c04002dbc2028b02028ac2028a82028a4201d6c301c68300e44200e40200e3c2032c40032a8002da4002a9800299400289000258c002488001e74001e7000276000275c002658001b5400185000174c00164800184400154400163800183400112c000d2c001628001a24001824001724000e24000c24000a240018040017040016040033c830279830218c202088201f7830196030195c30195830062c2004242032c40031c00031bc0030bc0032a8002ea8002ca8002ba8002ea4002da4002c9c002b98002a9800279800299400289000258c002488001e74001e70001b68002760001b6000275c001a5c00185c002658001b54001a5000185000175000155000174c00154c00144c00164800134800184400154400174000144000114000133c00113c00103c001834001134001034001730001030000f30000d30002c2c00182c00112c000d2c001a24001824001724000c24000a24001820001120000d20000b2000171c00101c00081c002c18000b18000818002a14000a1400330c00320c002c0c002b0c002a0c00270c00260c000b0c00080c00070c00060c002108001f08002c04002a04002704002604001804001704001604000b040009040005040004040003040020000019000 8 1 12 13 1 12 (.R 28 0x585a810eb981aea981a815816975016d55016d54c12524c16d84016114016973c16113c161030160d301b032c19c32c12c6201b032019c32016101c16081c1b031819c318158a141ab20c19ec0c12c304100d040 3 39 0 3 38 0 (.R 36 0x69b5016d850169b4c16d44c168f4c15cf4c19964816973c1aa62019e620122604102658001b5000185000174000173c00173000262000171c05aa9816d05016105016d84015d84015d83c16103c15d83019832015d81c102a5800184000183c00183000272000181c00260c0 38 18 7 38 19 7 (.R 0 0x0 38 19 7 39 19 7 (.L 124 0x9d73c19d33c10275c00274c09d05c19cc5c19c75c19c15c19c14c19d84019c13c19d83019d81c15cf0414c90413c904102760002740002730001324000f2400271c09ec6019d16019cd6019ec4419d04419cd4419cb4419ec401b184019ec3419cc3419cb3419ec301b183019ec2c1b182c1b0d2c14da2414d72413d72419ec1c1b181c19c11c102c60002c44002c40002c34002c30001a24001724002c1c0007040b016019c1601b01441b014019c1401b01341b013019c13016942415d0241b011c14580414180413580413180411d804160c04140904130904101424001024000c24001804051824141824131824161104101824001104061124144b04102c60002c44002c34001124000b040b086019c8601b084419c8441b083419c8341b062c19c62c1441241b2a201b2a181a881819c8181a83181a880c160d04144d0412cd04102a20002720000d0406974c1a812019c12016080414480413480412c804101a5000274c001a4c00174c002a200008040 15 39))))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R0_pos3 : ckA 11 544 2 8 3 38 0xa73187316831673158315731843174315431a32193217321432118311431083104310821a4305430a82098208720682058208420832043201830173014300830073004300722072303220323 [] [(5, 2, 24), (2, 8, 24)] [] (.L 70 0x5090c10142400140c00090c05012415020c12420c10c60815160410090800060800160400090400425810442415022410831812451012480810c50810850412430411430410091400060c000918300b24001608001858301b60001a60000c2c001f6c001e68000d30000404000e3430071030217c002078000f38000a1c00238430228030248c00248800103c001228002590301d7c201c6c301968201348301140301d6400195c00175400165000092000051000250c00090c00050c001408001108000808001c040003040015000013000 3 20) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R0_pos1 : ckA 12 1090 3 9 3 39 0xb84198417941784169416841954185416541b431a4318431543129412541094105410931b5406540b930a93098307930693095309430543029402540194018400940084005400832083304320433 [] [(5, 2, 27), (2, 7, 27)] [] (.L 71 0x5480c10152000150c00080c05412015420c12020c10c60815570410080800060800170400080400425c10442015422010831812051012070810c50810850412030411430410081400060c000a20300a18300c2800170800195c301c64001b64000d30002070001f6c000e34000404000f3830091030228000217c00103c000b24002488302384301e80201a6c20259000258c001e68001a6000114000132c002694301d7030166020144c30124430175400081c00051000260c00080c00050c001508001208000708001d040003040016000014000 3 21) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R0_pos2 : ckA 12 1089 3 9 3 25 0x984079406940b54095406540b930a93098307930693095309430843054302940284024301840084004300832083304320433 [] [(6, 2, 27), (2, 8, 27)] [] (.L 44 0x60c20101830001820060830160b2016062016091810182c00182406142c16132c160224124608100918000c24000c20000d3000180800185c000e3400165c200f3830165000103c00142c000a2c20114000132c000b20000a1c00155030154c30124430052020051820041c20185000184c00081800050c0012080006080004040015000 8 24) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R0_pos0 : ckA 13 2181 4 10 3 30 0xa950c650a6507650ca40ba40a9408a4089407a407940a6409640a540954065403a503950365035402a50295026501950095005400942094305420543 [] [(6, 2, 30), (2, 8, 30)] [] (.LM 62 0x172005d82015c62015c91810172400182005c62416022010171800080805dd20174f2015dd18174f18120708101d3c000708075b3c175a3c15c21811c608100918000d24301034001240001448000718001650300b1c30185c001758001754001b3c000e2c001354200e3c20185c001344001a3c00113c001a38000f30000e28001c6c301c68301960300530200518200428201d6c001d68001d5c000f2000081c000f1800081800050c001908001808001708000404001c000 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R1_pos3 : ckA 11 33 2 8 3 24 0x9830873068305830a430943084305430a820982087206720572074207320432017301320073003200722072303220323 [] [(3, 14, 12), (15, 3, 12)] [] (.L 43 0x5cd24101724000d2403562415cf24101624000f2405ce3415912415d02415902413c32410173c001758001654001454201444000e34000d30001124000b30200824200b28001024000a2400091c00081800124430124030051c200418201348001644001740001640001738000f3800163400090c00050c000f080004040013000 9 23) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R1_pos1 : ckA 12 1057 2 8 3 24 0x9830873068305830b43084305430b820a820982087206720572074207320432017301320073003200722072303220323 [] [(3, 14, 12), (15, 3, 12)] [] (.L 43 0x5cd24101724000d2403562415cf24101624000f2405ce3415922415d12415912413c32410173c001758001654001454201448000e34000d30001224000b30200824200b28001124000a2400091c00081800134830134430103c30103830051c20041820164800174400164400173800163400090c00050c0010080004040013000 9 23) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R1_pos2 : ckA 12 545 2 8 3 20 0xa8309830873068305830b430a4308430b820a8207320432017301320073003200722072303220323 [] [(3, 10, 12), (11, 3, 12)] [] (.LM 34 0x130404cb0414c30410130c000b0404cb0c12c90c12c904100b2402c32414ca0c12c30412430410132c00124c201244001140000f40200f30000c2400082420091c000818000d3030051c200418200e3400132800090c00050c000b08000404000304000e000 1) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R1_pos0 : ckA 13 2593 2 8 3 20 0xa8309830873068305830c4308430c820b820a8207320432017301320073003200722072303220323 [] [(3, 10, 12), (11, 3, 12)] [] (.LM 34 0x130404cb0414c30410130c000b0404cb0c12c90c12c904100b2402c32414ca0c12c30412430410132c00124c201244001140000f40200f34000d2400082420091c000818000e34300c2c30051c20041820132800090c00050c000c08000404000304000e000 1) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R2_pos3 : ckA 11 513 2 8 3 12 0xa82098208720682058205720742073201730073007220723 [] [(1, 7, 17), (8, 1, 20)] [] (.L 17 0x20604100804000604020704118704100818000920000a2400061400051000040c000b2830020c20081c000718000204000b000 1 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R2_pos1 : ckA 12 1089 2 9 3 13 0xb920a92098207920692059205820842083201830083008220823 [] [(1, 7, 17), (8, 1, 20)] [] (.L 18 0x20604100804000604020704118704100818000920300a24000b2800061400051000040c000c2c30020c20081c000718000204000c000 1 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R2_pos2 : ckA 12 1057 2 9 3 13 0xb920a92098207920692068205820842083201830083008220823 [] [(1, 8, 20), (9, 1, 23)] [] (.L 18 0x2470410090400070402480411c80410091c000a2400061c200b2800061400051000040c000c2c30020c20092000081c000204000c000 1 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R2_pos0 : ckA 13 2209 2 10 3 14 0xca20ba20a9208a207a206a2069205920942093201930093009220923 [] [(1, 8, 20), (9, 1, 23)] [] (.L 19 0x2470410090400070402480411c80410091c000a24300b2800061c200c2c00061400051000040c000d3030020c20092000081c000204000d000 1 9) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R3_pos3 : ckA 11 513 2 8 3 21 0xa73187316831682158218421742164215421a32193214321183114311821043108210722072303220323 [] [(3, 16, 17), (17, 3, 20)] [] (.LM 30 0xa20028f20128620100a18000f2800103c00124004834010120c00100c04910c14110c101348000f38000e34000d30000c24000f2000091c00081800144c300b2830051c20041820124400114000140c000408000b040005000 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R3_pos1 : ckA 12 1089 2 9 3 20 0xb8319831793169316921592194215421b321a3214321193114311921043109210822082303220323 [] [(3, 14, 17), (15, 3, 20)] [] (.LM 29 0xa20028d20128620100a18000d28000e3400103804033810100c000e0c040f0c138f0c101140300c34201244000c24000d2000091c000818001348300b2830051c20041820103c000f3800130c000408000b040005000 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R3_pos2 : ckA 12 1057 2 9 3 20 0xb8319831793179216921592194215421b321a3214321193114311921043109210822082303220323 [] [(3, 15, 20), (16, 3, 23)] [] (.LM 29 0xa20028d20128620100a18000d28000e34000f3830113c04433c10110c000f0c04500c13d00c100c34201244000c24000d2000091c000818001348300b2830051c20041820114000103c00130c000408000b040005000 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_R3_pos0 : ckA 13 2209 2 10 3 21 0xc931a9318a317a317a216a215a21a4215421c321b32143211a3114311a2104310a210922092303220323 [] [(3, 15, 20), (16, 3, 23)] [] (.LM 30 0xa20028d20128620100a18000d28000e34000f3830113c04433c10110c000f0c04500c13d00c101244300c34201348000c24000d2000091c00081800144c300b2830051c20041820114000103c00140c000408000b040005000 8) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_BASE_a : ckA 11 545 2 8 3 61 0xa73187316831673158315731843174315431a72187216821582184215421a321932173214321183114311821083104310821a8309830973087306830673058305730a4309430843074305430a820982087206820672058205720a420842074208320732043201830173013200830073003200722072303220323 [(39, 32)] [] [(2, 8, 24, 2, 5, 24), (3, 21, 12, 3, 22, 12), (19, 3, 20, 17, 3, 17), (3, 48, 17, 3, 49, 20)] (.R 375 0x373c81c2fb01bf5a8191580191480189f64185f64189e641b01641915501895501c8e441a8e441c99381759381895381a8f38188b381b01381751341ccb341c8b34185a3018083017483016483018602c18192c17592c19972c18972c18572c18172c15122c164e2c1b012c181920175920164e20150c20138c20164b20138b20154a20150a20174318164318164e14138b141b011419c1141dbb0c1c7b0c1cb30c18190c17590c164e0c164b0c148b0c138b0c13060c1d810c1b010c19c10c181508151508120a081dac0419ec04165e04138b0412c304114304134f00134b0010060c000918302688000c24000c200026080029983032a8002ca4002ba4002c9c00326400205c002054002a3c000f38003334002a30002030001d30001a30001930000e3000332c000e2c00330c002308002208002008000f000032cc20228c200e3c2033c8003bc40032c40036bc0035bc0036b00035ac0035a8002c8800268800248800228000207c0020540015380011380011340011300021080020080014080036040030c4201d7c2013443038d80037d40035bc0030bc002fb0002ba400268400268000248000228000218000227c00217c002078001f78002064001e64001d6400245000155000144c001448001348002a44002a3c002a38001a3000143000192c00142c000e2c000c2c000a2000360c000b00003ae03039dc3034d82034d4202ebc202aac201c78201048200a30200a2c203be8003be4003bd80036b00030b0002fb00034a8002fa8002ea8002ca4002aa0002c9c00299c002c88002c64002264001e64001c6000265c00225c00215c00205c00205400155000153800103400332c00322c00182c00172c00122c000d2c001728000c20000b20000a20000a1c00190c001904003cec302db03025a020249c201b68301b64301b60301b5c30165430052020041c203be8003be4003bd80038d80037d40033c8003bc40032c40036bc0035bc0030bc0036b00030b0002fb00035ac0032a8002fa8002ea8002ca4002ba4002aa000299c002790002690002c8800268800248800268400268000248000228000218000227c00217c00207c002278002078001f78002c74002168002c64002264002164002064001f64001e64001d64001c6000265c00225c00215c00205c00235800245400225400205400245000205000155000144c001448001348002a44001d44002a3c002a38001d38001938001538001138000f38003334003234001134001034000f34000e34002030001d30001930001430001130000e30003b2c00332c00322c00242c00182c00172c00152c00142c00122c000e2c000d2c000c2c001528001428000c24000c20000b20000a20001d18001918000c18003b14000c14000b14000814000614003c0c003b0c00360c00330c00320c00120c000c0c000b0c00080c00060c00050c003b08002708002608002408002308002208002108002008001608001508001408000b08000a08003604002d04002c04001e04001d04001904000404000304002a00002500001b00001900000f00000d000 2 8 24 2 5 24 (.R 73 0x84c64174d381c99301a803018992c18942c184c20180c2014940c154b0c150b0c15480c15080c16460c12140810c608131900102264001d3400213000203000193000152c00142c00152000142000191800150c00140c0006080142901b0e64188e641b2238174b34184b30180b30164b3018083017483016483019a02c19202c18a02c18602c15602c15202c18192c17592c156020152020181920175920180b2017431816431815600c15200c18190c17590c180b0c12e008118508102fa800326400223800202c00192c001920000e2000190c000508000d000 3 21 12 3 22 12 (.R 97 0x9e414190b141bf60c1b360c14d20c10242c00241400360c00120c0b03741b03641b033019262c19082c1926201926141988141b03141dac0c14940c10262c002620002c0c00140c09822c19022c19822019c2141982141902141b270c15150c12fb08117b08120b08114b0810270c00150c003b08000b0800080800050809022c19022019c21419021417460c19c20c15420c1ec30812c308120308114308102f44001d30001d18000308046abc1b0174174b3017483019a12017431810e308122108174304102a44001d2c002620002120001d2000230c001d0c0b0b741c8c441a8c441b222c19a22c19222c174e2c17482c19a020186020185920174e20174e1418d60c174e0c12e208102164001d38003230002a3000222c00202000160c0003080 19 3 20 17 3 17 (.R 19 0xc2c0c1b1d0c1b190c102c74002c640b0c741b05741b0c641b05641b2f301bd1301b0530102f44002c140bc3441b2714102714002f0c00110c0 3 48 17 3 49 20 (.LM 12 0x32000caa001c8d001032a80032340c91a81c913410324400320c0c83441cb10c10310c0 0))))) = true := by decide +kernel

private theorem cert_L2_M2_R2_pm3021_BASE_b : ckA 11 545 2 8 3 62 0xa73187316831673158315731843174315431a721872168216721582157218421742164215421a32193217321632143211431182117210431a830983087306830673058305730a430843074305430a820982087206820672058205720a420842074208320732043201830173013200830073003200722072303220323 [(36, 223)] [] [(2, 8, 24, 2, 5, 24), (3, 21, 12, 3, 22, 12), (19, 3, 20, 17, 3, 17), (3, 48, 17, 3, 50, 20)] (.R 285 0x374cc1f31c81e2ec01e2db81e36b41e2db01de4a01da89c1e36981b769819e88c1a248c198e44198f381d0b341ccb3416483017d92c17d72c15122c164e2c17d920164e20150c20138c20164b20138b20154a20150a201e3c0c1dbc0c1cf40c17d90c164e0c164b0c148b0c138b0c1a010c19010c120a08192904192804134f00134b0010060c000918300c24000c2000299000289000288c001f5c001f5400263c000f38003434002630001930000e3000342c000e2c00340c002108000f000033d0202084200e3c2034cc003cc40033c40032c40037b80036b40037a40037a00036a000369800207c001f78001f54001138001134002fc4201c782013443039dc003cd80038d80038b40030b4002fb4002eb4002db0002ea40036a0002da00029a000289c00207c001f74001e74001f64001c6400155000144c00144800134800264400263c00263800143000192c00142c000e2c000c2c000a2000260c002804000b00003be4303ae03035dc2035d8202bb8202bb4202bb02026a020269c201b74201048200a30200a2c203cec003ce8003ce0003cd8002ea40029a0003598002d98002c98002b98002694001b60001f5c001f5400155000103400342c00332c00182c00172c00122c000d2c001728000c20000b20000a20000a1c00190c003df0302aa4302294201a64301a60301a5c30165430052020041c203cec003ce8003ce00039dc003cd80038d80034cc003cc80033c80033c40032c40038c00038b80037b80030b80038b40036b40030b4002fb4002eb40036b0002db00037a4002ea40036a0002da00029a0002c9c00289c003398002d98002c98002b9800279800269400379000289000388c00368c00288c00278c00248c00207c001f78001f74001e74001f64001c64001b60001f5c002158001f54001f5000155000144c00144800134800264400263c002638001938001138000f38003434003334001134001034000f34001930001430001130000e3000342c00332c00182c00172c00152c00142c00122c000e2c000d2c000c2c001528001428000c24000c20000b20000a20000614003d0c003c0c00380c00360c00340c00330c00120c000b0c00080c00060c00050c002408002108001608001508000a08002a04002904002804000404000304002600002200001a00001900000f00000d000 2 8 24 2 5 24 (.R 55 0xe6d81e27b01da7b01937a41e369c1da79819803014940c154b0c150b0c15480c15080c10c6081319001037a400369c00389800193000152c00142c00152000142000150c00140c0006080de8a41e239c1da39c1e2d98164b30164830155f2c151f2c17d92c155f20151f2017d92017cb201cbc0c155f0c151f0c17d90c17cb0c118508103cc80037a0003898002d9800278c001f2c00192c00192000190c000508000d000 3 21 12 3 22 12 (.R 45 0xb360c14d20c10360c00120c0da80c14940c10280c00140c0a240c15150c10240c00150c09020c15420c10030800e6e010e6b01e2c981ccc4410e108102c9800264400333000210c0e36b01b38981b36981ccc44198c441cd93018560c19010c1929041033980033640033c80030c82030b80038b00036b0002ea400299000263000160c0003080 19 3 20 17 3 17 (.R 5 0xc380c10380c0e2c0c102c0c00110c0 3 48 17 3 50 20 (.LM 12 0x33000ce6001ccd001033980033340cd1981cd13410334400330c0cc3441cf20c10320c0 0))))) = true := by decide +kernel

private lemma pm_cases_L2_M2_R2 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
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
  have Y := lay_of (n := n) (Z := 11) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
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
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_m1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0xa4315431a421542143211431142104310421a4205420a3204320143014200430042003220323 1) 1 = true ∧ ei (cd 0xa4315431a421542143211431142104310421a4205420a3204320143014200430042003220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa4315431a421542143211431142104310421a4205420a3204320143014200430042003220323 1) 0 = false := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 2 ∨
      lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_m0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa32043201320032003220323 0) 1 = true ∧ ei (cd 0xa32043201320032003220323 0) 8 = 2 + 1 ∧ b1 (cd 0xa32043201320032003220323 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; have h2 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) ≠ 2 := fun h => hne (Or.inl h); have h3 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) ≠ 3 := fun h => hne (Or.inr h); rcases (show lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 0 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 1 by omega) with hv | hv <;> (rw [hv]; decide)
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa32043201320032003220323 1) 1 = true ∧ ei (cd 0xa32043201320032003220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa32043201320032003220323 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
  rcases hm0 with hm0_2 | hm0_3
  · have hm2 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_2_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 0) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 1) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 0 = true := by decide
        have heq8 : ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183117211421083107210421a83098308730683058308430a8209820a72087206820672058205720a4208420742083207320432018301730182017201320083007300820072003200722072303220323 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    have hm3 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_2_m3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 0) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 1) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 0 = true := by decide
        have heq8 : ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 8 ≠ 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 0 = false := by decide
        have heq8 : ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact Or.inl ⟨hm0_2, hm1, hm2, hm3⟩
  · 
    have hm2 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨
        lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_3_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 0) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 1) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 1 = true ∧ ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 0 = true := by decide
        have heq8 : ei (cd 0xa8219821a72187216821672158215721842174215421a321932173214321183114311721083104310721a8309830873068305830a4308430a7208720682067205820572084207420832073204320183017301820132008300730082003200722072303220323 2) 8 = 8 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; have h1 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 1 := fun h => hne (Or.inl h); have h2 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 2 := fun h => hne (Or.inr h); rcases (show lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 0 ∨ lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 by omega) with hv | hv <;> (rw [hv]; decide)
    rcases hm2 with hm2_1 | hm2_2
    · have hm3 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_31_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 0) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 1) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 0 = true := by decide
          have heq8 : ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 2) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 1 = true ∧ ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 8 ≠ 2 + 1 ∧ b1 (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 0 = false := by decide
          have heq8 : ei (cd 0xa7318731673157317431a7218721672157217421732117310731a73087306830583084308320183008300722072303220323 3) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inl ⟨hm0_3, hm1, hm2_1, hm3⟩)
    · have hm3 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 1 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_M2_R2_32_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 0) 1 = true ∧ ei (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 0) 8 = 2 + 1 ∧ b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 1) 1 = true ∧ ei (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 1) 8 = 2 + 1 ∧ b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 2) 1 = true ∧ ei (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 2) 8 ≠ 2 + 1 ∧ b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 2) 0 = true := by decide
          have heq8 : ei (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 2) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_2]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 3) 1 = true ∧ ei (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 3) 8 ≠ 2 + 1 ∧ b1 (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 3) 0 = false := by decide
          have heq8 : ei (cd 0xa72187216821672158215721842174215421a3219321732143211431182104310821a82098208720682058208420832018301820083008200722072303220323 3) 8 = 8 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inr ⟨hm0_3, hm1, hm2_2, hm3⟩)


set_option maxHeartbeats 2400000 in
private lemma branch_L2_M2_R2_pm2012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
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
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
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
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1090) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2181) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k → Wc n (b p₂) false (a) (a + 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2593) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k → Wc n (b p₂) false (a) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k₁ → Wc n (b p₂) false (a) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e - 1) k → Wc n (b p₂) false (a) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R3_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R3_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp1
          subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (a + 3) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R3_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp1
          subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp2
          subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (a + 3) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (a + 3) (k + 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR3 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e - 1) k₁ → Wc n (b p₂) false (a) (e - 1) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (k + 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R4_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 7) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R4_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 7) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R4_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (show 11 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2593) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm2012_R4_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (show 11 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR4 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k → Wc n (b p₂) false (a) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R5_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 7) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R5_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR3 (a + 3) (a + 4) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R5_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_R5_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR3 (a + 3) (k + 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  have hR5 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k₁ → Wc n (b p₂) false (a) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 7) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_M2_R2_pm3012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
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
  obtain ⟨q0, hq0⟩ := full true (a) (a + 1) (e + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hmem : (e + 1) ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega)
  obtain ⟨q1, hq1⟩ := full false (e - 1) (e) (0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp)
  obtain ⟨q2, hq2⟩ := full false (a) (a + 2) (e - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp)
  obtain ⟨q3, hq3⟩ := full true (e - 1) (e) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hmem : (n - 2) ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega)
  have hR0_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 2) k → Wc n (b p₂) false (a) (a + 2) (k + 1) →
      p₁ ≠ q0 → p₂ ≠ q0 → Zo (2 * n - 1) (d q0 p₁) (2 * (a) + 1) = true → Zo (2 * n - 1) (d q0 p₂) (2 * (a) + 1) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ q0) (2 * (a) + 1) = true := by
      rw [Zo_rev (rev q0 p₂ hne2.symm) (bd q0 p₂ hne2.symm) (bd p₂ q0 hne2)]
      cases h : Zo (2 * n - 1) (d q0 p₂) (2 * (a) + 1)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 2) k₁ → Wc n (b p₂) false (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d q0 p₁) (2 * (a) + 1) = true → Zo (2 * n - 1) (d q0 p₂) (2 * (a) + 1) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq0) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e - 1) k → Wc n (b p₂) true (a) (e - 1) (k + 1) →
      p₁ ≠ q1 → p₂ ≠ q1 → Zo (2 * n - 1) (d p₁ q1) (2 * (e - 1) + 2) = true → Zo (2 * n - 1) (d p₂ q1) (2 * (e - 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q1 p₂) (2 * (e - 1) + 2) = true := by
      rw [Zo_rev (rev p₂ q1 hne2) (bd p₂ q1 hne2) (bd q1 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q1) (2 * (e - 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2593) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e - 1) k₁ → Wc n (b p₂) true (a) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ q1) (2 * (e - 1) + 2) = true → Zo (2 * n - 1) (d p₂ q1) (2 * (e - 1) + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq1) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ q2 → p₂ ≠ q2 → Zo (2 * n - 1) (d p₁ q2) (2 * (a) + 1) = true → Zo (2 * n - 1) (d p₂ q2) (2 * (a) + 1) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q2 p₂) (2 * (a) + 1) = true := by
      rw [Zo_rev (rev p₂ q2 hne2) (bd p₂ q2 hne2) (bd q2 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q2) (2 * (a) + 1)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2593) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq2
        subst e1 e2; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR2 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ q2) (2 * (a) + 1) = true → Zo (2 * n - 1) (d p₂ q2) (2 * (a) + 1) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq2) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k → Wc n (b p₂) true (a) (e) (k + 1) →
      p₁ ≠ q3 → p₂ ≠ q3 → Zo (2 * n - 1) (d p₁ q3) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ q3) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q3 p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ q3 hne2) (bd p₂ q3 hne2) (bd q3 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q3) (2 * (k + 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R3_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 7) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq3
        subst e1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 7) (v := 8) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq3
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq3
        subst e1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq3
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R3_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq3
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq3
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3012_R3_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 9) (v := 10) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq3
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 9) (v := 10) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq3
        subst e1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR3 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k₁ → Wc n (b p₂) true (a) (e) k₂ →
      Zo (2 * n - 1) (d p₁ q3) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ q3) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR3_step (fun k p hk1 hk2 hp => ne_of_wc_at (n - 2) (by omega) hp hq3 (by
        simp only [decide_eq_true (show (a) < n - 2 by omega), decide_eq_true (show (e) < n - 2 by omega),
          decide_eq_true (show k < n - 2 by omega), decide_eq_true (show e - 1 < n - 2 by omega),
          decide_eq_true (show e < n - 2 by omega), decide_eq_false (show ¬ n - 2 < n - 2 by omega)]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d p₂ y) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R4_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 7) (v := 8) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 7) (v := 8) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1090) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R4_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 8) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 8) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 8) (v := 9) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 8) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R4_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (show 4 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 8) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 8) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 8) (v := 9) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 8) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 8) (v := 9) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2181) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R4_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (show 5 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 9) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 9) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 9) (v := 10) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 9) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 9) (v := 10) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 9) (v := 10) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 10) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR4 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d p₂ y) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R5_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
        subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R5_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 7) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 7) (v := 8) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R5_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (k) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 7) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 7) (v := 8) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2593) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_R5_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 7) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 7) (v := 8) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 7) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (k) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 7) (v := 8) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := true) (u := 7) (v := 8) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 13 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq3; have e3 := wc_uniq bd rev anti fit w_hc3 hq3
          subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR5 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR4 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have w_hc3 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0
    subst e1 e3; exact hR0 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have w_hc3 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have w_hc4 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 0) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have e2 := wc_uniq bd rev anti fit w_hc2 hq2; have e4 := wc_uniq bd rev anti fit w_hc4 hq2
    subst e2 e4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_M2_R2_pm3021 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (ha2 : 2 ≤ a) (hae : a + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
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
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1090) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 8) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 8) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2181) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 5) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 5) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k → Wc n (b p₂) false (a) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 33) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 13) (f := 2593) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k₁ → Wc n (b p₂) false (a) (e) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k → Wc n (b p₂) false (a) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * k + 2) = true → Zo (2 * n - 1) (d y' p₂) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (k + 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 10) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (e) k₁ → Wc n (b p₂) false (a) (e) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d y' p₂) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, a + 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k → Wc n (b p₂) true (a) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d y' p₁) (2 * k + 2) = true → Zo (2 * n - 1) (d y' p₂) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y') (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev y' p₂ hne2.symm) (bd y' p₂ hne2.symm) (bd p₂ y' hne2)]
      cases h : Zo (2 * n - 1) (d y' p₂) (2 * (k + 1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = a + 3 ∧ k + 1 = e - 2) ∨ (k = a + 3 ∧ k + 1 < e - 2) ∨
                 (a + 3 < k ∧ k + 1 = e - 2) ∨ (a + 3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R3_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 1057) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R3_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2209) (l := [0, a - 1, a, a + 1, a + 2, a + 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 13 ∧ 13 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M2_R2_pm3021_R3_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 10) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (show 7 < 13 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR3 : ∀ k₁ k₂, a + 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (e) k₁ → Wc n (b p₂) true (a) (e) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d y' p₂) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift_qp (lo := a + 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 545) (l := [0, a - 1, a, a + 1, a + 2, a + 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 13 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  obtain ⟨sp, hsp⟩ := full true a e (a - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega))
    (fun h => by have hmem : a - 1 ∈ ({a, a + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega)
  have hsp_lt : lt (b sp) (2 * a + 1) + 2 * lt (b sp) (2 * e + 1) + 4 * lt (b sp) (2 * (a - 1) + 1) < 8 := by
    have := lt_lt (b sp) (2 * a + 1); have := lt_lt (b sp) (2 * e + 1); have := lt_lt (b sp) (2 * (a - 1) + 1); omega
  by_cases hsp_m : (32 : ℕ).testBit (lt (b sp) (2 * a + 1) + 2 * lt (b sp) (2 * e + 1) + 4 * lt (b sp) (2 * (a - 1) + 1)) = false
  · refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
      (fun p mask hm => ?_) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3021_BASE_a
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have w_hc := hc_std_m (s := true) (u := 2) (v := 8) (k := 1) (by decide) hc
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc
      have esp := wc_uniq bd rev anti fit w_hc.1 hsp
      subst esp; rw [w_hc.2]
      exact hsp_m
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 7) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y' (by decide) hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 8)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
      (fun p mask hm => ?_) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M2_R2_pm3021_BASE_b
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have w_hc := hc_std_m (s := true) (u := 2) (v := 8) (k := 1) (by decide) hc
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc
      have esp := wc_uniq bd rev anti fit w_hc.1 hsp
      subst esp; rw [w_hc.2]
      exact (show ∀ v < 8, ¬(32 : ℕ).testBit v = false → (223 : ℕ).testBit v = false by decide) _ hsp_lt hsp_m
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 7) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 7) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 8) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 8) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (show 3 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 2) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 2) (v := 8) (k := 5) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y' (by decide) hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
      · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (show 5 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR3 (a + 3) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit _gr near a e ha2 hae hR2 _hem full x y x' y' hxy hxy'
  have hen : e < n - 2 := by omega
  rcases pm_cases_L2_M2_R2 hn d b bd rev tri anti isl fit ha2 hae hen hR2 full hxy hxy' with h1 | h2 | h3
  · exact branch_L2_M2_R2_pm2012 hn d b bd rev tri anti isl fit ha2 hae hen hR2 full hxy hxy' h1
  · exact branch_L2_M2_R2_pm3012 hn d b bd rev tri anti isl fit ha2 hae hen hR2 full hxy hxy' h2
  · exact branch_L2_M2_R2_pm3021 hn d b bd rev tri anti isl fit ha2 hae hen hR2 full hxy hxy' h3

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4.sol
