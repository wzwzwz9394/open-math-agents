import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
Layout L2_R2 early branch, pair-mode 1012.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1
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
private theorem cert_pm_L2_R2_1_c1_0 : ckA 12 1089 2 9 0 63 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 [(2, 253), (1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 13 0x6204005a04005204005cc60054b6004ea6005ca8004e94005490004a90004884003a86003a00 1) (.LM 51 0x70e60070d8006cd400720c000e0c0066d600161f0066c00060b0001e2c005ab300283c005a04000c0400141b002c50001a28007c0c006e0c007afa006cde007af0006cd0005898002e58001c340052040076f20064d2004ea6004a9a00305f0076e80064bc0074ac005eac005698004e94004a90004c8800487c003260002238003c8a00367e003467002447003c08003408003600002400 57)) (.LM 57 0x60983058993056993050990058980060b00060ac0066c0006acf006cd40070d80072e300720c000e0c00161f001e2c00509800283c0052a3002c50007c0c006e0c005204000c04007afa006cde00141b007af0006cd0002e58001a28005a040076f20064d20054b6004a9a00305f0076e80064bc0074ac005eac00569800548c004a8c004c88004680003260002634003c8a003882003467002a4f0060a0003c08003408003800002a00 38)) (.LM 13 0xc04000a0400080400141b001217001013001a28001824001a20001c34001c3000203b002000 1)) = true := by decide +kernel
private theorem cert_pm_L2_R2_1_c0_nz : ckA 12 1089 2 9 0 8 0xb4205420432014200420083304220423 [(2, 253), (1, 254), (0, 254)] [] [] (.LM 6 0xc14000a10000e1b000612000604000e00 5) = true := by decide +kernel
private theorem cert_pm_L2_R2_1_c3_2 : ckA 12 1089 2 9 0 26 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 [(1, 253), (0, 254), (2, 4)] [] [] (.LM 26 0xa10000612000c14000608000e1800320800280800306600265200305c00264800101c002c5e00224a001223002c54002240002a3c00203c001e38001c3400142400183600162b001804001604 4) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R0_pos3 : ckA 12 1088 2 9 10 14 0xb4305430932043201930143014201320093004200320083204220423 [] [(3, 0, 15), (0, 6, 15)] [] (.LM 27 0xe0007140107100100140000100000062108080d0a18010a160100101000142000141c001828001600001a3300162800162400141c00101c001214000e1000080c000a08000804001a00001800000600 0) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R0_pos1 : ckA 13 2178 3 10 10 18 0xc5406540c5306530c430a43054302a4025402530154014300a4005300430094205320533 [] [(3, 0, 18), (0, 6, 18)] [] (.L 58 0xf1a0d0d0e0d001a1c001e0c000e0c0d0c1d0f160d07000d070c01001e2c000e180f002d070019001a1800160c001600000e0006183500121d00061d0c20190d001907080d0f000d0b000d0b20010920010b1801000e1000121f001624001e00001a00001800001c3e00163600203000202c001c2c001828002024001620001220002243000a2a000822001e34001a3000182c00121c00201800080c000a08000804002200002000000c00000600 3 15) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R0_pos2 : ckA 13 2177 3 10 10 15 0xc5406540a43054302a40254025302430153014300a400530094205320533 [] [(5, 0, 18), (0, 7, 18)] [] (.LM 28 0x1000081601081201001600001200000a25090c150b1a010b1801001218001624001620001800001a2c001828001620001220001c3700082a00062200061a00182c000c14000808000604001c00001a00000a00 0) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R0_pos0 : ckA 14 4357 4 11 10 19 0xd6507650d6407640d540b54065403b503650364026502540164015400b5006400a5206420643 [] [(5, 0, 21), (0, 7, 21)] [] (.L 59 0x101c150e1015001c200020140010140e0e21101815080015080e0100203000101c10003108001d001c1c001814001800001000071a39001421000a210d221d0e001d080c151000150c00150c22010a22010c1a01001018001423001828002000001c00001a00001e4200183a002234002230001e30001a2c00222800182400142400244700082e00062600061a002038001c34001a3000142000221c000c14000808000604002400002200000e00000a00 5 16) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R1_pos3 : ckA 12 65 2 9 10 10 0xa4315431b421a421432114310431083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 15 0x90c09001208000c08090e09060e0900121c001026001014000a10000612001218000e18000e08000e04000600 2 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R1_pos1 : ckA 13 2113 2 9 10 11 0xa4315431c421b421a421432114310431083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 16 0xa0c09001408000c080a0e09060e0900141c00122a001214000a1000101f000612001418000e18000e08001004000600 2 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R1_pos2 : ckA 13 1089 2 9 10 10 0xb4315431c421b421432114310431083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 15 0x90c09001208000c08090e09060e0900121c001026001014000a10000612001218000e18000e08000e04000600 2 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R1_pos0 : ckA 14 5185 2 9 10 11 0xb4315431d421c421b421432114310431083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 16 0xa0c09001408000c080a0e09060e0900141c00122a001214000a1000101f000612001418000e18000e08001004000600 2 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R2_pos3 : ckA 12 65 2 9 10 23 0xb840a8409840794069409540b830a830b430a4309430a42054209320432019301420093004200832083304220423 [] [(3, 15, 12), (16, 3, 12)] [] (.L 31 0xd160d0d120d001a2400160c031c2d0d18250e200d001824002230002444001c2c00264b00142e00102600284c00142000121c001018002a53000a1e00081a002c54002038001c34001a30001a2c00120c000a0c002c08000804001c00 3 13) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R2_pos1 : ckA 13 2113 2 9 10 23 0xc8409840794069409540b830a830c430b430a4309430a42054209320432019301420093004200832083304220423 [] [(3, 16, 12), (17, 3, 12)] [] (.L 31 0xd160d0d120d001a2400160c031c2d0d18250e220d001824002430002648001c2c00284f00142e001026002a5000142000121c001018002c57001e3b001e37000a1e00081a002238001a30001a2c00120c000a0c002c08000804001e00 3 13) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R2_pos2 : ckA 13 1089 2 9 10 30 0xc931c83198317831683185318431842118410841c830b8309830793069309530c4309430932083204320193014200930083004200832083304220423 [] [(3, 18, 12), (19, 3, 12)] [] (.LM 47 0x2428120a2912062912381500384800240c1226711c3a4d1c0649121a0d003a4c001a0c1d064d0d260d00264800243400380c00367200224a00366800224000140c00326a001e4200122a00326000305c002e58002c54001e38001c3000182c00162000121c002856000c2200081e003a70002634003814001414003a0c00260c000c0c002808000804001a00 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R2_pos0 : ckA 14 5185 2 9 10 75 0xd931c931a9319831793178316931683195318531d43194318431543195216521d421a4218421542143211841143108410431d840c8409840794078406940684095408540d830c830b830a8309830793069309530d430c430a430943084305430b42094208420742054209320832073205320432019401840193014301420098009400840093008300430042003200832083304220423 [] [(3, 38, 12), (39, 3, 12)] [(3, 58, 0, 3, 57, 0)] (.R 601 0x8e98008e0c00740c00300c000604188cfd399099470e99469061484c612638610338613f026126281d474c0d1c4c0d474a0d47480d3f480d3a020d034c052638051c1805181805260c050090e4009098008e98008e94008e90007e90004c70009060008c60004c50003830003030004c18004a0c00480c184d21184d190378e54870e53978e14892994792994692993f92994906994806993f0499390499479295494c954728954906954792913f9291494c91490691266071462661480c613f0c6125325126065125065118384d183a311d24311c24311824311c2231489219494c19263619182219254c0d244c0d3f040d3c040d39040d3978093c7009034c0900780c0078e40078e0009298006070004c6c00325000384c003a48003848003844003044003a3000243000780c004c0c004c083c84e1494e99492a954728913f08910c2271301271300c71260c6d263e610c2261261261263a51193a512606511c284d1d36491c36491c2849183a451c28451236311d2231263e253006252660192606193c760d26600d263e0d252a0d2606092660050090e00084e000929c006070003e60004a54003054004850003a50003850003648003a44003630003e24006018007e1000760c00600c003e0c00060800600426072526072149911d4991194990fd040cfd0402fd487ee53c84e1487ee1427ee1427ce10106c149069d1c48991b4899492a95492a914928914728914916912648750c2275302a71301271253c651f3461481c614812611f1261254855253c55253a55243a55183a55242855300655263a51243a511c3a511d2a514906514706511d2a491b22491d36451c36451d2a45182a391822311222311b1a3149062d1f34254806253006251f06254884191c36194906193006194802194202193f021947900d3f900d3a800d304e0d1f4e0d024e0d253c0d243a0d1e2a0d1d2a0d1c2a0d181c0d0b140d3b040d275009265009034e09488405487e05427e053f720500162800902400140c00120c00202b001e27007ee4007ee000324000304000303c002e3c003038003030003024007e1000300c007e040084fc0084f8003a64009060003a6000386000385c003a54003854003a5000385000384c003824008418003a0c00380c008404009108008908008cfc006098004e98004c7c00547400527000487000486c008e50008c4c008e1c009218009018008418007e18003618000c10008e0c000c0c005008000c04008d130048a200489e00489a001a1b00931c00911c009318009118008f18008f14008d140092fc0090fc008efc0084f8007ee40078e00058a80056a4004c94004c90004a9000488c004a78003e68003c64003a6000385c003c54009250003a50003250002a5000384c00284c003040002e3c002234002430002230007e1800221800800c007e0c00280c007e04008716007b02007afe007afa006ee2005cb3005aaf00448e002c6a002c66002c62002c5e00225600225200224e00911c0091180091080087040090fc0082f80078e4007ee0007ce00072e0007ad8006ed80070d4006cd0005eb8005eb4006098004484004c7c005474004874004274004c70004870003a70004c6c00486c003a6c00386c003e68003c64003e60003a6000385c003658004854003a54003854003254003054003648003048002a48002848003644003044002c44002a44002844002444002a38003634002230001a30003e240060180072080060040095270095230074e70066d60064d20062c30062bf00407f00407b00407700407300406f00103a000a3200932000931c00911c009318009118008f18008f14008d140091080089080087040092fc0090fc008efc008cfc0084fc0084f80082f80084f00078ec0080e80090e4007ee40078e4007ee0007ce00078e00072e0006ed80070d4006cd0005eb8005eb40058a80056a400609c00509c006098005098004e98004c94009290004c90004a9000488c004484004e7c004c7c004a78005474004c74004a74004874004274005270004c70004870003a70004c6c00486c003a6c00386c003e68003c64003a64009060003e60003a6000386000346000385c003658009254004854003a54003854003254003054009250008e50003850003250002a50008c4c00284c003648003048002a48002848003044002c44002a4400284400244400324000304000303c002e3c009038003038002a38002234002230001a3000922c00482c001628009024003e24003824003424003024008e1c00281c009218009018008418007e18006018002218007e10004810000c1000940c00920c00900c008e0c00800c007e0c004e0c004c0c00480c003a0c00380c00300c002a0c00280c001c0c00160c00140c00120c00100c000e0c000c0c007e08007608007208007008006608006208005008004e08004c08009004008404008004007e04007404007204006004001804000c04000a04000804000604006400004000 3 58 0 3 57 0 (.L 12 0x3f4c0d007e98007298007e0c3f8e994706993906993f720d3f300d39020d03300500720c 3 63)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R3_pos3 : ckA 12 65 2 9 10 18 0xb931a9319831793169319531b43194315431b421b321a321432114310431083204220423 [] [(6, 0, 15), (0, 7, 15)] [] (.L 30 0xb02010016000002000114010b1001010e01080c010a0a01001414001404001828001a30001c37001e3800101800160400122e000a1a00203c001214000a10000612002240001620002208001004000e04000c00000a00000600 0 11) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R3_pos1 : ckA 13 2113 2 9 10 17 0xc931a93198317931693195319431c421b421b321a321432114310431083204220423 [] [(6, 0, 15), (0, 7, 15)] [] (.L 25 0x80a01001014001000081415080e01080c0100141400162800182c001a33001c34001018000a1a001e38000a1000203f00122300061200142000101c002008001204000c00000a00000600 0 8) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R3_pos2 : ckA 13 1089 2 9 10 19 0xc931b931a9319831793169319531c43194315431c421c321b321432114310431083204220423 [] [(6, 0, 15), (0, 7, 15)] [] (.L 31 0xb02010016000002000114010b1001010e01080c010a0a01001414001404001828001a30001c37001e3800101800160400122e000a1a00203c001214000a10002243000612002444001620002408001004000e04000c00000a00000600 0 11) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R3_pos0 : ckA 14 5185 2 9 10 17 0xd931a93198317931693195319431d421c421c321b321432114310431083204220423 [] [(6, 0, 15), (0, 7, 15)] [] (.L 25 0x80a01001014001000081415080e01080c0100141400162800182c001a33001c34001018000a1a001e38000a1000203f00122300061200142000101c002008001204000c00000a00000600 0 8) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R4_pos3 : ckA 12 65 2 9 10 11 0xb931b431a4315431b421a42143211431043108320423 [] [(5, 1, 32), (1, 6, 35)] [] (.LM 20 0x1214091415090215001414000a040a10150a0215050c05001420001204000e26000e22000e1000080c00040e001424001014000c14001404000400 5) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R4_pos1 : ckA 13 2113 2 9 10 24 0xc931a931983179316931953194318431a5219521c421b421a42184215421432118411431084104310832083304220423 [] [(11, 3, 32), (3, 12, 35)] [] (.LM 34 0x1e38001c28001e0c0e24290f160d00242800160c1222291220290b180d00222800244400244000264800284f002a5000122a002c5400182c00202800122000141c001018002e5b001a33000a1e00081a002438001e2c002e0c00180c000a08001a04000800 14) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R4_pos2 : ckA 13 1089 2 9 10 11 0xc931c431b4315431c421b42143211431043108320423 [] [(5, 1, 35), (1, 6, 38)] [] (.LM 20 0x1214091415090215001414000a040a10150a0215050c05001420001204000e26000e22000e1000080c00040e001424001014000c14001404000400 5) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R4_pos0 : ckA 14 5185 2 9 10 24 0xd931a931983179316931953194318431b5219521d421c421b42184215421432118411431084104310832083304220423 [] [(11, 3, 35), (3, 12, 38)] [] (.LM 34 0x1c3e001c28001e0c0e24290f160d00242800160c1222291220290b180d00222800244400244000264800284f002a5000122a002c5400182c00202800122000141c001018002e5b001a33000a1e00081a002438001e2c002e0c00180c000a08001a04000800 15) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R5_pos3 : ckA 12 65 2 9 10 21 0xb830a8309830793069309530b4309430b420a42054209320432019301420093004200832083304220423 [] [(2, 11, 12), (12, 2, 12)] [] (.L 21 0x141c090e160900280800284c002648002444001c2c00204600142e00203c001e34001a2400142000121c001018000a1e00081a002838000a0c000804001c00 2 20) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R5_pos1 : ckA 13 2113 2 9 10 22 0xc8409840794069409540c430b430a4309430b420a42054209320432019301420093004200832083304220423 [] [(2, 11, 12), (12, 2, 12)] [] (.LM 43 0x1e240f16250f04250918090018240016240018080b1c250c04250c1e09001c24001e080012080f1a250e1a250f1609091609001a24002234002444001e2c00264b00142e00102600284c00142000121c001018002a5300203f00203b000a1e00081a001e34001c34001e30001c2c001624000a0c002a08001608000804002000 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R5_pos2 : ckA 13 1089 2 9 10 20 0xc8309830793069309530c4309430c420b42054209320432019301420093004200832083304220423 [] [(2, 11, 12), (12, 2, 12)] [] (.L 20 0x131c090e160900260800244e002444001c2c00204600142e00203c001e34001a2400142000121c001018000a1e00081a002638000a0c000804001c00 2 19) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R5_pos0 : ckA 14 5185 2 9 10 70 0xd931a9319831793178316931683195318531d4319431843154319521d421a4218421542143211841143108410431d8409840794078406940684095408540d830c830a83098307930693095308530d430c430a4309430843054308520d420c420b420a42094208420542093208320532043201930183014301420132009300430042003200832083304220423 [] [(2, 21, 12), (22, 2, 12)] [(3, 36, 12, 3, 38, 12), (0, 8, 15, 0, 4, 15), (54, 3, 32, 55, 3, 41), (3, 55, 0, 3, 54, 0)] (.R 353 0x387cd53e76d53e74d5030cd50a18790c0479264a75262a7502287126266d02266d26246d091a6d1c285d1b265d1c005d02005d1c285926045526044d2604491c36411b203d1b2039191a391b32351b20350226310026310814311b1e2d1e32291718290e1a25021a25001a251914250b14250d1221357619100e193b021935021937780d24380d1c200d1e4c090930091d2a091c2a091b2a09182a09142a09132a09122a09102a090f2a090d2a093b6c05070c05084c01044c010d32010a3201093001142e01132e01182a01142a01132a010f20010d20011504010076d80076d4002630003024007604007cec007ce8003e6000366000365c00365400364c00364800344800364000363c0080f8004c94004e7c00506c004e68007618006a18000e18000c0c004c08000c04004c0000850300469a00469600141b008708008704008504007ce80076d80070d40054a000529c004688004870002e58003a54002e50002c50002a50002e4c002a4c003648002a48003840002e40002c40002a4000363c002e3c002a3c00203c002e30001c2c001a28001c24001a24001420007618006a1800780c002e08002a08007604006a04002e00002000007f060072f20072ee0072ea0068d60058ab0056a700428a00225e00225a00225600225200224e00224a001a42001a3e00890c007ef4007ae80070d80076d40074d4006cd40072cc0068cc006ac80066c4005ab0005aac00428000506c00406c003e6c003664003660003a54003648003244003640002640003238002038003234002a34002234002034001c34002030003228001828001628001a24001424001208008b13006edb0060ca005ec6005cb7003c77003c73003c6f003c6b003c67000e32000a2600890c0087080087040085040080f8007ef4007cec007ce8007ae8007ce00078dc0076d80070d80076d40074d40070d4006cd40068cc006ac80066c4005ab0005aac0054a000529c004c94004688004280004e7c004c78004c74004a7400487000506c004c6c00406c003e6c00386c004e68003c64003664003e6000366000385c00365c003a58003858002e58003a54003854003654003054003850002e50002c50002a5000364c002e4c002a4c003648003448002a48003244003640002e40002c40002a40002640002e3c002a3c00203c003238002038002a34002234002034001c3400263000203000202c001e2c001c2c00182c001a28001828001628001a24001624001424004c2000182000142000122000201c00181c007618006a18002018001418000e18001214000c14004c10000a10008a0c00780c00200c00180c000e0c000c0c006008005c08004c08002c08002a08001a08001208007804007604006e04006c04006a04001204000c04000a04000604000404005e00004c00003c00003800003600003200003000002e00002a00002800002600001000000800000400 3 36 12 3 38 12 (.R 71 0x70d80070d4002e40002c40003638002e28003624001c24002c08000608002000001200001000387cd5023a5917384116384117044116044117363d17043d1b32391b1e2d1700290e32251b1a251d4c091b4c09034c09163a091038090f36090b18090718090318090a3c011038010f36011c28011b2601091a01081a010a18010818011004010f04010c0401090401007cd4004c74004c6c00384000363c003238003634003c28003224001a20006a0c004c0c003a08003808003608002008001e08001808001208002800002600001a00001800 0 8 15 0 4 15 (.R 31 0x1624002e14006c0c002e08036ad93670d5051e5d011e5d17203d17003d02202d0b36251b1c250b1c2517201d1720191714191706190f36151b121517001517200d172c09102c090f36050236051b12050f2001051201050801000800 54 3 32 55 3 41 (.R 1 0x6e0c 3 55 0 3 54 0 (.L 16 0x170405002e04000404170e05020e05170c05020605002e18000e0400060401061d170a19036c050216050b1205006c0c 1 23))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R6_pos3 : ckA 12 1088 2 9 10 10 0xb430543043201930143009300430042004220423 [] [(4, 1, 2), (1, 6, 5)] [] (.LM 19 0xc0c06040d06020d000c08000c04060a09060209060805000a08000604000a0f000e1400101c001223000c14000c10000608000404001200 3) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R6_pos1 : ckA 13 2178 3 10 10 11 0xc5406540543025401a4015400a400540053005320533 [] [(4, 1, 2), (1, 6, 5)] [] (.LM 20 0xc0c06040d06020d000c08000c04060a09060209060805000a08000604000e17000e0f00101c001220001427000c14000c10000608000404001400 3) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R6_pos2 : ckA 13 2177 3 10 10 24 0xc950a9508a507a50a650c540a5406540a53095306530a43054302a5029502a4025301a400a4005300942094305320533 [] [(6, 1, 5), (1, 8, 8)] [] (.L 45 0x11121d00221c00121c11161d09021d09140500222c00140411202d11182d111c250a10050a0c05001418001e2800223c00223800223000264400284c00161c002a53001a3a002c5400202c001a2c00182000161c002e5b002447002443000a22000a1a00081e00224000182c001c24001424001420000a0c002e08000e04000c04000804002400 7 17) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R6_pos0 : ckA 14 4357 4 11 10 35 0xdb51cb51ba519b518b51b751d651b6517651d641c641654136510651da60ba609b608b60b760d650b6507650b64065403b6036502b602b501b500b5006500a520a5306420643 [] [(6, 1, 5), (1, 7, 8)] [(3, 25, 0, 3, 24, 0)] (.R 56 0x101000320c00100c08021119020d08020d080e05001004000e0400060419380d080e05080c05070c05030c05001018001423001828003a6c001c30003c74002038000804003e7b00121300407c00366000224000162400380c00347200346e00244700428000345c002e58002648001a2c004487003263002a5a00284f001e37000a1a00386400101c000e1800361000440c000c0c000a0c002808003204000c04002a00001e00 3 25 0 3 24 0 (.L 5 0x1b100d00362000360c1b08211b300d 3 27)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R7_pos3 : ckA 12 1025 2 9 10 12 0xb43074307420732063205320432014200420083304220423 [] [(2, 7, 12), (8, 2, 12)] [] (.L 24 0x90a09001214001208090415091409001408001208000a080910090a0e09050e0900141c000e18000c14000a1000162b000612001424001220000e14001008000e08000604001600 2 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R7_pos1 : ckA 13 2177 2 10 10 12 0xc43074307420732063205320432014200420093304220423 [] [(2, 7, 12), (8, 2, 12)] [] (.L 24 0x90a09001214001208090415091409001408001208000a080910090a0e09050e0900141c000e18000c14000a1000162b000612001424001220000e14001008000e08000604001600 2 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R7_pos2 : ckA 13 2113 2 10 10 11 0xc4308430842083207320432014200420093304220423 [] [(2, 6, 12), (7, 2, 12)] [] (.L 23 0x80a09001014001008080415081209001208001008000a08080e09090c09050c09001218000a1a000a1000142700061200122000101c000c14000e08000c08000604001400 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R7_pos0 : ckA 14 4417 2 11 10 11 0xd43084308420832073204320142004200a3304220423 [] [(2, 6, 12), (7, 2, 12)] [] (.L 23 0x80a09001014001008080415081209001208001008000a08080e09090c09050c09001218000a1a000a1000142700061200122000101c000c14000e08000c08000604001400 2 8) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R8_pos3 : ckA 12 1025 2 9 10 11 0xb4307430543073206320532043201420042004220423 [] [(1, 6, 15), (7, 1, 15)] [] (.L 26 0x90e0500121c00120409021d090805001204000e04000804091011090c05070c05040c05001218000c14001010000a1000080c00142700142300040e001220000e18000c10000c04000404001400 1 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R8_pos1 : ckA 13 2177 2 10 10 11 0xc4307430543073206320532043201420042004220423 [] [(1, 6, 15), (7, 1, 15)] [] (.L 26 0x90e0500121c00120409021d090805001204000e04000804091011090c05070c05040c05001218000c14001010000a1000080c00142700142300040e001220000e18000c10000c04000404001400 1 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R8_pos2 : ckA 13 2113 2 10 10 10 0xc430843054308320732043201420042004220423 [] [(1, 5, 15), (6, 1, 15)] [] (.L 25 0x80c05001018001004080219080805001004000c04000804080e11080a05060a05040a05001014000816000e1000080c00122300121f00040e00101c000c14000a10000a04000404001200 1 8) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R8_pos0 : ckA 14 4417 2 11 10 10 0xd430843054308320732043201420042004220423 [] [(1, 5, 15), (6, 1, 15)] [] (.L 25 0x80c05001018001004080219080805001004000c04000804080e11080a05060a05040a05001014000816000e1000080c00122300121f00040e00101c000c14000a10000a04000404001200 1 8) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R9_pos3 : ckA 12 1025 2 9 10 14 0xb4306430543074206420542073206320532043201420042004220423 [] [(1, 9, 17), (10, 1, 17)] [(7, 1, 15, 6, 1, 15)] (.R 34 0x1818001804000e040c0a190c16150714050c10050016140014040010040b08150816050a120508120506120500182c001820000c14001610001010000a1000080c001604001a33001a2f00040e00142400162000122000141c001218001204000404001a00 7 1 15 6 1 15 (.L 2 0xc0c05000c04 1 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R9_pos1 : ckA 13 2177 2 10 10 14 0xc4306430543074206420542073206320532043201420042004220423 [] [(1, 9, 17), (10, 1, 17)] [(7, 1, 15, 6, 1, 15)] (.R 34 0x1818001804000e040c0a190c16150714050c10050016140014040010040b08150816050a120508120506120500182c001820000c14001610001010000a1000080c001604001a33001a2f00040e00142400162000122000141c001218001204000404001a00 7 1 15 6 1 15 (.L 2 0xc0c05000c04 1 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R9_pos2 : ckA 13 2113 2 10 10 14 0xc4306430543084207420542083206320532043201420042004220423 [] [(1, 9, 17), (10, 1, 17)] [(7, 1, 15, 6, 1, 15)] (.R 34 0x1818001804000e040c0a190c16150714050c10050016140014040010040b08150816050a120508120506120500182c001820000c14001610001010000a1000080c001604001a33001a2f00040e00142400162000122000141c001218001204000404001a00 7 1 15 6 1 15 (.L 2 0xc0c05000c04 1 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R9_pos0 : ckA 14 4417 2 11 10 14 0xd4306430543084207420542083206320532043201420042004220423 [] [(1, 9, 17), (10, 1, 17)] [(7, 1, 15, 6, 1, 15)] (.R 34 0x1818001804000e040c0a190c16150714050c10050016140014040010040b08150816050a120508120506120500182c001820000c14001610001010000a1000080c001604001a33001a2f00040e00142400162000122000141c001218001204000404001a00 7 1 15 6 1 15 (.L 2 0xc0c05000c04 1 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R10_pos3 : ckA 12 1088 2 9 10 70 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a42184215421432119411841143108410431a940b840a8409840794078406940684095408540b8309830793069309530b43094308430543029809420842074205420932083205320432019401840193018301530143014200940093008300530043004200832083304220423 [] [(7, 2, 36), (2, 13, 36)] [(53, 3, 32, 54, 3, 35), (3, 54, 0, 3, 53, 0)] (.R 555 0x2c4c004848003c4400603c00263400362c001e2c003628003028002028001e2800201c001a1c003014005810003810001810006a0c001e08001608000808001804000e040004040368d5356ed10a22592436492422492414491e484516364530043d1b262d0f142d02082d1838291038290f38291c24291b24291824291624290f24291b2229100c29191c1d101c1d0a0c1d10041d0d041d30021d0a2419182215181a151c26111b26111626110c24111316111c14111214112c0e112c04110f20090f1a090f10090b1009071009040e090d0a090c2405181a050f1a05121405020e050d0a05070805006ed4006ed000384800364800484400364400304400303400262c00482800382800242800581c004c1c001c1c001a14002410000e10002c08002008001008000a08002404377ad10a22910a226102265916364d2434491c34491b34491b26492438451838451b26450a1e410a383d2c043d1838351c263513362d13142d13042d1234291b26291c22292c041d26041d0e041d0d0815123411131a11071a110e5209100e09080e09050e09123405007ad000346400384c00364c00344800384400523800342800262800321c00141c003410001a1000680c002608002008001e08001c08000e08377ad13d74d13d72d1030ad124386d2438691a42651a22651b384d1c284d1c28491a22491c34451b34451c28452414452c543d2a423d21383d1c2e3d2c043d2a043d1928392904391904391c2635181c351b342d2652292452291c28291922291622291422291322291222291a16291008290f082914042913042930022910101d0e101d2c041d19041d0a041d0a021d1010190a02193474150d04153a02153402151a16111016110f16110d16110c16110b14111304110d04110702113a880d36760d265209194409141c09141a09131a09101a090f1a090e1a09081a09071a090b14090508093a6a05306a05070a050d0405006ac4006ac0002024001e24002020001e20001e1c002010001e1000121000120c0012040020270074d40074d00074c4003040002e40002e3c002c3c003038003028002c28003024007404007ae8007ae400386000385c00365c00365800385000384c00364c003840003824007ef400487800487000466c001620001018000e18007414006814000e14000c14001810001610000a0c000c04000a040082ff00181b001617008504004c90004a8c004c7800426800243000222c00242800222800861c00241800221400440800850e00509b004e9700428a0089080085000083000088e8007ae40074d4006ed4006ed0006ad0006ac4006ac00052a000529c00529800529000548400428000386c00426800386800366800346400385c00365800384c00284c003448003444002e4000383c002c3c00243c00342c00522800182400162000741400681400760c00740c001408007404006804006004003404008b13007d020070ee0070ea0070e6006cd70066d20056ab0056a7003e82003a73003a6f003a6b002a62002a5e002a5a00225200224e008908008504008500008300007ef4007cf00088e8007ae8007ae40078e4007adc0076d80074d4006ed40074d00072d0006ed0006ad00070c80066c80074c4006ac4006ac00068c00062c00064bc0060b8005eb40062b00058a80052a000529c005298005290004c90004a8c005484004280004c78004878003e78004870004270003c7000466c00386c00426800386800366800606400446400426400346400386000385c00365c00365800325800385000325000305000364c002c4c00284c003448003048002c48002848002648004c44004844003244003044002c44002a44002844002644002444003840003040002e4000383c002e3c002c3c00243c00203c005238003238003038002838002038002834002634002034001e34001c34002430001e3000262c00222c00202c001e2c001a2c00182c006028005228004c28004828002228002028001e28001628003824003024002024001e24001824002020001e20001c20001a2000162000861c001e1c001c1c001a1c00141c00121c00101c002418001818001418001018000e18007414006814002214001a14000e14000c14005810001610001410001210000e10000a10008a0c00880c00860c00760c00740c00120c00100c000e0c000a0c006008005c08005808005608005408005208004c08004408003208001a08001608001408000e08000a08000808008604007604007404006c04006a04006804006004001404000c04000a04000804000404005a00003a00 53 3 32 54 3 35 (.R 2 0x6c0c002c08 3 54 0 3 53 0 (.LM 96 0x623c0f60c530143d310e3d30322900606400621c301e65300e65192c3d300e3d16043d300e2931741d3a121d0f2c0900325800623c00323c00322800742400601c00321c002c08301e6519045931583d19023d1904293a06253a02250a4c1d301e1d19141d30021d1614090f02090786050f0e05070c0509080500603c00583c004c28002c28001e1c00141c00121c00121000740c001408008604003204001e04000c040a2299020859263c4519143d2c0e3d2c083d02083d2c043d30023d264829163629242429301e292604290f201d0a201d09201d0a1e1d0f3811093811163611091e110f18110918111b16110f16111b14110f14110902113a6a0d0a1e090f16090930050618051814050f1405430e05180a050c0805190405006a0c 15))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R10_pos1 : ckA 13 2178 3 10 10 104 0xca41ba41c941a9418a4189417a417941a6419641c541a54195416541c631a631c531b531953185316531c431b431a431943154312a5129512a4125411a511a410a5109510a410541ba50c950b950a9508a5089507a507950a65096507650c940a9408a4089407a407940a6409640c540b540a5409540854075406540a63096307630c530b530a530953085306530c430a430943084307430643054302a5029502a40294026402540253024301a5019501a401940164015400a5009500a40094006400540053004300942094305320533 [] [(8, 2, 39), (2, 14, 39)] [(0, 18, 18, 0, 4, 18), (86, 3, 35, 87, 3, 38), (9, 1, 2, 23, 1, 8), (3, 87, 0, 3, 86, 0), (0, 82, 18, 0, 81, 18), (29, 1, 18, 28, 1, 18)] (.R 1137 0xb166004ea200b15800b15400b350004e84004878008074005a74005874005670005c6c005a6c00566c00426c007668005a68004a5c00485800764c005c4c00364c007a44007a24007624008620008020007a20007620007220004020002e20001e20009e18001c1800121400101400400c00c80800b80800a808004808004608003a08002208001608001208000c0800060800360000260000240058bf5559bf511334ed3f80d53d80d55c08d53d76a113009913349113348d245c79225a792c5a75403c752d3c75023c752d3c712b36713b546d2e546d2d546d2c546d2b546d2d3c6d3b5c69245c69235c692d3c69133065135c61255e5d2f3e5d245c592e3c591b544d2d3c4d2e344d10344d3d04453904451a5c414304413d04253b0425323c212c3c214304214004213d04213b04213904212004211704210f04214fb8190e0a19091c15081c1520040d1e80091780091680090f80090e8009233c09242c096410095c10095410091110090b10090910090610090310094fb80517800552ac0151ac01569c011b54012a360113340112340100506800cd5400bf5400bf5000b93c00ad380080d4007aa00076a000549c00508c005e7c00467c008078006478005c78005a7800587800546c005c6800805c00805800544c003c4c00344800803c009238008e38008038006a3800263800a820001c1400b81000aa0c004008003c08002e08002c08002208002008001e08001608001408001008002e04002c04001c04003400040d7104037166bf6158bf5566b9555fb9555fb755030d5559bf515fb95108b9515fb7515cab515bab5156af495cab3d06ab3d56b93964b92556a121019d11499111470111356ee12a6ee1386ed9406cd5026cd53d76c9386ec93962c93974c53b5cb53b5ca93d52a13d46a13b46a12a429d2a349d02009940469140768d3d768d405c8d3d5c8d3b5c8d3b488d3d3e8d3b3e8d3b5c893b48892e46892a42892f5c7d235c7d325c792d5c792c5c79323e792e3e792c3a794004792c5a752e3e75323e71323e6d2e3e6d2a346d2e54692d54692c54692e3e693d26693b26693b48652e466126485d25485d2f3e5d40045d403c592e3c59242e594004593d804d3b804d2e3e4d23344d22344d1f344d1e344d1b344d00344d262e4d2a284d19284d18284d17284d1f044d1e044d17044d1a26493d2045392045010c454382413d7641397441416e413d5c413b5c413a5c41395c41375c413b48412e4641131a414304414104412c5a3d323e3d2d3e3d2c3e3d2c1c3d40043d356c39355a392c5a39131a395c10395c043956043949043947043940043936043913043913283565062d0d0e255cca21325c212c5a212e3c212012211712211112210f122143042140042155b8191112190e04195c02195502193b80150e18150e04150902150802155ccc0d57ba0d52ae0951ac09528a09518a093d80093b8009368009201e091f1e09171e09641c09201c091f1c091e1c09171c09161c09111c09101c090f1c090b1c090a1c09091c09081c09031c090a1009060a095fb8054eb8055cac053d80053b8005171c05161c05090c05080c050e040501b8015c9c01528a01518a01488a01478a013974011270010470011a5401184c01114c01104c010b4c010a4c011c3e011b3e011a3e01009110008a08008a0000972300971700ad3400a12c00a12000324400322c00222c00ca2800c82800202800222400202400202000161400160c00160400140400324700304300322f00302b00b95800b95400b94000b93800b92400b91c00b91400486400466400466000446000485c00465800484c00464c00444c00464000b81000b80400bf7000bf6c00bf640062a0005ca0005c90005c8c005a8c005a8800647c005c7c005a7c005c78005a78005a74005c64005a4000643c005a3c005a38005a2000be0400cd7c00c37c00cb70009ee0006ed40076c80074c80074c40076b80074b80074b4006ea800769000744000c838002834001a2400ca2000c820001a1c00121c00b81800aa18001218001018000e18001a14001814000c1000ca0c000c0c000c0400760000740000700000c99600c787006ee2002a37002833002a1f00281b00cb9000c98c00c98800c78800cd7000cb7000bf6c00b95800b15400b35000ab5000ad4000ab34007ef4007aec007ae80078e80082dc0070dc0080d8006ed8007ac80064a8007aa4004c94004c90004a9000808c005c8c004c8c00488c005a88004888004688005e7c008078005c78004878003e78005a74004674003e74003c74004664003664004460003660004c5c003654003450004c4c00364c00344c00364000344000b83800363800363400283400b820003a2000b81800aa1800ba0c00b80c00a808004c0800400800b80400aa0400a40400a204009e04004c00004000003e0000c18a00b57600b57200b56e00a75600a752009d4a009d46009d42009d3e007ef7007cf30068da00429a00429600429200428e00428a00348200347e00347a00347600cd9000cd7c00c17800cd7000bd6c00b15800b95400b75400ad5400b53800ad3800a73800ad3400ab30009d28008f000080fc0080f80080f40080ec0082dc007ac80068c80080b8007ab80076b80074b80072b8006eb80064b80062b8005cb4005cb0005ab0005aac0070a8006ea80064a8005ca8005aa80058a80056a8007aa4005ca000549c008090007690005290005c8c005c88005a88005488005484004e8400448400647c005c7c005a7c00587c00487c00467c003e70003c7000566c00546c00486c00466c00446c003e6c003c6c003a6c00386c005468004868004668004468004268003e68003c68003a68003668005c60003e5c005450003250003050002e50002a50008e4c00804c00764c00724c00344c00284c005c4000801400ac0800260800800400540400cf9b00af5b008d3200892a0085070085030060bf0060bb0060b70060b30060af0060ab00125e000a4e00cd9000cb9000c98c00c98800c78800cd7c00c37c00c17800cd7000cb7000c97000bf7000bf6c00bd6c00bf6400bf6000bb5c00b95800b15800af5800b95400b75400b15400ad5400b95000b75000b35000ab5000af4800ad4800ad4400b94000ad4000ab3c00ad3800a73800ad3400ab3400ab3000a12c009d2800c92400b92400b12400a12000932000b91c00ad1c00931c00b91400a51400a314009114008f14009d10009110008f1000930c008f0c008704008f000080fc0080f80080f4007ef40080ec007aec007ae80078e80074e4009ee00082dc0070dc0080d80070d8006ed8007ed4007ad40070d4006ed4006cd4007ac80076c80074c80072c80070c8006ec8006cc80068c80074c40072c40066c40064c40080b8007ab80076b80074b80072b8006eb80064b80062b8005eb80074b4006ab40062b4005cb40072b0005cb0005ab00072ac0064ac005aac00b2a80070a8006ea80064a8005ca8005aa80058a80056a8007aa40076a00062a0005ca00052a000549c005e94004c94008090007690005c90005290004c90004a90005c8c005a8c00508c004c8c00488c005c88005a88005488004888004688005484004e84004484004c80007a7c00767c00647c005c7c005a7c00587c00487c00467c005a78005878004878004678004478003e78005874004674004474003e74003c74007270005670003e70003c7000546c00486c00466c00446c00426c003e6c003c6c003a6c00386c007a68007668007268005068004e68004868004668004468004268003e68003c68003a68003868003668005c64004864004664003664005c60004c6000466000446000366000326000805c00485c003e5c00325c004658003c58003258002e58003654003450003250003050002e50002a50008e4c00804c007a4c00764c00724c00344c00324c00304c002e4c00284c007048002648008844007a44007244004c44003244007440007240005c40005a40004c4000484000464000364000344000264000224000803c00643c005a3c00583c00403c003e3c002e3c00223c00c83800b838006a38005a38005838004038003e38003c38003638002e38002c38002638002238002038001e38003634002834002634002034001c34001c30004c2c00322c00222c001c2c00ca2800c828004c28002028001c28001628007a24007624004024002e24002224002024001e24001c24001a2400162400142400ca2000c82000b820007220005a20005820004020003c20003a20002e20002c20002020001e20001c20001620001420001220001a1c00121c00b81800aa18001c18001218001018000e18008014007614002614001814001614001214001014000c1400b810007010006a10000c10000a1000ce0c00cc0c00ca0c00ba0c00b80c00400c001c0c00160c00140c00120c00100c000c0c00b80800ae0800ac0800a80800a40800a208009208008e08008c08008a08008608008408008208008008007a08007608007208007008002608001c08001008000c08000a0800ca0400be0400ba0400b80400b20400ae0400ac0400aa0400a40400a204009e04009c04008e04008004007a04007604007204002604000e04000c04000a0400080400040400a40000a200009c00009000008a00008800007600007400007200007000006400006000005600005400004c00004800003200003000002400002200002000001600001400000800000400 0 18 18 0 4 18 (.R 151 0x1c5a00cd6000b8d40064a8004674005a7000766c00726c00586c006468005868005068004658003258005a4c004c4c00484c00464c00324c00304c003640002640002c38002238004c20003a20002220001c20008a1800b00c00ac0c00ac0800a40800a208002008000a08009e04008004003a04001c04001204001004000404003800000a0000060000119166ab6103ab6103ab5956b1550d271d5c04d51336b11334b13238ad3234a91334892e5a75235a752d56713b5a6d39566d2c3a6d3b346d3b266d39266d327669287669225a692c3a69264a5d23485919485932764d245c4d235c4d195c4d185c4d32364d2e364d2d364d24364d23364d22364d19364d18364d2d344d26004d390445135c411b5a41131c41131a41133639131a396404391b0439110439133635478621264021004021321e212c1e21111e213d12213b12211d04211604211104210e04215602214504193b041500400d0e040d59a8090d36091b2609102209101c091012090d12090b12090a12090812090510090e0c095602095202095102091d80052e2605101c054010053d10053b10051710050210054f0c050e0c05090a05080a051c56012b380113360105260105080100b204000800 86 3 35 87 3 38 (.R 0 0x0 9 1 2 23 1 8 (.R 11 0x66d60066c40074b40062b4005a78004878004678004478003c5800ae0c002e04 3 87 0 3 86 0 (.R 213 0xb3000072c800b2a8008090007688005488007a7000647000924000b82c008e2c008a14007614001614007608004c08004808008a04008804007604006c04006a04005c04003a04002c0400220400160400c80000a400008e000022000020000016000014000010000006000002002a03650003495905013938c93934c94002913b3c892a26893d74713274713d64713256713d3471327a694986415c04395c062d47062d64ca296516293958212c04215602214400213900214502153b02150b021549b80d47b80d5c8a092c72090e1a093b020926020924020908ca0545b8053670053570053270052a70051d5c051d58053b48052e48051648053b32052e32051632051132050b32053226052c26052226054400050148013938010132016404015904015604015204015104014904014704011104011004010b04010a040108040103040101040100b9140072b00064ac007678005c74007470007270007a6800726800644c00584c00444c008e4400724400864000ca2c008e2c00162000b80c00b208001a0800ca04007004004c04004804003204007200000400450d715c05155903013d7ed53936b13236ad0200993b46792e46753a5a7139367132766d32546d3d64693d5069393669243c59225a4d32344d2c344d3920454710453910453936411b26414310413910414304413904415c6a3965102d47102d1022210b22214504153b041558cc0d5cac0d0d0a095c0209590209520209389e052e3005262e05242e05192e05262605242605232605192605182605002605161c056510053d10053b10053910051d10051610050210054504053d04053b0405380405360405350405160405393601133001020a01007ed4007ad4006cd400ac0c 0 82 18 0 81 18 (.R 0 0x0 29 1 18 28 1 18 (.L 186 0x56ab3500ad3400ab3400933600920849c80949100949060900c92400922000920c641d25641525494c29492029491c21491c0d00929800924000923864012549b89949009949b84149004149b83949883944223949b82949002949002149b00d49000d49900100b89800884400b84000b83800b82800922000b00c0090005cac994946995c04995c0299498e8d49048d4410455cac41564c415c02415600415cac39498e39562239471a395c04395604395600395cac29564c295c022956002949b821448e21471c215c16215c042147022158be0d5f160d23b2095cac095622095c1609561009260009087a0508640526100502b20148ac01009310008f1000ac9800b28c008e8c00ac44004c40008e38008e3400be2c00b82c004c2800ac20008e20006420004c20004608008e04007a0400640400200400140400b20000ac000003654703114901114701110138f50138c95c04995604994904995c029956029956009959808d47808d40488d02488d59448d59048d59028d47028d595489590289560245560045260441560041470239470039470a355fb82d5f022d5c022d260429560029327221260421470221560021470021320021478a154716150b00152480092348092302092600091000090a0009478a05327605237605227605327205326c053d6a05235c05223a05232c054722053d22053922054716052604054400051100051000050a000508000556a201568e01498e010576010276010176010e200156100100380400a200 77 86))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R10_pos2 : ckA 13 2177 3 10 10 84 0xca41ba41c941a9418a4189417a417941a6419641c541a54195416541a631c531b53195316531c431b431a431943154312a5129512a41294125410a5109510a410541ba50c950b950a9508a5089507a507950a6509650c940a9408a407a40a640c540a540954065403a90c530a530953085306530c430a4309430643054302a5029502a40294026402540253024301a401940164015300a4009400540053004300942094305320533 [] [(11, 2, 39), (2, 17, 39)] [(0, 13, 18, 0, 4, 18), (67, 3, 35, 68, 3, 38), (3, 68, 0, 3, 67, 0), (8, 1, 2, 12, 1, 5), (8, 1, 2, 18, 1, 8), (0, 64, 18, 0, 63, 18)] (.R 721 0x8b0c008b0800445800425800545400425400a248002e3c005438004438002c3800642c00582c00322c00242c002c2400182400162400321c007a18003808003608002808001808001008002c00001c00001a004597090e2aa9212c810e2a750e2a71022e6d1b425d2a4059224059214059212e592a44551d44551c4455212e550e26510e444d32044d51044917423d171c3d17043d164039212e39222a3932042d2c042d19042d12042d1640251722250c22250b2225400c2119041d3d9019125e091c2e091416090c1609080e093d9005125e054086013f8601437801164001202c010e2a010d2a010097080090f40086f000407c00527000526c00386000445c00425c004058004454005e48004038002e38002a34003e2c001c2c00402400222400801800840c00a208003208002e08002808002608002408001608000e08002404002a004093454597094b91094b8f09030d094389014884f50684f54390f1437ce50e74e10174e12a44852a4481204e7d202a7d29447129446d29426d22386d1c446121445d22305d223059202a592240552140552230552a1c5532604d304e4d27444d22384d32044d30044d1f30495106492f04491f044921403d291c3d2c5e392a5e392230391f2a391c2a391b2a39182a39172a39162a39002a39201e391412391312391804391704393a0239151c3519182d14182d12182d0e122d32042d1f042d0e042d1418290e1229201e25141e25131e25111e25101e250c1e250b1e250a1e250f1c2517042511042540022119101d42901948021942021940021944920d4088093f86094068093f68092c5e09295e091f50091924091824095122091922091822091722091422091322091222090c22090b22090822090722090f1c095116090716094886053a8605122205080c051104050190014878014068013f68013968013668010d50010450011540011f3c01133c011630011530010068080068000072d30086ec0086e8007ce400283000263000262c00282400262400910c0091080090f80090f0003a5000385000384c00364c003a48003a3800383800363800900400972000971c00447400447000427000426c00446000445c00425c004450009b2c005490005488005288005284004e8000527000a24800a244001e3000a22c001e2c001e28002024001e2400a21c00901800841800101800a20c000c0c005008000c0400520000500000a146009f37004ea200202b001e1b00a13c00a138009f3800a32400971c00910c008b080093000086f80058a80056a400609c004e9800589000447000426c00445c00305c003850002c5000364c002c4c002c40002a3c002c38002a38001e30002c2c001e2c002c28001e2800901800841800920c00800c003208009004008404008004007e04007a04003c0000320000300000993a008d26008d22008d1e00830a0079020078fe0078fa0078f6005cb3005aaf004a9a00347a00347600347200346e002a66002a62002a5e00a54000992800951c008b0c009108008f08008708008cf00086f00082f00086ec0086e80084e80078dc005eb8005eb4005eb0005ea8005ea400609c005890004a90005488005288004e88004888004484006880004e8000448000428000407c00447000446c00426c004068004460003e60003a60003860004058003a58003858003658003058002e58004054003a54003854003654003454003054002e54002c5400444c00324800304800264000403c00283c00263c00223c00203c007438006c38006a38005e38005838005438005238002a38001e38003230002430006424005224001c24008608001c08001208007404005e0400a74b00890f006aea0066de0062c30062bf00468b00468700468300104a001032000a3a000a2600a54000a13c00a138009f38009b2c00992800a32400972000971c00951c00971400931000910c008b0c00890c009108008f08008b0800870800a3000093000089000087000086fc0090f80086f80084f40086f00082f00086ec0086e80084e80076e8007ce40076e4007ae00074e00072e00078dc0086d80072d4006cd40080d0007ed00072d0006cd00076c8006cc80064c0005eb8005eb4005eb0005ea80058a80068a4005ea40056a400609c004e98005890005490004a90005488005288004e88004888005284004484006880004e8000448000428000747c00707c006a7c00507c004e7c00407c003e7800447400527000447000427000446c00426c003e6c00386c004068004460003e60003a6000386000425c00385c00365c00305c004058003a58003858003658003058002e58005854005454003e54003a54003854003654003454003054002e54002c54004450003a50003850002c5000444c003c4c00384c00364c002c4c00284c00a248005e48003e48003a4800324800304800284800264800a244003244003044002e44002844002644002444002c4000264000523c002e3c002a3c00283c00263c00223c00203c007438006c38006a38005e38005838005438005238002a38002838002638001e38005034001c34003230002830002630002430002230001e3000a22c00322c002c2c00262c00242c00222c001e2c001c2c00182c002c28001e28001c28001828001628006424005224001e24001c2400182400162400142400322000222000a21c00321c00221c00161c00101c009018008418001018001c14001214005010000a1000a60c00a20c00920c00240c00100c000e0c000c0c008808008608008008007e08007608007408006c08006a08006808006408006208006008005e08005808005208005008003e08002208001e08001c08001608001208000a0800a204009204009004008804008604008404008004007e04007a04007404005e04001c04001204000c04000a04000604000404008000007e00007800007200006800006600005200005000004600004000003e00003c00003a00002600001a00000800000400 0 13 18 0 4 18 (.R 99 0x528400425c00365c00545800485400365400744c002e4400423c00263c004238003a3800383800283800263800282c00222c00642400442400202400860c008608008008007e08002608001e08001208000a08007a04000404000a00000f4503850d438b090e2a6d2a42592a2a592a1c592454551b425502384d3a044d212e3d131c3d02123d1d44391c4439144439134439222c39212c391d2c391c2c391b2c39142c39132c39212a3914143936642d00322d0e2c2d1f242d14242d0e142d16042d14042d11042d3a022d38022d0e2c29222e25212e251b2e25102c25171e25221c25161c2532162532042500321d021215132809161c091318090f18090b18090916094302094002093f02091216050216050c12050b12053d0c050e2c01051c01050801000800 67 3 35 68 3 38 (.R 2 0x880c003608 3 68 0 3 67 0 (.R 85 0x68a400686c00744c006c4c00684c00644c00264800683c00523c00703800583800363800262c001c2c002624008020003e08001c08007004003e040010040004000e2ab13440a53412a5294281021c7d34126d02126d2c48551f1c4d36164d32164d34124d32124d02124d34044d32044d3a024d38024d13044929423d29363d1b2a3d291c3d34043d29043d2c54392942391b42392938392a2c393a26392912392c043938023913282d0e282d0e262d1344252942251b4225132025211e25131e25211c25131c2534042540062101062140880d40860d40020d0e2609131e09038605387a051d1c05131c05001c051f04051204050e2601020a0100860c 8 1 2 12 1 5 (.R 0 0x0 8 1 2 18 1 8 (.R 88 0x747c00707c006a7c008000003e0000030d0003010002fd3a267d38267d381c7d351c7d3a167d1f364d3a164d1b044d356c393826393626393a163913360940a20101a201436c01366801345201013a010126011f1c0100a3000068a4003e6c00764c00704c006c4c003e4c003e3800742c003e2c00360800a204003a0400260400a200006c000026000016005103010003011f02e91374e10b74e11f02e1341ea51f046d36684d3b644d34364d34044d1f044d1316391f04390e582d3a262d1f1c2d1b1c091312095124051d24051324050118014010010110015104014304014004013f04013b04013604013504011f04011304010c04010b0401080401010401002404001804 0 64 18 0 63 18 (.LM 22 0x7200398601397601396a013b26013b160139160100764c00762c00722c008600006a001374ed0b74ed0b70e53a1c4d3a3e393a3e2d383e2d437e01353e01007e00 0))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R10_pos0 : ckA 14 4357 4 11 10 99 0xdb51cb51da51ba519b519a518b518a51b751a751d651b651a6517651d741b741d641c641a64196417641d541c541b541a54165413b613a613b5136512b612b510b610a610b510651cb60da60ca60ba609b609a608b608a60b760a7608760da50ba509b509a508b508a50b750a750d650b650a65086507650d640b640a64096407640d540b540a540754065403b603a6037603b503a5037503650364035402b602a602b502a50275026501b501a5016400b600a600b500a500650064005400a520a5306420643 [] [(12, 2, 42), (2, 16, 42)] [(0, 20, 21, 0, 4, 21), (81, 3, 38, 82, 3, 41), (3, 82, 0, 3, 81, 0), (8, 1, 2, 13, 1, 5), (8, 1, 2, 17, 1, 8), (8, 1, 2, 25, 1, 11), (0, 77, 21, 0, 76, 21)] (.R 898 0xa75200a74400a74000a93c004a7c005478005278005078005274004a60005454003c5400c044004a40006c34007c30007630006c30004230003230002230001a2c00182c006c2000421c00221c00941800420c00be0800ae08009e08005208004a08004808002608001a08001408001008000c08000608003c00002a0000280053b54154b53d3a76c15708c1150099153a9525547d23527d2a4e79294e79284e79293e79255475293e7515367115546d2554612a3e611e4e55293e552a3a553e04496004452554412a3e413604353e04313b04313604312104311904311104310d202d0c202d4d0c2136042121041d11041d4aae1921040d197609117609107609293e09243e092530091318090d18095f0e09570e094f0e090a0e09080e09060e09030e094aae051976051176054da2014ca2015192011e4e01273c01153a01143a0100c34000b54000b53c00af2800a3240076c000488000547c00527c004e78005474007664004e54003e54003a5000764400884000844000764000604000202c009e1c009a1800ae1000a00c00c008004208003e08003208003008002608002408002208001808001408001208000e08003204002204002004003a004db181040d5d04035d61b54d53b54161af415aaf415aad41030d4154b53d5aaf3d07af3d5aad3d57a13d56a13d51a53557a12906a12951af255faf1151970d5197013064cd3b62c10262c13652c1346aa53654a50200993b48953b6c913b5491365491364a9136409136548d364a8d2a488d24548129547d2a407d2a4079273a792a4e75294e752a4075364a712a486d3b04652a3e612532612a4055233a55203a551f3a551e3a55003a55263255272c551c2c551b2c551a2c55192c55172c552004551f04551904553b2a511d2a513e78493c64493254492a48493e04493c04496006453b04453062413052412a3e41570e415704415104414404414204413b0441310441211a31191a31131a31111a31570e313e04313b0431101c2d10042d4d022157c01d21101d11101d50ae195702195002194d021957c20d52b00d4da4094ca2094d80094c80093676093576093176092122092022091922096020095f20092120092020091f20091920091820091320091220091120090d20090c20090a2009092009082009072009032009601809091809071809060a095aae0557a205367605192005112005080c05070c0510040501ae015792014d80014c80014380014280011466010466011d4e011b4c01134c01124c01094c011e40011d4001008008008000008d0f008d0300a32000971800970c00970000384c00263400243400243000382800be2400242400140c00140400120400384f00364b00382b00362700af4400af4000af2c00af2400af1000af00004a7000487000486c00466c004a64004a5400465400484800ae1000ae0400b55c00b55800b55000549400549000529000528c00548000547c00527c00547000524000b40400c36800b96800c15c0094cc0064c0006ab0006ca8006aa4006c9400c04400c04000be40001e3400c030001e2c001c2c00c01c00be1c00ae1800a018001018000e18000c1000c00c000c0c000c04006c00006a0000660000bf8200bd730064ce002e3f002c3b002c1b00bf7800bf7400bd7400c16000c35c00c15c00b55800af4400a74000a93c00a13c00b13400a32c00a1200074d80070d8006ed40078c80066c80076c40064c4004c94007690005490004a9000528c004a8c00547c004a7c00407c004870003c7000466c003c6c004468004c64003c5c003a58004c54003c54003a5400ae4000ae3000ae1c00ae1800a01800b00c00ae0c009a0c009e08004c0800420800ae0400a004009a04009804009404004c0000420000400000b77600ab6200ab5e00ab5a009d42009d3e00933600933200932e00932a0074e30072df005ec600449a00449600449200448e003a86003a82003a7e00c37c00c36800b76400c35c00b35800a74400af4000ad4000a34000ab2400a324009d2400a32000a11c0093140076e80076e40076d80076d40078c8005eb40076a8006ca80064a8005aa80058a80054a400549c00529c00509c007694006c9400549000548c00528c004e88005480004a80004880005078004e78004a78004678004078003e78004e74004a74004674004474004074003e74003c7400546c004064004e58003858003658003458003258002e58007654006854003a54002c5400765000544800424400404400324400423400323400223400a208002a0800160800760400c58700a54700831e007f16007af3007aef0056ab0056a70056a300569f001066001046001036000a56000a2e00c37c00bf7800bf7400bd7400c36800b96800b76400c16000c35c00c15c00bf5c00b55c00b55800b35800b55000b54c00b14800af4400a74400a54400af4000ad4000a74000a34000af3c00ad3c00a93c00a13c00c13400b13400a53400a33400a33000af2c00a32c00a12800a324009d2400a32000a12000a11c00971800931400bf1000af1000a71000970c00890c00a30800890800af00009b000099000097000087000085000088f80084f8007cf00076e80076e40076d80074d80070d80076d4006ed4006ad00094cc0078c80066c80076c40064c40074c0006cc00066c00064c00062c0005eb4006ab0005cb00076a8006ca80064a8005aa80058a8006aa40068a40060a40058a40054a40068a000549c00529c00509c007694006c94005494004c94005490005290004a9000548c00528c004a8c00488c004e88004c84006c80005480004a8000488000527c004a7c00487c00467c00407c004e78004a78004678004078003e78004a74004674004474004074003e74003c74005470004a70004870003c7000546c004c6c00486c00466c003c6c00386c004a68004468003c68007664004a64004064003864003e60003260003c5c00345c003a58003858003658003458003258002e58007654006854003a54003854003654003454003254002e54002c54007650006650006050003450002a50004c4c00384c005448004c48004a4800484800264800c04400764400424400404400324400264400244400c04000be4000ae40006040005240004240004040003e40003240003040002640002440002240003c3c00203c002038006c34004234003234002634002434002234002034001e3400c03000ae30004230003230002430002230002030001a30001c2c001a2c00182c00382800202800be24004c24004a24002424002024001824006c2000422000222000202000142000122000c01c00be1c00ae1c00421c00221c00201c00181c00141c00101c00ae1800a018001018000e18002a14001614000c1400ae10006610006010000c10000a1000c40c00c20c00c00c00b00c00ae0c00420c00220c00200c00140c00120c00100c000e0c000c0c00ae0800a40800a208009e08009a08009808008808008408008208008008007c08007a08007808007608006c08006a08006808006608002a08002008001808001608000c08000a0800c00400b40400b00400ae0400a80400a40400a20400a004009a04009804009404008404007604006c04002a04001604000c04000a04000804000604000404009a00009800009200008600008000007e00006c00006a00006600005600005200004e00004c00004a00003800003600002800002600002400001200000800000400 0 20 21 0 4 21 (.R 104 0x206200c34c00aec000687800345c005254004c54004a54003854003654003454002e54003840002640002630002030004c1c00801800a60c00a20c00a208009a08009808002408001608000a08009404007604000404000a00000600000f81000f7d61a14d03a14d03a14551a7415704c1153a8d345079342a792352753b2a692554551c54551b54552a3c55293c55253c55233c551c3c551b3c551a3c55173c55293a552600550248491c4a412530415f0441130441100435427c3100423113223113043110043157023151023110042126421d00421d40041902161526001500420d10040d549e090f3c091e2a09122609121a090f1a090c1a090b18090a10090910090710095102094d02094c02093b18053618051918051118050218050d16050c16054a0c05153c01052a0105080100a804000800 81 3 38 82 3 41 (.R 12 0x5cc2005cb0006aa40068a40058a400527c004a7c00487c00467c003e6000345000a40c 3 82 0 3 81 0 (.R 65 0xaf000068a4006c7c004a68004654007650007c48002444009a20004c1400ae0c00a808001e08006604001004000400400d5d5705013674c1346aa5343ca502009936487d3b2a69252a692352553b60513e18493e0449120445576041253e411226314d0621010621262a1526001553c20d4da40d57a20d4da20d4d020d0f160957020954020903a205339405262a05252a051c2a05002a05400405360405330405300405190405110405100405153601020a010076c00074c0006cc000a20c005208 8 1 2 13 1 5 (.R 0 0x0 8 1 2 17 1 8 (.R 0 0x0 8 1 2 25 1 11 (.R 141 0xa300008494007694004c48004a4800844000b428004c24004a24004c1c006a08004a08008404006c04002604002004001404009a000002000003450003350003315103015704995104994404995702995102993b34954204954202953b02952604492504494200415102315aae2926042525042526041d57021d51021d355209254c092502091200090900090cc00507c005428005366005106005364a05104a053646053638051338051038050a38054218052604054dc00101c001518401448401014a0101380110240100c134006c8c00766800884800ae28005208004c0800c004008004006004004a04003804001804000e0400c00000be00008400002600002400001800001200000e00000600600335000335363e8d3b2869447c4957044157062944ae0d578009296809101e09260a0929000940ae053066052532051c3205232a056022051222050c2205072205361a05131a05101a05361005101005011a014d10010110016004015f04015404015104014d04014c04014404014204011304011204010d04010c0401090401080401070401030401010401003204002204001a04 0 77 21 0 76 21 (.L 120 0x51a12100a32000a12000892200880844be09441809440e0944060900bf1000883000881c00880c5f21115f1311442031444c2544242544201d44200d0088980088480088405f011144ae9944009944ae4944004944ae4144ae3144003144ae2544002544ae1d44001d44a60d44000d44860100ae9800ae4800ae4000ae3000ae2400ae1c00a60c00860057a29957049957a249514c4957024951004957a24151264157044151044151004157a231570e3157043157a225514c2557022551002557a21d57041d53b40d5a140d57a209512609511809571409510e0926000902a80143a20100a29800a24c00a23000b42800ae2800a21c00240400120400a80000a200000351444a9951049957029951029951009944849544049542029551024d51004d5100494484415104414202415100315a022957022951002551001d518009257609250209260009256c05124a05094a05260e05120005090005519801016c01026a01009800 72 81)))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R11_pos3 : ckA 12 1025 2 9 10 27 0x78316831b8409840794069409540b4309430843074306430543093208320732063205320432019301420093004200832083304220423 [] [(25, 2, 20), (2, 26, 23)] [] (.L 42 0x101e2910162900202c001e2810222d11182d0f12290f1c25002230001c24112431121a310e1025002434002848002a50002c57002e5800244400224000203c001e38001a3000182c001628001424001c20001220001a1c00101800305f00264b00264700264300263f00263b000a1e00081a000a0c003008000804002600 10 16) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R11_pos1 : ckA 13 2177 2 10 10 43 0xca31ba31a9318a317a317931693195319431942119410941c940a9408a406a40a540c930b930a9308a306a30a530c430b430a4309430543094205420a32093208320632043201a3014200a3004200932093304220423 [] [(36, 2, 20), (2, 37, 23)] [(3, 24, 12, 3, 25, 12), (2, 9, 12, 2, 10, 12)] (.R 66 0x10222d11182d111e2111182118240d12180d264a09034a09264809002230004c90003444003208004e9b002e6600509c003668002e5800223800243000182c00386f002a5a001a3a00102e00102a0052a000488c004688004484004280003a70002a50002844002240002230001e20001a2000181c0010180054a7003e82003c7700264b00264700263f000a1e00081a004c9400304800223c002038001628004c24004c2000182000540c004a0c00180c000a0c004a08004808003e08003c08000804002600 3 24 12 3 25 12 (.R 8 0x1016290e2221094c09084c0903320900202c002220004c08 2 9 12 2 10 12 (.L 12 0xe0609001c0c001c080e040d0e20091014090e1009002028001c20001408001008000608 2 14))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R11_pos2 : ckA 13 2113 2 10 10 41 0xca31ba31a9318a3189317931693195319431942119410941c940a9408a406a40a540c930b930a9308a306a30a530c430b430a43094305430942084205420a32043201a3014200a3004200932093304220423 [] [(35, 2, 23), (2, 36, 26)] [(3, 22, 12, 3, 23, 12)] (.R 64 0x2516390f1a210f122116200d10120d254809034809254609001e24004a8c00303c002e08002a5e004c94003260002a50001e30001c2c00202400448e00346700265200143200142e001026004e9800448400428000407c003e7800366800264800243c001e24001a2000142000121c00101800509f003a7a00386f00224300223f00223b002237000a1e00081a004a90002c40001e34001c30004a2c004a2000122000500c00480c00120c000a0c004808004608003a08003808000804002200 3 22 12 3 23 12 (.L 16 0xc060900180c0018080c040d0c1c090c1009001820001c080010080006080c1e210e4a09084a09032e09001e20004a08 2 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_R11_pos0 : ckA 14 4417 2 11 10 44 0xdb31cb31ba319b318b318a317a316a31a531a431a4211a410a41da40ba409b406b40b540da30ca30ba309b306b30b530d430c430b430a4305430a4205420b320a3209320632043201b3014200b3004200a320a3304220423 [] [(37, 2, 23), (2, 38, 26)] [(3, 24, 12, 3, 25, 12), (2, 9, 12, 2, 10, 12)] (.R 67 0x10222d11182d111e2111182118240d12180d274c09034c09274a09002230004e9400344400320800509f002e660052a0003668002e5800223800243000182c00489600386f002a5a001a3a00102e00102a0054a400488c004688004484004280003a70002a50002844002240002230001e20001a2000181c0010180056ab003e82003c7700264b00264700263f000a1e00081a004e9800304800223c002038001628004e24004e2000182000560c004c0c00180c000a0c004c08004a08003e08003c08000804002600 3 24 12 3 25 12 (.R 8 0x1016290e2221094e09084e0903320900202c002220004e08 2 9 12 2 10 12 (.L 12 0xe0609001c0c001c080e040d0e20091014090e1009002028001c20001408001008000608 2 14))) = true := by decide +kernel
private theorem cert_L2_R2_pm1012_BASE : ckA 12 1089 2 9 10 99 0xb931a931b83198317931783169316831b53195318531b431943184315431b52195218521b421a4218421542193218321432119411841193114310941084109310431a940b840a840984079407840694068409540854075406540a930b830a83098307930693095308530b430a430943084307430643054309520852075206520b420a420942084207420642054209320832073206320532043201940184015401930183015301430152014200940084005400930083005300430052004200832083304220423 [] [] [(34, 2, 12, 33, 2, 12), (3, 51, 12, 3, 52, 12), (79, 3, 32, 80, 3, 35), (3, 80, 0, 3, 79, 0), (9, 1, 2, 18, 1, 5), (25, 2, 12, 24, 2, 12), (25, 1, 15, 24, 1, 15), (30, 1, 17, 29, 1, 17), (91, 2, 20, 93, 2, 23), (2, 17, 36, 2, 8, 36)] (.R 698 0xbf8200bd730064d200262b00201f001e1b00c37c00bf7800c17400bf7400bd7400c16800bf6800bb6800b96800b76800b55c00c35800b35400ad3c00a73800a53800ab2c009d240076e40074e00086d40086c8007ec8006ac80064c40076bc0066b00096a00060a000969c005e9c007698007c7c00567c00407c00547800407800be6c00586c00426c00ba68007c6800566800366800be64005464004064003e6400366400346400ac5c003e54002e54003c50003250002e5000a64c00384c002e4800ba44002e44002e40002c3c002e3800ac34009634003834002e34002c34003c2c003a2c00262c00ba20002e1c00ac18009c1800ae0c00ac0c00340c00440800ac04009c0400960400440000360000b77600a95e00a95a00a956009b3a00953200952e007aef0078eb0060c600388a00388600388200387e00387a002c6e002c6a002c6600c37c00bb6c00bb6000b76000c35800bb5400b75400b15400a53c00ad3800ab38009f3800a928009b28009f24009d20009518008af8007cf4007cf0007cec007ce4007ce0007ec8007cc0007cbc0076bc0064bc0060bc0086ac007cac0076ac0072ac0070ac006cac0064ac0060ac005eac005cac0056a80056a40054a40096a00060a00056a00052a000969c00869c00649c005e9c00569c00549c00529c00509c007698005694004e8c007280004c80004a8000567c004e7c005678005478005674005274004a74004074003e74003c7400b87000a670005670004e70004670004070003e70003a70005e6c00566c00546c00406c003e6c003c6c003a6c003c6000366000346000326000b85c00b25c00505c004e5c004a5c00405c003e5c003c5c00365c00345c00325c00305c004e58004058003e58003c58003858003658003458003258002e5800565000564c003648005040004e40002240004e3c002a3c00283c00263c00243c00223c00203c007c34007634007434007234007034006c34002c34001e3400562c005028004e1c009e08007c04004e0400c58700a13f00892200851a0080ff0080fb005ab3005aaf005aab005aa7005aa3005a9f00124a00083600c37c00bf7800c17400bf7400bd7400bf7000bb7000bb6c00b96c00c16800bf6800bb6800b96800b76800b96400bb6000b76000b55c00c35800bf5800b95800b35800bb5400b75400b35400b15400c14c00bf4c00bb4c00b74c00b54c00b34c00b34800bb4400b74400b14400a74400af4000ad3c00a53c00bb3800b73800ad3800ab3800a73800a538009f3800ad3000bb2c00b72c00ab2c009d2c009b28009f24009d24009d2000991c00951800bf1400ad14008b0c008b040087040082fc008af8007cf4007cf0008aec007cec008ae4007ce40076e4007ce00074e00070dc008ad80082d8007cd80070d80086d40082d40086c8007ec8006ac80064c40086c0007cc00076c00072c00064c00086bc007cbc0076bc0072bc006cbc0064bc0060bc0070b8006cb8005eb80066b00086ac007cac0076ac0072ac0070ac006cac0064ac0060ac005eac005cac0058ac0074a80070a8006ca8005ca80056a8006ca4005ea40056a40054a40096a0006ca00060a0005ea0005ca00056a00052a000969c00869c00649c005e9c00569c00549c00529c00509c007698007494007294007094005c94005694004c94007090004a90004e8c005884007280005680005480004c80004a8000707c00567c00547c004e7c004a7c00407c00c07800be7800ba78006e78005678005478005278004878004078003e7800c07400be7400ba7400b87400b674005674005274004a74004474004074003e74003c7400b87000a670005670004e70004670004070003e70003a7000be6c007c6c00766c00726c005e6c00566c00546c00426c00406c003e6c003c6c003a6c00c06800be6800ba68005c68005468005268003c6800366800be64005264004864004064003e64003c6400366400346400b860006c60005060003c60003a6000366000346000326000b85c00b25c00ac5c004e5c004a5c00405c003e5c003c5c00385c00365c00345c00325c00305c007658007258006c58004a58004658004058003e58003c58003858003658003458003258003058002e58005654004054003e54002e54005650005450004050003e50003c50003250002e50002a5000a64c00564c003e4c003c4c003a4c00384c002e4c005648004048003c48003648002e48002a4800c04400be4400ba44007444005444005244004a44003e44003c44003a44003444002e44002a44002444004e40003240002e40002640002240002c3c002a3c00283c00263c00243c00223c00203c002e3800223800203800b83400ac3400a634009634007c34007634007434007234007034006c34002c34002a34002834002634002434002234002034001e34001c3400723000c02c00be2c00562c003e2c003c2c003a2c00362c00262c00182c00b22800502800c02000be2000ba20007420007020003c20003a2000342000262000222000162000b81c00b21c004e1c002e1c00261c00201c001a1c00101c00b21800ac18009c18003018002e18001418001218001018000e1800a614001c14001014000e1400c40c00c20c00c00c00be0c00ba0c00b40c00ae0c00ac0c00760c00600c005e0c00560c003c0c003a0c00360c00340c00240c00220c00180c00160c00120c00100c000c0c00ba0800b60800aa08009e08009c08008a08008808008608008208008008007c08007608007208007008006c0800680800c00400b80400b40400b20400ae0400ac0400a60400a004009e04009c04009604008a04008204007c04007204006e04001a04000e04000c04000a04000804000604000404008400007200005a00005600005000004400003a00000400 34 2 12 33 2 12 (.R 337 0x53b57d0bbf7553b77553b5754bab7553b56d4bab6d5fb9695db9695bb96917b3591c035960b54d5fb54d5da34d5ba34d5db1455bb14518b93953b33952b33917b33907b3395cad3959ad395dab395bab3959ab39030d3918b92d17b32d5cad2d59ad2d569d2d279d2d189d2d179d2d069d2d5fad15436b05457ced457ce53976c14364c16034c15f34c11834c1417ebd3e76bd3e72bd3b72bd4364bd3f64bd365cbd6034bd5f34bd3670b93e72ad3670ad4364ad3654ad0d2cad6016ad5f16ad5d16ad3670a93956a93956a53956a15914a1590ca14e0ca139569d4e0c9d3a70953b4c953b3e95393e9527388d272c8d2a3e813e727d3b727d3e567d3b567d39567d38567d32567d39407d27387d3b367d39367d3a70793770793856793a54793854792954792b3e792b3e751b3e75603c755f3c755d3c753956713940712b3e712c566d2a566d29566d1f566d1d566d29546d5f066d3056692f56692e56692a56692956692f36692b36692932695d10695f06695d06692e54652954652b36652f36612b36614e0c612f365d2b365d272c5d4e0c5d2b4e592a4e59294e59284e592b36593b1a59391a593940553956513940512b3e5138564d2b3e4d2b36492954451d3c452b34452024455d1045271e411120393b7c35397c351f2c351e2c351c2c35192c35172c35271e35151e35141e35131e35121e35111e35101e355c0235560235530235417e2d3f642d39562d32562d30562d2f562d1b562d2b3e2d1d3c2d39182d5d102d1b062d5dc0211d3c212b34214e0c1d270c1d0d021d4eac19284e195902195602194e0219080e155fc20d56c20d53b40d50ae0d33580d30560d1d3c0d2f360d2c360d2b360d1e240d5daa095baa093b7c09397c09387c095cb2055cac0559ac05569e05397c051c4e05090c05080c051d44011836010086d4008608008f0f009f2400991c00723000c02c00be2c00160c001604002a3300282f00ad3c00ad3800ad3000ad14004054003e54003e50003c50004048003c48004a44003e44003c4400ac34004034003e34003c34003e2c003c2c003c20003c0c00ac0400b35800b35400b34c005c9400569400568000548000567c00547c00c07800be7800ba78005478005e6c00566c00546c005c6800566800546800546400b25c00565400545000564800544400b21c00b21800b40c005e0c00560c00b20400b36a00c17400b96800b96400b9580072bc0070b80072ac0070ac0070a800649c00709400728000707c00c06800be6800be6400b85c00c04400be4400723000262c00b22800502800c02000be2000262000b81c00b21c00501c00261c00201c00101c00b21800ac18009c18004e18001418001218001018000e1800c00c00be0c000c0c006808004208000e04000c04007200 3 51 12 3 52 12 (.R 284 0x5e9c009c7400ac70009670007670003e64009c6000966000566000526000765c00725c006c5c00525c003c5c005e58005258004a5800c054004a44003e44003c44003a44002a44002640005638005238002e38009634005434004034003e34002a34002834002634002434002234002034002a20009e0c003608002604003000039d3d4fa5390e2ea50d2ea50d2ca52f30a12e30a12f2c9d3a70910d2c795f22795330754e30754b30756022755f22755d22755c2e71562e714b2e71392e715c1a71561a71531a713b1a71391a7102426d2b54652054651f54655350614e50614b50613950612b506129506129326139545d1e545d36505d29325d392c5d5c1a5d561a5d3b1a5d391a5d361a5d2f72592572591e5459293259282e596022551954513a1a4d2540451f40451e40451d40451540451952413a1a41381a412b1a39171a392056351f56351556351456351256351156352b2e352a2e35202e351f2e351e2e35192e35152e35142e35132e35122e35112e35102e352a2c355c0e354b02351e40211d40211540212022210d2e1d4fa409539c09529c09019c094ea605132e052b1a051c1a05171a054b0c0518500128300100a6a000a61400420800a60400a54e00469600469200a53c00a73800a538009ca00096a0007490007090006e7800967000467000426c005c6400546400526400506000ac5c00965c00565c00545c00505c00385c007258005458004044005040007234005634003834002e34004020009618000608002e041c034d53b33952b33928b33928b32d599d2d179d2d0d2ce56034c15f34c16034bd5f34bd6034ad5f34ad5d34ad3e34a90d2ca94e0ea13b72953a4a913a3c91383c910d2c810d2c7d3a70793770793e34794b2e7121586d1e54692954652e34652a34652e3461282e614b4e5d394e5d2b4e5d2a4e5d294e5d284e5d2a345d561a5d3956592056591f56592a34590d28550d5651383c4d2056452b3445293445294e41284e411c4e35174e352b2c354b02352056212b3421284e1d4bac190368094bac05174e05004a5800b33800ad2c00b2a000969c007694007494007294004e8c00707c004a7c00707800ac7000586c003e6c006068005e68005c68005668005468005268009c5c004e5c00565800704c004e40004e34009c1c004e1c009c0c00680c003804 79 3 32 80 3 35 (.R 1 0xa00c 3 80 0 3 79 0 (.R 103 0x6cac006ca4005ea0004e7c009c7400967400567400527400b870007270005664007260006c60003c6000765c00605c004a5c007658006c58003e4c003c4c003240005638005238007634007034005234003c3400ac0c005608003e08001608003204001204003a001cad711dad390d2ced0236ad362ead362ea52f2ea102367d271a7d5638754b38754e30754b30752b3075293075392e714b1a712b3e653952611e5261362e613b725d30725d2f725d25725d2f4e5d3b5e593b4a59362e59531a4d3a1a4d381a4d1f1a4d1e1a4d383c411e2e412522413a1a41381a41191a412b2e39292e393b72351e5435383e35193e35392e35292c3519283502362d010625130e2113201d569e0d039e051954053928052b28051928052a1a05201a051f1a05151a05141a05121a05111a051d3001009e0c 9 1 2 18 1 5 (.R 155 0x82bc0086ac007cac005ca000867c007674007c6c00606000704000862c00c00800be0800720800320800220800100800c0040072040056040032040022040010040004004504e5456cbd416cbd3e54ad5304ad4504ad4304ad3e04ad2e20a143647d43047d3e047d3e54793b38753b30753e546d3e326d3e046d3e54654504653e04653076613050613a204d38204d530a45385c413a4a4143042d41042d111c156056095f56095d56093956091f56091956091156090b56090856090336093940052b4005194005602a05392a052b2a05192a05112a05082a05025601006cbc007ca80060a000647c00be7400ba7400b674005e74007670004064007660005e60005c40004a40002238005608003608004004002a041db97d1db7751d9d751d97751db96d1d9d6d1d976d3630bd362cbd4552ad433ead530aad3e52a9456ca53e6ca5302ea1302ca1434e7d324e7d2f52755c38753b30752f30753b72713b2e713b1a7102526d3e6c652056653652650252653b72613072612f72613b5e612f5061383c613b2c6130765d3b4a5d3076592f7659195655381a4d2e4a412e3241243241252e41381a41115239023e2d41042d2b1c1545ac0d2b6c09296c09195205202405152405291a051e1a05002404 25 2 12 24 2 12 (.R 0 0x0 25 1 15 24 1 15 (.R 135 0x455eed4572ad4104793e04793a267545722d53c0211e70091e6e0500c14c00bf4c00bb4c008ae4008ac0008abc00744c008a4400a620008a2000262000101400a60c007008006e0460234d5f234d5d234d5f33154504ed4556e50230e14586c1457cc14504c14586bd457cbd4504bd4104793a4a75455665385c613a704d3a204d3a1a4d5356454556453a484145562d13702153562145562108561553560d45560d307c092f7c092f76091e5209373c050086c0007cc00086bc007cbc00a6ac008aac004a74003a6c005c6000704c007440004840007434005614003a0c007608006008005e08005208003a08003e04003c04001604455eed0230ed4330c13e30c10230c14582bd4382bd4330bd3e30bd0230bd4586ad5302ad0230a54130790230790130794104792576750230750130751d766d2e50614304614104613e046138204d3a70412470413a703538203545862d433e2d41042d2b02151d760d2b7c091b7c092f72092b72091f72090b72092932091e32092b72051f72050b72051f56050b56051e32051f2205027201003008003004 30 1 17 29 1 17 (.R 54 0x3e047d4104793e047941042d603a095f3a095d3a095b3a092f3a092b3a091f3a091e3a091b3a09113a090b3a09083a09033a091ca60513a605023a0100a67000a64c003a0860a6755fa6755da6756010755f10755d1075533a71533a4d083a4d1da621533a21133a21013a211d0a211da6151da60d533a0d1da60900c07400a674003a44003a20003a144576bd6022755302751d74451d74211d0215008aec007474 91 2 20 93 2 23 (.R 101 0x458245457c453e3e45023e45413c453e3c454504454104453e044511040d1f7c095f3c09113c09083c09033c09083a05451605007c7c008278007c78008a2c003e08003c08003a043e027d5f36794102793e027945822d039e091f02091e02091d040500be6c00822c009e08000608008204007c040004045f61150361155f5f15035f155f57150357150105050104f95f566d5f046d45602d455e2d41042d30c00d2fc00d2bc00d30040d2f040d2b040d2b000d03c0094f020902c00502160503c00160040100c0c000bec000c0bc00bebc00c0ac00beac00602c005e2c00c00800be080016086004c15f04c16004bd5f04bd6004ad5f04ad5f00ad5f046d30042d2f042d60ba095fba090bba091d38051f26051e26050b260508260560ba015fba015d040100ba08003804002604 2 17 36 2 8 36 (.L 25 0x4f9d25009f24009d24008b26008a0845be0945060900bf14008a0c5f111545100d008a2000100c5f11154522215f042145042145022145220d08040d5f1009031009008a44001008008a04 73 79))))))))))) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L2_R2_pm1012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R0_pos3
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R0_pos1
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R0_pos2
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
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R0_pos0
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R1_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R1_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R1_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R1_pos0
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
  have hR2_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R3_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R3_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R3_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R3_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR3 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R4_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R4_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R4_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R4_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
  have hR4 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 2) k → Wc n (b p₂) false (a) (a + 2) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (a + 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R5_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R5_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R5_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R5_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR5 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 2) k₁ → Wc n (b p₂) false (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR6_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R6_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R6_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R6_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R6_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 11) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 6) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 4) (v := 6) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR6 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR6_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR7_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k → Wc n (b p₂) false (a) (a + 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (a + 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (a + 1) + 3) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (a + 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R7_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R7_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R7_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R7_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR7 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR7_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR8_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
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
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R8_pos3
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R8_pos1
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R8_pos2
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
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R8_pos0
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
  have hR8 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR8_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR9_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 2) k → Wc n (b p₂) false (a) (a + 2) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (a + 3) + 2) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 3) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (a + 3) + 2) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (a + 3) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R9_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y (by decide) hc4
        rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R9_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y (by decide) hc4
        rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (a + 5) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R9_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y (by decide) hc4
        rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R9_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y (by decide) hc4
        rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (k + 1) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  have hR9 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 2) k₁ → Wc n (b p₂) false (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 3) + 2) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 3) + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR9_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR10_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R10_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R10_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 5) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 5) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 4) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 4) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R10_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 4) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 4) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 5) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 5) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 5) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (0) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 4) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R10_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 5) (k := 3) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 5) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 4) (v := 6) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 4) (v := 6) (k := 13) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 6) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 6) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 5) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (0) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 5) (v := 11) (k := 2) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (0) (k + 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 5) (v := 11) (k := 3) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 5) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 5) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR10 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR10_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR11_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e - 1) k → Wc n (b p₂) true (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1012_R11_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R11_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR7 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R11_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_R11_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR7 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR11 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e - 1) k₁ → Wc n (b p₂) true (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR11_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 10) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R2_pm1012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 4) (k := 10) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR4 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR6 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR7 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 4) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR9 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 3) (v := 8) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR11 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR10 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
set_option maxHeartbeats 2400000 in
private lemma solve_pm1012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hbit : b x' (2 * e + 1) ≠ b x' (2 * e)) (ha : b x (2 * a + 3) = b x (2 * a + 2)) (hc : b x (2 * (a + 2) + 3) ≠ b x (2 * (a + 2) + 2)) : False := by
  have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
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
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_c2_13
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 0 = true := by decide
    have heq8 : ei (cd 0xb931a931b83198317931783169316831b531953185316531b431943184315431b5216521542193218321532143211931183115311431152109310831053104310521b930a930b83098307930783069306830b53095308530b430943084305430b52095206520b420942084205420932053204320194018401930153014301520142009400840093005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm2_1 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by have := lt_lt (b x') (2 * (a + 1) + 2); omega
  have hm1 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_1_c1_0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 2) 1 = true ∧ ei (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 1) 1 = true ∧ ei (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 1) 4 = 2 ∧ b1 (cd 0xb8419841784168418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521842154215321432118411531143115210841053104310521b8409840794069409540b43094305430b5206520b4209420542053204320194015301430152009400530043005200832083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) ≠ 0 := by
    intro h0
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_1_c0_nz
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb4205420432014200420083304220423 2) 1 = true ∧ ei (cd 0xb4205420432014200420083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb4205420432014200420083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb4205420432014200420083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb4205420432014200420083304220423 1) 1 = true ∧ ei (cd 0xb4205420432014200420083304220423 1) 4 = 2 ∧ b1 (cd 0xb4205420432014200420083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb4205420432014200420083304220423 0) 1 = true ∧ ei (cd 0xb4205420432014200420083304220423 0) 4 = 2 ∧ b1 (cd 0xb4205420432014200420083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [h0]; decide
  have hm3 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_1_c3_2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 1) 1 = true ∧ ei (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 1) 4 ≠ 2 ∧ b1 (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 1) 0 = true := by decide
      have heq8 : ei (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 1) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 0) 1 = true ∧ ei (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 0) 4 = 2 ∧ b1 (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 0) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 2) 1 = true ∧ ei (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 2) 4 ≠ 2 ∧ b1 (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 2) 0 = false := by decide
      have heq8 : ei (cd 0xb8419841784168418541b83198317831683185318431842118410841b84098407940694095409430942019400940083208330422 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
  have hlt_a : lt (b x) (2 * a + 2) = 1 := by unfold lt; rw [show 2 * a + 2 + 1 = 2 * a + 3 by omega, ha]; cases b x (2 * a + 2) <;> rfl
  have hlt_c : lt (b x) (2 * (a + 2) + 2) = 0 := by unfold lt; rw [show 2 * (a + 2) + 2 + 1 = 2 * (a + 2) + 3 by omega]; cases h1 : b x (2 * (a + 2) + 3) <;> cases h2 : b x (2 * (a + 2) + 2) <;> simp only [h1, h2] at hc ⊢ <;> first | exact absurd rfl hc | rfl
  have hm0_val : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 1 := by omega
  exact branch_L2_R2_pm1012 hn d b bd rev tri anti isl fit ha2 hce hr2 full hxy hxy' ⟨hm0_val, hm1, hm2_1, hm3⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a e ha2 hce hr2 hem full x y x' y' hxy hbit ha hc hxy'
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
  exact solve_pm1012 hn d b bd rev tri anti isl fit ha2 hce hr2 hfull hxy hxy'' hbit ha hc
