import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
Layout L2_R2 early branch, pair-mode 3012.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3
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
private theorem cert_L2_R2_pm3012_R0_pos3 : ckA 12 65 2 9 11 10 0xa4315431b421a421532115310531083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 15 0x90c09001208000c08090e09060e0900121c001026001014000a10000612001218000e18000e08000e04000600 2 9) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R0_pos1 : ckA 13 2113 2 9 11 11 0xa4315431c421b421a421532115310531083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 16 0xa0c09001408000c080a0e09060e0900141c00122a001214000a1000101f000612001418000e18000e08001004000600 2 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R0_pos2 : ckA 13 1089 2 9 11 10 0xb4315431c421b421532115310531083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 15 0x90c09001208000c08090e09060e0900121c001026001014000a10000612001218000e18000e08000e04000600 2 9) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R0_pos0 : ckA 14 5185 2 9 11 11 0xb4315431d421c421b421532115310531083204220423 [] [(6, 2, 0), (2, 7, 0)] [] (.L 16 0xa0c09001408000c080a0e09060e0900141c00122a001214000a1000101f000612001418000e18000e08001004000600 2 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R1_pos3 : ckA 12 65 2 9 11 30 0xb840a8409840794069409540b830a830983079306930b530a53095309430a42094205420932043201940193014200940093004200832083304220423 [] [(3, 22, 12), (23, 3, 12)] [] (.L 71 0xe38010e24010038380024381216391c0c3912222d1c3a191c2e0100385c00222c001c2c003a18001c181c065d0b2439111e2d12062d1d2c190e2419162219111a191d0619120619122e0d1c160d1d040d032e09000c0c00121b001a24001e34001e2c00303c002e08002e00003260003a58002e58002c54002a5000243800223400382c00346700265200183a00183600142e00366800264000203c001e2c00182800162000141c00386f000a2200081e003a70002e48002c4400244400223c001a18002e0c00160c000a0c003a08000804002400 0 14) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R1_pos1 : ckA 13 2113 2 9 11 31 0xc840b840a8409840794069409540b830a830983079306930c530b530a53095309430a4209420542093204320193014200940093004200832083304220423 [] [(3, 22, 12), (23, 3, 12)] [] (.L 67 0x1c22350038340022341114351c0c351120291c3a19003844002028001a28003a18001a181c06450a2235101c291106291d2c190d22191620191018191d06191106191d2e0d112e0d1c140d001c28003038003260003a58002c54002a5000223400203000382800346700265200163600163200122a00366800263c001e38001c2800162400142000121c003c77003c73003c6f002447002443000a2200081e003a70003a5c002e44002c40002240002038001818002e0c00140c000c0c000a0c003c08000804002400 13 28) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R1_pos2 : ckA 13 1089 2 9 11 31 0xc931c83198317831683185318431842118410841c830b830983079306930c5309530c4309430932083204320193014200930083004200832083304220423 [] [(3, 19, 12), (20, 3, 12)] [] (.LM 49 0x2628130a29130629133a15003a4c00260c1328751d3c511d064d131a0d003c50001a0c1e0651131e350d280d00284c00263c003a0c00387600244e00386c00244400140c00346e00204600122a00346400326000305c002e58002038001c3000182c00162000121c002a5a000c2200081e003c74002834001e34003a14001414003c0c00280c000c0c002a08000804001e00 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R1_pos0 : ckA 14 5185 2 9 11 83 0xd931c931a93198317931783169316831953185316531d431943184315431d52195216521d421a4218421542153211841153108410531d840c8409840794078406940684095408540d830c830b830a830983079306930d530c530a530953085306530c430943084305430952085209420842054209320832073205320432019401840193018301530143014200980094008400930083005300430042003200832083304220423 [] [(3, 44, 12), (45, 3, 12)] [(3, 64, 0, 3, 63, 0)] (.R 676 0x39d194658d92a34d9469eb14f06b140580d4e380d4e340d46340d3f340d1c340d009eb00080b0009c70007e68006c68005468003868009e0c00380c00340c1c9f391a9f391a9f19408eb14f10b14f3a714f34710334714fa0694ea06946a0693fa0695058693658692c3e69033e69360c692c2e211a28194f580d4e580d1f580d4f560d4e560d4f540d4e540d46540d00a0fc00a0b0009eb0009cb0008eb0009eac009cac009ea8009ca8008ca800587c009e74009c7000a068009e68009c68008c6800585c00345000560c00540c1a59411d593d1a593d1a59391a5919507cfd3f84f94658d950a2b14fa2b14ea2b146a2b1470cb15106b15006b14604b14fa2ad4ea2ad5158ad5106ad4fa2a94ea2a946a2a95158a95106a92c6c7d4f20754e2c714f20712c065d1c46591a60511c3a412c3c192b580d2a580d46040d3f040d3f8409427c090358090084f800a2b0006cb0006c7c005878009e74004658006050003a40007e0c00580c0058084294f9476cb1406cb1515ab14706b14006b13606b15130ad4f2ea93618a94608a936147d360c7d2c30792c4c754f20752c42693614692c14692c4a612c06612c485d2c065d232e593040511d4841242e413606312c42293606292c6c192c06193f820d2c6c0d2c420d2b300d2c060900a0f80094f8008ed80080d800a2b4006c7c004c74006c68006068004268005660004a6000545c00485c00465c004050004228006c18008c1000820c006c0c00420c0006082c07452c074151a13d51a13951a119048f19040319508cfd4184fd4294f9508cf94a8cf94a8af94706d94006d94702d95106b51f54b11e54b15130ad3658a95130a9512ea94f2ea95118a92c56952c54912c4c852c467d2a467d36307d36147d2622753048692a48693036695022693622695014693614692114692c54612b54612b4a612c40612b40612a40612540612a2e613606612c485d2a485d23485d24305d51065d4f065d306a51203c512030511d30451a3045360645260645242e411d22415106313606315006293606292106291f3c191e1c193606194fa00d4ea00d46a00d408e0d068e0d40860d365a0d265a0d215a0d025a0d2b4a0d2a400d25300d20300d1f300d1c220d1a220d0c160d060e0d41040d2d5c092c5c09035a09467e0500182c00a02800160c00140c00262f00242b008cfc008cf800364c00344c003448003a44003844003444003840003428008c1000380c00340c008c04009518009514004874009e7000467000406c00a068009e68004868003e68004860004060003e6000485c00465c004658003e2800400c003e0c000e0c001e1f009928009d18006cb0005ab0005898006090005e8c00548c006080005e7c00547c00547800606c009e5c009c58009e40002a3c009e20009e0c009c0c005c08009d330054ba0054b60054b200a33c00a13c00a33800a138009f38009f34009d3400992400a31800a118009f18008f18009514008cfc0084fc0084f8008ed80064c00062bc0058ac0058a80056a80054a4004868003668004a60003c6000a25c00485c00305c004658002e58003c54003c5000344c003c38008e18008e10008e0c008c0c00860c002e0c008e04008c0400973600912a00912600891e00891a00891600830e00830a007afa0068cb0066c70050a600326e00326a00286200285e00285a00a13c00a13800972400a1180093140091100084fc0082fc008cf8008af8007ef80082f40088f0007af0007cec0078e8008ed80080d8006ad0006acc006ac0006cb0006ca800589800549000509000588c00548c00488c006080005480004880004478004c7400606c003a6c005460004860004060003e60003c60003a60003660003460006a50003450003250003050002a50003044001e38002834001c34006c18007e0800a54700a5430080ff0072ee0070ea006edb006ed7004e9b004e97004e93004e8f004e8b001246000a3600a34000a33c00a13c00a33800a138009f38009f34009d3400992800992400972400a31800a118009f18009d18009518008f18009514009314009110009508008504008f0000870000a0fc008cfc0084fc0082fc008cf8008af80084f8007ef80082f40088f0007af0007cec0078e8008ed8008cd80080d8006ad0006acc006ac00064c00062bc006cb4005cb4006cb0005cb0005ab00058ac00a2a8006ca80058a80056a80054a4005a98005898005894005694006090005890005490005090005e8c00588c00548c00488c005a84005884004c84006080005880005680005480004a80004880005e7c00587c00547c00467c005878005478004478004078003e78004c74004874009e70004670003a7000606c00406c003a6c00a068009e68004268003e6800386800366800a260005460004860004060003e60003c60003a6000366000346000a25c009e5c00465c00305c009c58002e58003c54006a50006050003450003250003050002a5000364c00344c00344800a044003a44003844003444003044009e40003840002e40002240002a3c001e38002834001c3400a230006c3000543000182c00a028004228003e28003428009e20002e20008e18006c18002818001c18000e18008e10008c1000541000a40c00a20c00a00c009e0c009c0c008e0c008c0c005a0c00580c00540c00400c003e0c00380c00340c00300c002e0c00220c00180c00160c00140c00120c00100c000e0c000c0c008c08008208007e08007c08007208006e08005c08005a08005808008e04008c04008604008004007e04006c04000e04000c04000a04000804007000004e00 3 64 0 3 63 0 (.LM 9 0x8c0c467e0d466c0d46580d36540d008cd8008cb0006ca8007e0c 3)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R2_pos3 : ckA 12 65 2 9 11 11 0xa5216521b421a4215421532115310531083204220423 [] [(7, 2, 32), (2, 8, 35)] [] (.L 16 0xa0e09001408000e080a100907100900122a001218000c14000a1000061200142000141c00101c001008001004000600 2 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R2_pos1 : ckA 13 2113 2 9 11 12 0xa5216521c421b421a4215421532115310531083204220423 [] [(7, 2, 32), (2, 8, 35)] [] (.L 17 0xb0e09001608000e080b100907100900142e001620001418000c14000a1000122300061200161c00101c001008001204000600 2 11) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R2_pos2 : ckA 13 1089 2 9 11 11 0xb5216521c421b4215421532115310531083204220423 [] [(7, 2, 35), (2, 8, 38)] [] (.L 16 0xa0e09001408000e080a100907100900122a001218000c14000a1000061200142000141c00101c001008001004000600 2 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R2_pos0 : ckA 14 5185 2 9 11 12 0xb5216521d421c421b4215421532115310531083204220423 [] [(7, 2, 35), (2, 8, 38)] [] (.L 17 0xb0e09001608000e080b100907100900142e001620001418000c14000a1000122300061200161c00101c001008001204000600 2 11) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R3_pos3 : ckA 12 1088 2 9 11 31 0xb931a931983179316931953194315431b5216521b421a42154215321153114310531b8409840794069409540943094201940193009300832083304220423 [] [(4, 1, 2), (1, 5, 5)] [(3, 20, 0, 3, 19, 0)] (.R 61 0x1e1800280c000c0c0f021914020d06020d060a05001e04000c04000a0400060418223d01223d01203d180219142c0d113005102605060a05060805050805030805002640000c1000304c003044000e1800300400326000101c00346400122000366b00386c00142400162b003a7000182c002c0c003c77002e62002a5a00284f001a33002c50002a48002e4400244400224000223c00203c002038000c14000a10003c0c00080c001a08002804002604000804001c00 3 20 0 3 19 0 (.L 5 0x180c0d00301800300c181e1918260d 3 24)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R3_pos1 : ckA 13 2178 3 10 11 32 0xca41ba41a9418a417a41a641a5416541c6317631c531b53165316431264125410641c950a9508a507a50a650a540a5302a501a501a400a400942094305320533 [] [(4, 1, 2), (1, 5, 5)] [(3, 21, 0, 3, 20, 0)] (.R 62 0x2018002a0c000c0c10021915020d06020d060a05002004000c04000a04000604192441012441012241190219152e0d123205112805060a05060805050805030805002844000c10000e1b00325000324800101c00320400346400122000366800142400386f003a70001628002e0c003066002c5e00182f003c74002c4c003048002648002444001a30003e7b002a53001e46001c37002e54002440002240000c14000a10003e0c00080c001c08002a04002804000804001e00 3 21 0 3 20 0 (.L 5 0x190c0d00321800320c19201919280d 3 25)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R3_pos2 : ckA 13 2177 3 10 11 32 0xca41ba41a9418a417a41a641a5416541c6317631c531b53165316431264125410641c950a9508a507a50a650a540a5302a502a401a400a400942094305320533 [] [(5, 1, 5), (1, 6, 8)] [(3, 21, 0, 3, 20, 0)] (.R 63 0x201c002a0c000e0c10021d15020d07020d070c05002004000e04000c0400060419244101244101224119021d152e0d123205112805070c05070a05060a05030a05002844000e1400325000324800101c00320400346400122000366800142400386f003a70001628002e0c003066002c5e00182f003c74002c4c003048002648002444001a30003e7b002a53001e46001c37000816002e54002440002240000e18000c14003e0c000a0c00080c001c08002a04002804000a04001e00 3 21 0 3 20 0 (.L 5 0x190e0d00321c00320c19201d19280d 3 25)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R3_pos0 : ckA 14 4357 4 11 11 33 0xdb51cb51ba519b518b51b751b6517651d7418741d641c64176417541375136510751da60ba609b608b60b760b650b6403b602b602b501b500b500a520a5306420643 [] [(5, 1, 5), (1, 6, 8)] [(3, 22, 0, 3, 21, 0)] (.R 64 0x221c002c0c000e0c11021d16020d07020d070c05002204000e04000c040006041a26450126450124451a021d16300d133405122a05070c05070a05060a05030a05002a48000e1400101f00345400344c00122000340400366800142400386c001628003a73003c7400182c00300c00326a002e62001a33003e78002e5000324c00284c002648001c3400407f002c5700204a001e3b000816003058002644002444000e18000c1400400c000a0c00080c001e08002c04002a04000a04002000 3 22 0 3 21 0 (.L 5 0x1a0e0d00341c00340c1a221d1a2a0d 3 26)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R4_pos3 : ckA 12 1025 2 9 11 12 0xb84098407940793069309530943093201930093008320833 [] [(7, 0, 20), (0, 8, 23)] [] (.L 17 0x90e01001200000e0009100107100100121c001424000e18000c14000a1000080c00162b00040e00122000101c000404001600 0 9) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R4_pos1 : ckA 13 2177 2 10 11 13 0xc940a9408a407a407a306a30a530a430a3201a300a3009320933 [] [(7, 0, 20), (0, 8, 23)] [] (.L 18 0x90e01001200000e0009100107100100121c001427001628000e18000c14000a1000080c00182f00040e00122000101c000404001800 0 9) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R4_pos2 : ckA 13 2113 2 10 11 13 0xc940a9408a408a307a306a30a530a430a3201a300a3009320933 [] [(8, 0, 23), (0, 9, 26)] [] (.L 18 0xa10010014000010000a1201081201001420000e22001628000e18000c14000a1000080c00182f00040e001424001220000404001800 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R4_pos0 : ckA 14 4417 2 11 11 14 0xda40ba409b408b408b307b306b30b530b430b3201b300b300a320a33 [] [(8, 0, 23), (0, 9, 26)] [] (.L 19 0xa10010014000010000a120108120100142000162b000e2200182c000e18000c14000a1000080c001a3300040e001424001220000404001a00 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R5_pos3 : ckA 12 1025 2 9 11 13 0xb840984079407930693095309430932019300930083208330422 [] [(8, 0, 20), (0, 9, 23)] [] (.L 17 0xa10010014000010000a120108120100142000162800101c000e18000c14000a1000182f000612001424001220000608001804 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R5_pos1 : ckA 13 2177 2 10 11 14 0xc940a9408a407a407a306a30a530a430a3201a300a30093209330422 [] [(8, 0, 20), (0, 9, 23)] [] (.L 18 0xa10010014000010000a120108120100142000162b00182c00101c000e18000c14000a10001a33000612001424001220000608001a04 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R5_pos2 : ckA 13 2113 2 10 11 14 0xc940a9408a408a307a306a30a530a430a3201a300a30093209330422 [] [(9, 0, 23), (0, 10, 26)] [] (.L 18 0xb12010016000012000b140109140100162400102600182c00101c000e18000c14000a10001a33000612001628001424000608001a04 0 11) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R5_pos0 : ckA 14 4417 2 11 11 15 0xda40ba409b408b408b307b306b30b530b430b3201b300b300a320a330422 [] [(9, 0, 23), (0, 10, 26)] [] (.L 19 0xb12010016000012000b140109140100162400182f001026001a3000101c000e18000c14000a10001c37000612001628001424000608001c04 0 11) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R6_pos3 : ckA 12 1025 2 9 11 89 0xb931a931983179317831693168319531853175316531b43194318431743164315431b5219521852175216521b421a42184217421642154219321832153211841193115310941084109310531b8409840794078406940684095408540b83098307930783069306830b530953085307530653094308430643054309520852075209420842074206420542093208320732063205320432019401930153014301420132009300530043004200832083304220423 [] [(2, 37, 27), (39, 2, 27)] [(65, 3, 32, 66, 3, 35), (3, 66, 0, 3, 65, 0), (7, 1, 2, 12, 1, 5), (1, 40, 23, 1, 38, 20)] (.R 673 0x509c006c98004e98006c94005c94006c78005a64005664004040004638005028005824003024001a24001824005414005014004e1400820c007604004e00038105418d01366899366299364a992a04992704993668952e60953668793644792d5c652e34652d2c652b2c652d56592042412122412662392e6039235839304a392b44392804292c6025304a252c3e25183e250d3e250c24252a04152804152704152662093b9a052662052c6005304a05018c01468001270401008d00009aec006898006298006c94006894006094006c88006c78006878005c68005658004244005838004c38004a38004638004438004a24003e24002424004c08001408000a08004c04004a0400800000040046a3010005014d98ed2d04a92c04a93604993404993104992a0499304e953604953404953604893604793404792e2e692e585d2b58592c2e5921444522244522243d2c3e392604392504392304392204392504251f04251204252d4a09264a091e44091244092c3c09123c090a10090510093b9805264a052504051e0405023c0100a3000098ec00609c00585c004448003e38003e2400800c006808005008004a08004608004408003e08003c0800240800100846a3015199010399015197014d98ed4c80ed2752a92c3ea92d04a92c04a92a52a130049d3160992c5c993452992a5299310499304c952e44952e46892c3e892a527d22467d02467d091e7d3444792c3e792e46692e36692e46652b44652e3665282e612e585d2e465d2c465d28465d2c305d2d56592d44592b44592c3059224649024649232649091e49214445203a411f263d3062392e62392c62391f38391f26392c30353062252c62250d14250c1425010c1d0814154cae0d429a0d428e0d3062092d62092c6209286209344e09284e09264e09254e09234e09224e091f4e091e4e09084e09234a09224a091e4a090a1209081209050809468e054c82053b80053062052c62050198014c74012d5601024e012d46012746011e3e010068080070d30078e00099040099000098f00098e8003034002e3400303000302400980400a33000a32c004468004464003e6000465c003c5c00445800464c003e4c004448003c48004444003e34000c0400161b00a74400588c00568800587c005678005860001e2c001e2400580000560000ab4f00ad54009904008d040060b80060b0005cb0005aac0076a800529c006098005c8c005a8c005c6c003a4000383c003838002e34002430001420009a0c00980c008e0c005408009a04009804008e04008004005400003e0000913600871e0060bb005eb70052aa00af5800ad5000ab5000a94800a74000a54000a34000a13c009f3800af30009b3000a32c00a12c00992c009728009524009d20009320008d14008b1000890c008d04009900009700008d000083000080fc007ef80086f4007cf40090e8007ae80080e40074dc006cc40062c00062bc0062b80062b40062b00068a40054a40062a00052a0006298006098005098004e98005c8c005a8c00508c004e8c004c8c004a8c00688800468800448400428000587c004e7c00467c004074004070005c6c00466800466400446400586000506000366000465c00305c004458003058002e58002c54002a5000464c003e4c00304c00264800444400244400224000263c00243c00203c006238002838002638001e38002630001a28001828001628006224005824001c2400142400120800620400b15f008507006ae60066de0064c700488f00488b004887004883000e3200082600af5800ad5400ad5000ab5000a94800a74400a74000a54000a34000a13c009f3800af3000a330009b3000a32c00a12c00992c009728009524009d2000932000a318008f18008d14008b1000890c009b08008f08009904008d04009900009700008d000083000080fc007ef80086f4007cf40098f00080ec0090e8007ae80080e40078e00074dc006cd0006cc40062c00062bc0062b80060b80062b4005cb40062b00060b0005cb0005aac0058ac0076a8005aa80058a80068a40054a40062a00054a00052a000689c00609c00549c00529c00509c006898006298006098005c98005a98005898005498005298005098004e98006894005c94005a94004e94004c94005c8c005a8c00588c00508c004e8c004c8c004a8c006888005a88005888005688004e88004a8800468800448400448000428000587c00547c00527c004e7c00467c00447c006878005678004e78004a78004478003e78004074004070003e70005c6c004668004468003668005664004664004464003664003464005860005060003e60003660003c5c00345c00305c003258003058002e58002c54002a5000464c003e4c00304c004448003c48002648004244002444004040003a4000224000383c00263c00243c00203c006238006038005c38005838005638003238002838002638001e38003e34003034002e34003030002630002430001a30001e2c001a28001828001628006224006024005824001c24001a24001824001424004e20001420001220000e18001414001014000a1000b00c00ae0c009a0c00980c000e0c008008006c08006a08006808006408006208006008005a08005808005408004e08004a08001c08001408001208001008000a08000808009a04009804008e04008c04008404008204008004007604006c04006204006004005a04005804001c04001204000c04000a04000804000604000404007400006600005a00005800005600005400004e00004800004600003e00003c00000400 65 3 32 66 3 35 (.R 1 0x840c 3 66 0 3 65 0 (.R 30 0x5c88005c38004438005024005404005004004e04000e04014ab5013cb12e4a890e1e8922403d20203d2e463918582528142501061d0382052a7605266c05256c051e6c051812050d12050c12052a0a05280a05270a0500820c 7 1 2 12 1 5 (.R 21 0x5888005060005638004c38005004004e04003004001a042c5c89281261265c392b44392d54052c54052854052754052654051818050d1805015401001804 1 40 23 1 38 20 (.LM 24 0x3204012c65195a05165805191c05005858003238005a04005804002c04001c042c44590130591956391850052d4c052c4c050e4c052c30052c1a052d00052c0005014e01004c04 1))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R6_pos1 : ckA 13 2177 2 10 11 79 0xca31ba31a9318a3189316a316931a53195316531c431a43194315431c521a5216521c421b42194215421a3219321532119411a3115310a4109410a310531c940a9408a4089407a406a406940a5409540c930a9308a307a3079306a306930c530a53095306530a43094305430a52095208520a420942084205420a3209320532043201a401a3015301430142013200a300530043004200932093304220423 [] [(2, 32, 30), (34, 2, 30)] [(60, 3, 35, 61, 3, 38), (3, 61, 0, 3, 60, 0), (7, 1, 2, 12, 1, 5), (1, 35, 23, 1, 33, 20)] (.R 615 0x6684004484006680005480006674006668005258004628005024002a24001a24001824004c1400461400441400780c0070040044000376f13c7eed336285335c853340852604852204853362812a5681336275336269333a692954592a2e59292659294e4d2304292a56252856252b40252836251536250d36250c2025260415230415220415215c09388805215c052a56052856052b4005017e013f7601220401007eec0088e0006284005c8400668000628000568000667400627400666800626800545c004e4c004024003c24003a24003624002024004208001408000a08004204004004003a040076000004003f8eed0004ed4486e12904992804993304853104852e04852604852b44813304813104813304753104753304693104692a285d2a505127504d28284d2004251e04251d04251b04251004252940092140091a3a09103a092834091034090a10090510093886052140052004051d04051a0405023401008eec0086e0005688005050003a4000362400760c006208004608004008003c08003a080036080034080020080010083f8eed4786ed0386ed4784ed4486e14376e1224a99283699290499280499264a8d2b04892e5685285485314a85264a852e04852b42812a3a812a3c75283675264a6d1d3c6d023c6d091e6d313a692836692a5061233c612a3c5d2a305d2a3c592a30592328552a50512a3c51283c51233c51282a51294e4d293a4d273a4d282a4d1d3c41023c411e2241091e411b223d282a352b5c252a5c25285c250d14250c1425010c1d081415439a0d3d880d3d800d2b5c09295c09285c093144092344092144092044091e44091d44091b44091a44090844091e40091d40091a40090a12090812090508093f80054378053876052b5c052a5c05285c05018601436e012a5001294e010244012a3c01293c01223c011a3601006208006ac70072d40086f00086ec0086e40086dc002a34002834002a30003024002a24008604008f0c008f08003c60003a5c003a58003654003c50003450003a4c003c44003644003a40003440003634000c0400161b00931c007098004a88005078004e7400506c004e68005060005054001e2c001e24004c08005000004e00004c00009727004a9a00992c009928009728009318009b0c00890c008f080086f0007ef0007eec0056a80056a00054a000529c006294004c94004a90005684005478005278005460003c50002a50003a4c002a4c00224000323c00283400203000142000880c00860c00800c00880400860400800400760400360000912a008b1e008b1a00831200830e00830a007d02007cfe0074ee005aaf005aab0058a700429200245600245200244e001c46001c42009b30009118009b0c008d08008b04007ef00086ec0084ec0078ec007ce80082dc0074dc0076d8006ed00066b8005cb4005cb0005cac005ca8005ca4005ca0005c84005684004684004484005478005278004678004478004278004078006274003c7400506c00446c003c6c003864005460004660003c5c003c58003a58005054004654003054003c44003644002a4400223c00203c002438001e38002230001a28001828001628005c24005424005024001c24001424001208005c04009d37007af30064da0060d2005ebb003e7b003e77003e73000e32000826009b3000992c00992800972800931c009318009118009b0c008f0c00890c008f08008d08008b04008efc0080fc0088f40080f40086f0007ef00086ec0084ec007eec0078ec007ce80086e40076e00082dc0074dc0076d80072d4006ed00066c40066b8005cb4005cb0005cac005ca80056a8005ca40054a4005ca00056a00054a000529c00509c007098005298005098006294004c94004a90004c8c004a8c006288005688004c88004a88004688006284005c84005684005484005284005084004c84004a84004684004484006280005480005280004480004280005478005278005078004678004478004278004078006274005274005074004e74004474004074003c7400506c004c6c004a6c00446c003c6c003a6c006268004e68004468004068003a68003668003864005460005060004660003c60003c5c003a5c00305c003c58003a58003058002e58005054004654003654003054003450002e50002a50002c4c002a4c00284c003c44003644002a44003a4000344000224000323c00223c00203c002438001e38003634002a34002834002a30002230002030001a30001e2c001a28001828001628005c24005624005424005024001c24001a24001824001424004420001420001220000e18001414001014000a10009c0c009a0c00880c00860c000e0c007608006608006408006208005e08005c08005608005208005008004c08004408004008001408001208001008000a08000808008804008604008004007e04007a04007804007604007004006604005c04005604005404005204005004001204000c04000a04000804000604000404006e00006000005400005200005000004e00004c00004400003e00003c00003600003400000400 60 3 35 61 3 38 (.R 1 0x7a0c 3 61 0 3 60 0 (.R 29 0x5474004624003c24004c04004604004404000e04013aa90140a50134a12a40751e502518502515502523142501061d0378052670052166052066051d66051a66051512050d12050c1205260a05230a05220a0500780c 7 1 2 12 1 5 (.R 23 0x5074004654005424003024004604004404002a04001a042854752312552a3c25183c252a3a25294c05284c05234c05224c05214c052a3a051518050d1805014c01001804 1 35 23 1 33 20 (.LM 29 0x2c0401305901265918540516520513500518460500466000504c005404005204005004002604231261283a4d012a4d1854251546052a4205294205284205282a05281a051812052a0005290005280005014401004204 1))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R6_pos2 : ckA 13 2113 2 10 11 77 0xca31ba31a9318a3189316a316931a53195316531c431a43194315431c521a5216521c421b42194215421a3219321532119411a3115310a4109410a310531c940a9408a4089406a406940a5409540c930a9308a3089307a3079306a306930c530a53095306530a43094305430a5209520a42094205420a3209320532043201a401a3015301430142013200a300530043004200932093304220423 [] [(2, 32, 30), (34, 2, 30)] [(58, 3, 35, 59, 3, 38), (3, 59, 0, 3, 58, 0), (7, 1, 2, 12, 1, 5), (1, 35, 26, 1, 31, 20)] (.R 643 0x468800448400627c00627800626c006260005054003838002a38004628004e24002824001a24001824004a1400461400441400740c006c040044000372e93a7ae5220485315e7d31587d313c7d25047d315e79315e6d315e61313661285255294e551f58392956391c4e39154e392b40392304292956252756252b40252732251432250d32250c20252504152304152204152158091f58093684051f58052956052756052b4005017a013d7201220401007ae40084d8005884005680005e7c00587c006278005e7800626c005e6c006260005e60005254004e54004e38004038003e38003838004024003824003224002024004208003e08001408000a08004004003e040072000004003d8ae50004e54282d92904952804952704952c04852b448131047d2f047d2c047d25047d3104792f047931046d2f046d3104612f0461292655272655294e4d2732392004391f04391c04392004251c0425190425100425214009283c091f3c092936091836091036092730091030090a10090510093682051f3c052004051e04051b0405180405023001008ae40082d8005688004e4c00364000323800322400720c005e08004608004008003c080038080036080032080030080020080010083d8ae54582e50382e54580e54282d94172d922489529389527329529049528049527049525488d2b04892c56852c04852b428127527d2f487d25487d2c047d294e7125487129386d254865023865091e652f3661273261294e59233859284c55293855273855292c55294e4d29384d27384d27284d1b38410238411c2241091e4119223d2b5839295839275839192e391922392728352b58252958252758250d14250c1425010c1d08141541960d3b840d3b7c0d2b58092958092858092758092358092f44092344092144092044091f44091e44091c44091b44091944091844090844091e40091c40091b40091840090a12090812090508093d7c054174053672052b5805295805275805018201416a01294e01284c01024401293801283801223801183201005e080066bf006ecc0082e80082e40082dc0082d4002834002634002830002c24002824008204008b04008b0000385800365400325000384c00304c003844003244003640003040003234000c0400161b008f14006c94004888004e70004c6c004e64004c60004e58004c54004e50001e2c001e24004a08004e00004c00004a0000931f004896009524009520009320008f10009704008504008b000082e8007ae8007ae40056a400569c00529c005098005e90004a9000588c00488c00588400568400448400527000507000525800384c00284c002240002e3c002e3800263400203000142000840c00820c007c0c008404008204007c04007204003200008d22008716008712007f0a007f06007f020078fa0078f60070e60056a70054a3003e8e003e8600245200244e001c46001c42009728008d100097040089000086fc007ae80082e40080e40074e40078e0007ed40070d40072d0006ac80062b00058ac0058a80058a40058a000589c00587c00447c005270005070004670004470004070003e70003c70005e6c00386c004e6400446400386400345c005258004658003854004e50002c5000384400324400284400223c00203c005838002438002238001e38002230001a28001828001628005824005224004e24001c2400142400120800580400992f0076eb0060d2005cca005ab3003a73003a6f003a6b000e32000826009728009524009520009320008f14008f10008d10009704008b04008504008b000089000086fc008af4007cf40084ec007cec0082e8007ae80082e40080e4007ae40074e40078e00082dc0072d8007ed40070d40072d0006ecc006ac80062bc0062b00058ac0058a80058a40056a40058a00052a000589c00569c00529c005098006c94005294005094004e94005e90004a9000588c004a8c00488c005e88005688004a88004888004688005884005684004484004480004280005e7c00587c00527c00507c004e7c004a7c00487c00447c005e78005078004478004078003e78005270005070004e70004a70004870004670004470004070003e70003c70005e6c004c6c00446c00406c00386c004e64004a64004864004464003864005e60004c6000446000406000366000326000345c00325c005258004e58004658003858005054004e54004c54003854003654002c54004e50003250002c5000304c002a4c00284c003844003244002844003640003040002240002e3c00223c00203c005838005638005238004e38002a38002438002238001e38003234002834002634002830002230002030001a30001e2c001a28001828001628005824005624005224004e24001c24001a24001824001424004420001420001220000e18001414001014000a1000980c00960c00840c00820c000e0c007208006208006008005e08005a08005808005608005208005008004e08004a08004408004008001c08001408001208001008000a08000808008404008204007c04007a04007604007404007204006c04006204005804005604005204005004004e04001c04001204000c04000a04000804000604000404006a00005c00005200005000004e00004c00004a00004400003a00003800003200003000000400 58 3 35 59 3 38 (.R 1 0x760c 3 59 0 3 58 0 (.R 28 0x5238004624003824004a04004604004404000e040136a5013ca101309d2938391c4e25164e2523142501061d037405256c051f62051e62051b62051862051412050d12050c1205250a05230a05220a0500740c 7 1 2 12 1 5 (.R 21 0x3e38005224002c24004604004404002804001a041f5239155239293825163825294a05284a05274a05234a05224a051f4a051418050d1805014a01001804 1 35 26 1 31 20 (.LM 26 0x2a04012c55165205155005154e05164605151c05004658005204005004004e04001c04231259165225293e05283e05273e050e3e05272805271a05161205290005280005270005014401003e04 1))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R6_pos0 : ckA 14 4417 2 11 11 79 0xdb31cb31ba319b319a316b316a31b531a5316531d431b431a4315431d521b5216521d421c421a4215421b321a32153211a411b3115310b410a410b310531da40ba409b409a408b406b406a40b540a540da30ba309b308b308a307b307a306b306a30d530b530a5306530b430a4305430b520a520b420a4205420b320a320532043201b401b3015301430142013200b300530043004200a320a3304220423 [] [(2, 32, 33), (34, 2, 33)] [(60, 3, 38, 61, 3, 41), (3, 61, 0, 3, 60, 0), (7, 1, 2, 12, 1, 5), (1, 35, 26, 1, 31, 20)] (.R 644 0x448400667c00667800666c006660005254003838002a38004628005024002824001a24001824004c1400461400441400780c0070040044000376f13c7eed22048533627d335c7d333c7d26047d33627933626d3362613336612954552a50551f5c392a56391c50391550392b40392304292a56252856252b40252832251432250d32250c2025260415230415220415215c091f5c093888051f5c052a56052856052b4005017e013f7601220401007eec0088e0005c8400568000627c005c7c00667800627800666c00626c006660006260005454005054005038004038003e38003838004024003824003224002024004208003e08001408000a08004004003e040076000004003f8eed0004ed4486e12a04992904992804992e04852b448133047d31047d2e047d26047d33047931047933046d31046d3304613104612a26552826552a504d2832392004391f04391c04392004251c0425190425100425214009293c091f3c092a36091836091036092830091030090a10090510093886051f3c052004051e04051b0405180405023001008eec0086e000568800504c00364000323800322400760c006208004608004008003c080038080036080032080030080020080010083f8eed4786ed0386ed4784ed4486e14376e1224a992a38992832992a0499290499280499264a8d2b04892e56852e04852b428128547d314a7d264a7d2e047d2a5071264a712a386d264a65023865091e653136612832612a5059233859294e552a38552838552a2c552a504d2a384d28384d28284d1b38410238411c2241091e4119223d2b5c392a5c39285c39192e391922392828352b5c252a5c25285c250d14250c1425010c1d081415439a0d3d880d3d800d2b5c092a5c09295c09285c093144092344092144092044091f44091e44091c44091b44091944091844090844091e40091c40091b40091840090a12090812090508093f80054378053876052b5c052a5c05285c05018601436e012a5001294e010244012a3801293801223801183201006208006ac70072d40086f00086ec0086e40086dc002834002634002830002c24002824008604008f0c008f0800385800365400325000384c00304c003844003244003640003040003234000c0400161b00931c007098004a88005070004e6c005064004e60005058004e54005050001e2c001e24004c08005000004e00004c00009727004a9a00992c009928009728009318009b0c00890c008f080086f0007ef0007eec0056a80056a00054a000529c006294004c94004a90005c8400568400448400547000527000545800384c00284c002240002e3c002e3800263400203000142000880c00860c00800c00880400860400800400760400320000912a008b1e008b1a00831200830e00830a007d02007cfe0074ee005aaf005aab0058a7003e92003e8e003e8600245200244e001c46001c42009b30009118009b0c008d08008b04007ef00086ec0084ec0078ec007ce80082dc0074dc0076d8006ed00066b8005cb4005cb0005cac005ca8005ca4005ca0005c7c00447c005470005270004670004470004070003e70003c7000626c00386c00506400446400386400345c005458004658003854005050002c5000384400324400284400223c00203c005c38002438002238001e38002230001a28001828001628005c24005424005024001c24001424001208005c04009d37007af30064da0060d2005ebb003a73003a6f003a6b000e32000826009b3000992c00992800972800931c009318009118009b0c008f0c00890c008f08008d08008b04008efc0080fc0088f40080f40086f0007ef00086ec0084ec007eec0078ec007ce80086e40076e00082dc0074dc0076d80072d4006ed00066c40066b8005cb4005cb0005cac005ca80056a8005ca40054a4005ca00056a00054a000529c007098005498005298005098006294004c94004a90004c8c004a8c006288005688004c88004a88004688005c8400568400448400448000428000627c005c7c00547c00527c00507c004c7c004a7c00447c006278005278004478004078003e78005470005270005070004c70004a70004670004470004070003e70003c7000626c004e6c00446c00406c00386c005064004c64004a64004464003864006260004e6000446000406000366000326000345c00325c005458005058004658003858005254005054004e54003854003654002c54005050003250002c5000304c002a4c00284c003844003244002844003640003040002240002e3c00223c00203c005c38005638005438005038002a38002438002238001e38003234002834002634002830002230002030001a30001e2c001a28001828001628005c24005624005424005024001c24001a24001824001424004420001420001220000e18001414001014000a10009c0c009a0c00880c00860c000e0c007608006608006408006208005e08005c08005608005408005208005008004c08004408004008001c08001408001208001008000a08000808008804008604008004007e04007a04007804007604007004006604005c04005604005404005204005004001c04001204000c04000a04000804000604000404006e00006000005400005200005000004e00004c00004400003a00003800003200003000000400 60 3 38 61 3 41 (.R 1 0x7a0c 3 61 0 3 60 0 (.R 28 0x5438004624003824004c04004604004404000e040136a9013ca50130a12a38391c502516502523142501061d0378052670051f66051e66051b66051866051412050d12050c1205260a05230a05220a0500780c 7 1 2 12 1 5 (.R 21 0x3e38005424002c24004604004404002804001a041f54391554392a38251638252a4c05294c05284c05234c05224c051f4c051418050d1805014c01001804 1 35 26 1 31 20 (.LM 26 0x2a04012c55165405155205155005164605151c05004658005404005204005004001c042312591654252a3e05293e05283e050e3e05282805281a051612052a0005290005280005014401003e04 1))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R7_pos3 : ckA 12 1088 2 9 11 36 0xb931a9319831793169319531b43194315431b421a42153211941153109410531b8409840794069409540b53065309430543094205320194015300940093005300832083304220423 [] [(21, 3, 0), (3, 23, 0)] [] (.L 85 0x192e0517100500325c002e20002e08170a21170a09002e14001004010c211738151c0c15063805003818000a081c3a19052a09003a18002a141d3819150215003818002a04082a5d1c0619150605002a2000380c002a0c000604150a210108151706151506151c2e0d152e0d032e05001014000c0c00101b003864001420003804003c70001828000804000e13003e78001e3000121c00407f00428000203c001624002243004484002444001a2c00468b00367600367200346700264b001c37003a7000366000385c003058002e54002c50001018000c14000a1000460c002e0c002a0c000a0c002a08002608003a04003404003204002e04002800001c00 1 25) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R7_pos1 : ckA 13 2178 3 10 11 44 0xca41ba41a9418a417a41a641c541a54195416541a6317631c531b5319531653164312a51295126411a510a5109510641c950a9508a507a50a650c6407640a5406540a53064302a5026400a500a4006400942094305320533 [] [(22, 3, 0), (3, 23, 0)] [] (.L 92 0x1e3a69003c68003a68002e6a002e08170a09002e14174815240c15004818000a08244a19052c09004a18002c141e4275254819160215004274004818002c04214c75240619160605004c7400480c002c0c000604264875264675010815170615160615242e0d162e0d032e05003c68000c0c00101b004878004874001420004c90004c8c001828000804000e13004e98001e3000121c00509f0052a000427800203c0016240044960040860038760022430054a400467400407000446c00386c003a64003660002444001a2c0056ab003e7b002a6600286200264b001c37004a90004c8400485c002e58000c14000a1000560c002e0c002c0c000a0c002c08002a08002608004a04003e04002e04002800001c00 26 30) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R7_pos2 : ckA 13 2177 3 10 11 74 0xca41ba41a9418a4189417a417941c641a64196417641c541a54195416541c531b53195316531943164312a51295126411a510a5109510641c950a9508a5089507a507950a6509650c940b940a9408a407a40c640b640a64096407640a54095406540a6309630a53095306530a430643054302a5029502a402640254025301a400a500a4009400640054005300942094305320533 [] [(49, 3, 0), (3, 52, 0)] [(3, 36, 15, 3, 37, 15), (8, 1, 2, 10, 1, 5), (8, 1, 2, 14, 1, 8), (1, 34, 26, 1, 33, 23)] (.R 377 0x3e7ad93d70d90706c131589d30589d25468927528525468525466d284c5d293c5d273c5d29305d294e55293c55273c55272c5501064d2958452758451b32451b2645284c41282c41272c41262c41281e41284c3d3e06390106393106290106293e0625010c21300621010621010c1d3006190206190e10150e061506840d3d680d31680d30680d30620d243e0d1f260d050c0d068209417809036209285809275809225809417a053d7205367005036805275805017a013d6a0100202800202400120c001204002027007ae4007ae0007ad4007ad0002c40002a40002c38002c24007a040082f40082f0003a5c003658003c5400345400364c003624008418008218000c0c008204000c04001a1b008904006c94004e78004c74004e6c004c68004c5c004e58004c58004c40004c3c00243400840c004a08004a00008d13004696008f18008f14008d140089000084f8007cf40082f0007ae400529c005098004a8c005888004688005278005260003c54002c54003e4c003248003244002a40007c38008418008218007c1400840c007c0c007a0c007c04007a04007004003600008716007f0a007f06007f020076fa0076f60076f2006ee20056a70054a300428a00285a00285600224e00911c0087000080f0007eec007ae00078e00076d4006ed40070cc006ac80062b00060b00058ac0058a80058a40058a000589c005278004278004e6c003c6c003864005260003c5c005058004e58004c5800305800364c002c4c005844002c44002844002644002444002638001a3000222c00182c0026280058040093230074e7005ece005cca005ab300407f00407b00407700407300103a00102a00082e00911c008f18008f14008d140089040089000087000084f80082f4007cf40082f00080f0007eec007ae4007ae00078e00070d80076d4006ed4007ad00070cc006ac80068c40068c00062c00062b00060b00058ac0058a80058a40062a00060a00058a00052a000629c00609c00589c00529c005098006c94004a8c005888004a88004688005284005084004e84004a8400468400487c005278004e78004278004c74004e6c004a6c00466c003c6c004c6800386400366400526000505c004e5c004c5c003c5c003a5c00305c005058004e58004c58003658003058003454002e54002c5400364c002c4c003248005844005244004e44002e44002c44002844002644002444005040004c40002c40002a4000503c004c3c00203c007c38002c38002638002434001a3000222c00182c005028004e28002628002028003624002c24002024005020004e20002620001c2000501c00101c008418008218001018000e18007c14002214001c14001014000c14000a1000920c00840c007c0c007a0c00680c00620c00260c001c0c00140c00120c00100c000e0c000c0c007808006208006008005e08005a08005808005008004e08004a08008404008204007c04007a04007404007204007004006c04006804006204006004005804005004004e04002204000c04000a04000804000604000404006a00005c00004a00004000003600 3 36 15 3 37 15 (.R 15 0x7ad8004e54003644006228006020007a0c00620c00600c004a0c000c08002604001c04001404001004000604 8 1 2 10 1 5 (.R 0 0x0 8 1 2 14 1 8 (.R 132 0x4244004404004204003604002c0400200401126d011259215245175245011241097a05224a05214a051b4a051b26052814052714052810052710051b0005014a01005244005040005028004e28007a24005020004e20004a04002604012c4d293c45292e45012c412814412862292762292704293d7c25286021276021280e2127042128601d0a6209086009080c090a0209080209098205167c05097c05256c0528040527040525040522040500505c007c58003c44002e44006228008224007c2400602000601c000c08006c0400040428525d294e5d3e1c593e0a591e4e45174e45310229417a253e7a25300c21300221300c1d30021d162215161c15060609367c05097a05020605007cd800525c004e5c004e44002c44007c38007a24006018001c140006080062040060043e7ad9292a5d272a5d294e552736451636453e02390502393d062530101d3010193006190206190e08150e0211036009034a09367a05026005161c05131c05311405131405101405301005131005310605300605130605001c04001404 1 34 26 1 33 23 (.LM 15 0x2e04175005174e05172205005004004e04002204284205274205114205273605272c05282005272005004204 1))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R7_pos0 : ckA 14 4357 4 11 11 76 0xdb51cb51ba519b519a518b518a51d751b751a7518751d651b651a6517651d641c641a6417641a54175413a6137512b611b610b610a610751da60ba609b609a608b608a60b760a760da50ca50ba509b508b50d750c750b750a7508750b650a6507650b740a740b640a6407640b540754065403b603b503750365036402b602a602b501b500b600b500a500750065006400a520a5306420643 [] [(51, 3, 0), (3, 52, 0)] [(3, 38, 18, 3, 39, 18), (8, 1, 2, 10, 1, 5), (8, 1, 2, 11, 1, 8), (8, 1, 2, 17, 1, 11), (1, 36, 29, 1, 35, 26)] (.R 389 0x407ee13f74e10706c9335ca5325ca5274a9129568d274a8d274a752a50652b40652940652b34652b525d2b405d29405d29305d0106552b5c4d295c4d1d364d1d2a4d2930494006450106452a50352a30352930352830352a18352a503101062d330629010629400625010c21320621010621010c1d32061902061911101511061506880d3f680d33680d32680d32660d26420d212a0d050c0d068609437c090366092a5c09295c09245c09437e053f7605387405036805295c05017e013f6e01001a28002424001a2400120c001204002437002427007eec007ee8007edc007ed0003048002e48003044003034003024007e040086fc0086f8003e64003a6000405c00385c003a54003a24008818008618000c0c008604000c0400201b008d0c00709c00528000507c00527400507000506400526000506000284000503400503000880c004e08004e0000911b004a9e00932000931c00911c008d080089000080fc0086f8007eec0056a40054a0004e94005c90004a9000568000566800405c00305c00425400365000364c002e4800804400881800861800801400880c00800c007e0c008004007e04007404003a00008b1e00831200830e00830a007b02007afe007afa0072ea005aaf0058ab004692002c62002c5e002656009524008b080084f80082f4007ee8007ce8007adc0072dc0074d8006ed40066b80064b8005cb4005cb0005cac005ca8005ca4005680004680005274004074003c6c005668004064005460005260005060003460003a54003054005c4c00304c002c4c002a4c00284c002a4400203c002638001e38002a2c002a28005c0400972b0078ef0062da0060d6005ebb00448700448300447f00447b00104600102e00102a00083a00952400932000931c00911c008d0c008d08008b080089000086fc0080fc0086f80084f80082f4007eec007ee8007ce80074e0007adc0072dc0074d8006ed4007ed00068cc0068c80066c80066b80064b8005cb4005cb0005cac0066a80064a8005ca80056a80066a40064a4005ca40056a40054a000709c004e94005c90004e90004a9000568c00548c00528c004e8c004a8c004c8400568000528000468000507c005274004e74004a74004074005070003c6c003a6c005668005464005264005064004064003e64003464005460005260005060003a6000346000385c00325c00305c003a54003054003650005c4c00564c00524c00324c00304c002c4c002a4c00284c003048002e48008044003044002a4400244400284000203c002638001e38005434005034003034005430005030001a30002a2c005428005228002a28001a28003a24003024002424001a24005420005220002a2000222000541c00101c008818008618001018000e18008014002614002214001014000c14000a1000960c00880c00800c007e0c00680c00660c002a0c00220c00160c00140c00120c00100c000e0c000c0c007c08006608006408006208005e08005c08005408005208004e08008804008604008004007e04007804007604007404007004006804006604006404005c04005404005204002604000c04000a04000804000604000404006e00006000004e00004400003a00 3 38 18 3 39 18 (.R 16 0x7ee000525c003a4c006628006420007e0c00660c00640c004e0c000c08002a04002204001604001404001004000604 8 1 2 10 1 5 (.R 0 0x0 8 1 2 11 1 8 (.R 0 0x0 8 1 2 17 1 11 (.R 138 0x464c004804004604003a04003004002404001a0401127501126123564d19564d011249011235097e05244e05234e051d4e051d2a052a14052914052a10052910051d0005014e0100564c005434005428005228007e24005420005220004e04002a040130552b404d2b324d0130490130352a14352a66292966292904293f80252a64212964212a0e212904212a641d0a6609086409080c090a02090802090986051880050980052770052a040529040527040524040500546400806000404c00324c00662800862400802400642000641c000c080070040004042a56652b5265402261400a6120524d19524d330229437e25407e25320c21320221320c1d32021d182615182215060609388005097e050206050080e000566400526400524c00304c008044007e24006418002214000608006604006404407ee12b2e65292e652b525d293a4d183a4d4002450502453f062532101d321019320619020619110815110211036409034e09387e050264051822051522051222051516053314051514050d1405321005151005330605320605150605002204001604001404 1 36 29 1 35 26 (.LM 16 0x32041954051952051926050054040052040026042a4605294605134605293a052930052924052a1a05291a05004604 1)))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R8_pos3 : ckA 12 1025 2 9 11 87 0xb931a931b831a83198317931783169316831b5319531853175316531b43194318431743164315431b5219521852175216521b421a421842174216421542153211841153108410531b840984079407840694068409540854075406540b830a8309830793078306930b530a530953085307530653094308430643054308520942084207420642054209320832073206320532043201930153014301420093008300530042003200832083304220423 [] [(79, 2, 36), (2, 81, 36)] [(3, 39, 12, 3, 40, 12)] (.R 510 0xd913d048f3d1e1f3d04033d2aa33910a33954a13953a13951a13911a13910a139069b394e9f35049135299f2d1d9f2d1a9f2d1a912d4f99214b992104911d04031d1d83194699051d85050698ed4c8eed068eed4e8ced4c8ced4e04ed4b02a50304a12b5e91024a914f34754e34752c40612c40592c2e592a56552b3e552c2e551f4045202445500e454e0e455006454e06451e3e411d1e411d343d2c62351c32351c24354f1c3550a81d4ea81d4e9a190d1c191d16192a3c1127420d21240d11aa0903aa0911a40955a20954a20953a20952a2094ea20911a20910a20903a2094d98090698094e8c094c8c092b6209256209045009040a094f98054b98054f8e054c8e054b8e05477805008ef0008eec008e10008e0400992000991c009918003e60004058003658003e54004048003848003e44003e40009c18009a1800981800161800980400161b00a338009f34009f30009f2c009f1c00588000567c00587000566c00585c005658009e3c009e38001c2c001c1800a20800a33f00a94400a74400a54400a94000a74000a93800a738009f34009d34009f20009b20009920009720008d04008ef0005cb0005eac005aac00967400847400906800a84400a64400a44400a24400a84000a64000a24000a040009e3c00343c009e3800323800903400323400a81c00a01c009a18009818008e18001a1800901000a20c00220c005008008e0400a552009336008722007d0a0060bb005eb7004ca200ab4c00ab4800a74800ab4400a94400a74400a94000a74000a54000a34000a138009b30009f2c009d2c00992c00972800952400911c009d18009918009718008f18008d14008b1000930c00890c0085040083000080fc007ef8008eec008cec0076e80074e4007ce00072e00086dc0070dc0076d8006ed40062c00062bc0062b00062ac006294004c94004a8c00468000407c003e78003e74003c74005870004070009e68009c68003a68003a6400406000585c004058002e58003e54002e54002c54002a5000284c004248004048003848002e4800aa4400a044009c4400244400a84000a640003e40002240003c3c00203c009e38002238001e38009e34006234002c34002a34002634002434001c34002430003a2c001628001a24001424003e10003c10003a1000ad57007af30068da0066d60064c700448700448300447f00447b004477001032000a2600ab4c00ab4800a74800ab4400a94400a74400a54400a94000a74000a54000a34000a93800a73800a33800a138009f38009f34009d34009f30009b30009f2c009d2c00992c009728009524009f20009b20009920009720009f1c00991c00971c00911c009d18009918009718008f18008d14008b1000930c00890c009904008d040085040083000080fc007ef8008ef0009cec008eec008cec0076e80074e4007ce00072e00086dc0070dc0076d8006ed40062c00062bc0062b0005cb00062ac005eac005aac0058ac00a2a80056a8009ea4009ca40054a4006294004c94005e90005690004a90004a8c004e8400588000468000567c00487c00407c005478003e78009e74009c74003e74003c7400587000407000566c009e68009c68003a68003a64003864005860004060003e6000585c005658003658003058002e58005454002e54002c54002a5000284c004048003848002e4800aa4400a84400a64400a44400a24400a044009c44003e44002c4400244400a84000a64000a24000a040009c40003c40003a40002a40002240009e3c003a3c00343c00203c009e38003238002238001e38009e34009034006234005834003034002c34002a34002634002434001c34002430001c2c001628001a2400142400a81c00a01c009c1c00221c009c18009a18009818008e18001c18001a18001618009e10009a10009010008e10005410005010004810003e10003c10003a10000a1000ac0c00aa0c00a80c00a20c00a00c009c0c00240c00220c00100c000e0c00a208009e08009c08008c08007608006808006408006208005608005408005008001a08000a08000808009e04009a04009804009604009004008e04008404007a04007804005204001a04000c04000a04000804000404006600004400 3 39 12 3 40 12 (.LM 132 0x2a08155609155409152009151a09002a34005608005408002008023ead153e3510a80910a6091f9c092b48091f48092a3c09103c092b2c09009c7c003e3400a80800a608004808003c08002c084e3a7d0d1c7d4e04751f3a391d1e391f30352a9c091d3409542209532209162209161a092a08092408091f08091e08091d0809009ca8009c74005454003a3c003034002c34003c08003a08003408002208001a080008081d77394e52a94e207d4e20752a56551d3c3d1e203d1858351658351e9e091d9e091a9e090d9e09049e091a9c09049a091d0c090d0c091106090d0209040209029e05009ca4007674009c68005860005658005654003e40003c40003a40005834009e08009a08000c08000608048f3d2997391d97391a97391d8d391d77191d8eed1d0ced4e207d4b34754708752c2c612b58592b58552c2c551e3e411d3e411f22411f22392c3835549c09539c094f9c094d9c09119c09109c09069c09035009009cec0096a4008c74009668005858003e44003834007618008e1000500c009c08000c08000608 2)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R8_pos1 : ckA 13 2177 2 10 11 78 0xca31ba31c931a9318a3189317a316a316931c531a53195316531c431a43194315431c521a5216521c421b4219421542153211941153109410531c940a9408a4089406a406940a5409540c930b930a9308a3089306a30c530b530a53095306530a4309430643054302a90a5209520a42094205420a32093206320532043201a301530143014200a300930053004300520042003200932093304220423 [] [(70, 2, 39), (2, 71, 39)] [(3, 39, 12, 3, 40, 12), (56, 3, 35, 57, 3, 38), (3, 57, 0, 3, 56, 0), (10, 1, 2, 14, 1, 5), (35, 1, 20, 37, 1, 26), (35, 2, 20, 37, 2, 26)] (.R 527 0xf81190c8119047f19040319129115088915068915458d110481114687010480fd0402fd0304e13b86dd437edd437cdd1304a10304a12b5a91295a91024a913f00812b525d2c405d2a405d2c305d2c54552c40552a40552a2c5543064d4812494512494806494506492a5e3d1d343d1d263d46203d430639400639461a310110294896254596254588210f20210c1a2143801d43101d46781945781943980d39800d39780d27420d21260d1398091298090e98090398091294094c92091292090e92090392094c8e094a8e09498e09458e09138e09128e09118e090e8e09038e09448609088609457c09437c092b5e09295e09255e092650091950090450090c1609040a09468605467e05437e053b78053f70052c5e053f6a01007ee0007edc007ed4003038007e10007e040087000086fc0086f8004060003e5c00405400385400404c003a4c008a20008820008620001a20008604001004001a2300972000931c009714008f14008d10008d0c008cfc008cf000548000527c00547400527000546000525c00545800525400504c009448009248008e44008c44008c40009238008c3400203400962400202000920c008e0800500800952e00931f00931b004ca200992400952400972000952000932000951c008d10008b1000990c00890c008d08008d000089000087000080fc0086f8008cf0008af0007ee00076dc005aac0058a8005aa40056a4005e94004c94005880005860004054002c54008e4c00864c00424c009848009048008a48008e44008c44003644008c4000344000803c00343c00303c008638008038008030009024008820008620001e2000182000801c00881800861800781800801000860c00800c00780c00240c008004007e04007804008b2200831200830e00830a007b02007afe007afa0074f20074ee006cde005cb3005aaf00469600285a002856001e4e001e4a00992800992400991c00990c008b08008af80084f80082f4007edc007cdc0074d8007ad4006cd4006ed0006acc005eb8005eb4005eb0005eac005ea8005ea4005880004680005474004074003c6c003c6800586000405c00545800305800404c003a4c002c4c008e44008c40002240008c3c005e3c002a3c00283c00263c00203c002638008c34008c30001a30001e2c00182c007008001608005e04009b330072e30064d20062ce0060bf00448700448300447f00447b00143a000a2e00992800992400952400972000952000932000991c00951c00931c009714009114008f14008d14008d10008b1000990c008d0c00890c008d08008b08008d00008900008700008cfc0086fc0080fc008af80086f80084f80082f4008cf0008af0008cec0086ec0078ec0080e40078e4007ee0007edc007cdc0076dc0074d8007ad4006cd4006ed0006acc005eb8005eb4005eb0005eac005aac0058ac005ea80058a8005ea4005aa40056a40054a4005098005e94004c94005a90005690005290004a9000588c00568c004e8400588000548000468000527c005474004074005270003c6c003c68003a68005064004c64004a6400586000546000406000565c00545c00525c00405c003e5c00305c005458003058005254003854002e54002c5400984c008e4c00864c00404c003a4c002c4c009848009448009248009048008e48008a48002a48008e44008c44003644003244008c40003440002240008c3c00803c005e3c00543c00303c002e3c002a3c00283c00263c00203c009838009238008e38008638008038003038002638008c34002034008c30008030001a30001e2c00182c002628009624009024008a24002424008a20008820008620002020001e20001a2000182000142000861c00801c001e1c00181c00101c008c18008a18008818008618007818001018008c10008810008010007e10005010004c10004a10004810000a10009a0c00980c00960c00920c00900c008e0c008a0c00860c00800c00260c00240c001c0c00140c00120c008e08008c08008a08008008007e08007c08007008006e08006408006008005e08005608005208005008004c08003208001e08001808001608000a08000808008c04008804008604008004007e04007804007604007204007004006e04005e04005804001e04001804001004000e04000c04000a04000804000604000404006a00006200004400004000 3 39 12 3 40 12 (.R 0 0x0 56 3 35 57 3 38 (.R 14 0x86dc007e80005454003a3c007e1000720c00700c00500c008a08002608002208001c08001008000608 3 57 0 3 56 0 (.R 37 0x76dc006e8000585c00545c00525400504c00543c008c08008808001008000c08000608002604001c04001404000604047f193b86dd207edd3f08992c2a5d2a2a5d2c545529545528064d01064d2a3a3d010639010629468a09448a09128a09088a09068a0903500903700500700c 10 1 2 14 1 5 (.R 96 0x1752092358050052080058040140b10130b12b4809294809292a09188605188005207605007680008660008060004808002a080040040030043b2681012681431c61401c61011c61430e61400e61408639181e1d152409171e09151e092408091386050e860500768000565c00864c00764c00303c002e3c002a3c008638008038008608007e08002408002208001e08001808000c080008080026040004040e050d0e0501206eed2b585d2c545d43044d3b044d01044d18543d17543d15543d022639430439400239438c09408c093f8c093b8c09118c090f8c090c8c09048c094088090488093b6e09016e091350090f10090c10090610091306091206090e06094002090f02090c0209040209028c05377605131c05131405130605001c04 35 1 20 37 1 26 (.R 6 0x2356090056082502192b2e09002e08004a04 35 2 20 37 2 26 (.LM 45 0x4a18068c95068695008c18008c94008694008c64003204462295430e95014c6546226546046525181d267e05260405190405007e98008c64004c64004a44003244004a30004a10004c08003208004c040032043f0499010499460495430495460465010465250445190445250431250419250219250411264a09194a09250405004a64004a08 6))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R8_pos2 : ckA 13 2113 2 10 11 70 0xca31ba31c931b931a9318a3189317a3179316a316931a53195316531c431a43194315431c421b421942153211941153109410531c940a9408a4089406a406940a54095408540c930b930a9308a3089306a30c530b530a530953085306530a43094305430a420942084205420a320932083207320532043201a3014200a300930042003200932093304220423 [] [(62, 2, 39), (2, 64, 39)] [(3, 33, 12, 3, 34, 12)] (.R 360 0xa6ef9046cf91818f90c04f90402f90d80f5437ef5427ef5407ef50e7ef50d7ef53e74dd046ed90402d9030489245079023e792534492526491e22492348452432451e32452526451934391a1e393f0c393d0c393f06393d0639183235255429162829161e293e16293f86193d861923301121360d1b1e0d0e88090388090e82094480094380094280094180093d80090e80090d80090c80090380093d6a092454091f5409044409040a093e74053e6c053a6c05366405006cc8006c10006c040074dc0074d8003448002a4800324400343c002c3c0032380032340074040087000086fc0086f40080f40078e8007cd8004a68004864004a58004854004a4c00484800863800843800823800803800863400843400803400803000861800800c00800800440800830e0080fb0080f300408a0085040089000087000085000083000086fc0084fc0082fc0080fc0084f40078e4007cdc0074dc006ed8006cc8004e94005090004c9000547c00407c00344800264800324400264400244400363c008838007e38007a38001e38008634008434007e34003234001c34008030003030007c2c00282c006e28002828007e18006e10001c0c006c040076fe0076f60070ea0070e60068de0068da00529f00509b003a7e00204e00204a00204600143e00143a0014360014320089080089040089000076e4007ad40072d40070d0006ac40068c00062bc0060b80054a40054a0005494005490003a68003464003260004a58003458002e50004a4c00343c002c3c00263c007c2c007c28005428002428002028001e28001628001e24001420003010008b130066cb005abe0058ba0056ab00386f00386b00386700386300385f000e26000a220089080089040085040089000087000085000083000086fc0084fc0082fc0080fc0086f40084f40080f4007ef4007cf4007ce80078e80078e40076e4007cdc0074dc007cd80074d8006ed8007ad40072d40070d0006cc8006ac40068c00062bc0060b80054a40054a0005494004e94005490005090004c90004a9000488c00547c00407c005078004878003e7800426c004a68003a68004864003c64003464004660003260004a58003458004854002e50002c50004a4c004848003c48002a4800264800464400264400244400343c002c3c00263c008838008638008438008238008038007e38007a38003238002438001e38008634008434008034007e34007a34003034002234001c34008030007c30007c2c00282c007c28006e28005428004a28002428002028001e28001628001e24001420008618007e18007a18001c18007c10006e10006c10004610004410003c10003010000a10008a0c00880c00860c00800c007e0c007a0c001e0c001c0c000e0c000c0c008008007c08007a08006a08005a08005608005408004808004608004408001408000a08000808007c04007404006e04006c04006604006404001404000a04000804000404005800003800 3 33 12 3 34 12 (.LM 70 0x2208022445114809114609123c09111a09003c48004808004608001a081e04490d86090d8409243c092330090d3009242409008608008408003c08003008002408431c09421c09121c091214092308091e0809180809004644002428003008001c08001408000808234845124a29187c090a7c09047c090e06090a0209040209027c05004848004844003034004a28007c08000608046cf9244a49244a45252445183235191c35252c29437a09427a093e7a090e7a090d7a09034409004a48003238002c28006c1000440c007a08000608 2)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R8_pos0 : ckA 14 4417 2 11 11 84 0xdb31cb31da31ba319b319a318b317b317a316b316a31b531a53195316531d431b431a43194315431d521b5216521d421c421a4219421542153211a4115310a410531da40ba409b409a406b406a40b540a540da30ca30ba309b309a306b30d530c530b530a530853075306530b430a4307430643054302ba0b520a520b420a4205420b320a3207320532043201b301530143014200b300a3005300430042003200a320a3304220423 [] [(76, 2, 42), (2, 77, 42)] [(3, 41, 12, 3, 42, 12), (59, 3, 38, 60, 3, 41), (3, 60, 0, 3, 59, 0), (9, 1, 2, 13, 1, 5), (37, 1, 20, 39, 1, 29), (37, 2, 20, 39, 2, 29)] (.R 683 0x689350e89310b8931068931048731202131040331119d2d1099194d97191e95191a95194a8f191a89190689192a83191e0f194d91114c911146911104890d04030d4d97094d05092a85051073050304ed3e90e90790e94886e91b86e90786e94884e94684e94d04e91098e54c86e51086e54374e51004e54d04c54704c54604c54702c54302c52650a92050a91b50a94d04a91204a90304a94d049d42049d4262993a62992d5e992b5e99314e99024e994300894a34792a3e6d283e6d273e6d430c6d2d56592e44592c44592e2e592e58512e44512c44512c2a514806494e10454b10454e06454b06452c62391d32391d24394c1e394806354406354c182d010e254ea2214ba2211e181d4d88194c88194888194688191b32191916194c0e19480e19460e19310a194d04191b3e1148a40d3c880d3c7e0d29460d23240d12a40911a4090da40903a40911a009529e09119e090d9e09039e09529a09509a094f9a094b9a09129a09119a09109a090d9a09039a094b84094884094784094684094478092d62092b62092762092854091854090454090b1409060a09040a094c90054790054690054c86054886054786054686053e7e054376052e6205436e010086ec0086e80086dc002e3400861000860400911000910c00910800445c004258004450003850004448003a4800981c00901c008c1c00181c009004000e0400181f00a338009f3400a32c009b2c00952000951c009b1800991800951800990c009b08009904008ca80084a80082a800509800588800568400508000507c00587400567000506c00585c00565800585400565000544800a044009e44009a40009e34009830001e3000a220009e0c009a0800540800a146009f37009f33009f2b0050aa00a53c00a13c00a33800a138009f3800a13400a52000951c00911c009b18009918009718009518009118008f18009b10009910009110008d1000890c009b080091080099040085040086ec007ce80074e40086c4005eb4005cb0005eac005aac0084a80054a000629c00509c005c88004e80004e7c004e6c008868005c5c004450002a50009a4800904800464800a444009c44009644009a40008c4000864000824000404000983c00323c008838003238002e3800903400883400882c00322c009c2000901c008c1c00861c00881800861800881000900c00880c007e0c00220c008208007208008804008604007e0400933a00932e008b22008b1e008b1a00811200810e00810a008106007afe007afa0070ea0070e60060bb005eb7004a9e002656002652001c4a001c46001c4200a54000a53c00a53400a52000931c009708008f08008d08008b000086e80084e8007ae00080dc0070dc0074d8006ed40086c40062c00062bc0062b80062b40062b00062ac005c88004a88005480005080004e8000547c00507c004e7c004078005874004474009468003c68003c64005c5c004458005854002e54004448003a48002a4800983c009838006238002838002638002438001e38002434009830003c3000982c00182c001c28001628006218004010003e10003c1000760800140800620400a74b0078ef0068da0066d60064c700488f00488b00488700488300487f00487b001236000a2a00a54000a53c00a13c00a33800a138009f3800a53400a134009f3400a32c009d2c009b2c00992c00a520009b2000992000952000951c00931c00911c009b18009918009718009518009118008f18009b10009910009110008d1000990c00910c008f0c008d0c00890c009b08009708009108008f08008d08009904008d04008504008b000098f80090f8007ef80088f0007ef00086ec008ce80086e80084e8007ce8008ce40086e40082e40074e4007ae00080dc0070dc0074d8006ed4008ec4008cc40086c40084c40074c40062c00062bc0062b80062b4005eb4005cb40062b0005cb00062ac005eac005aac0058ac008ca80084a80082a80054a000829c00629c00509c008298007298005e98005a98005698005498005098004e98005c94005a9400528c005c88005888004a88005684009a80005480005080004e8000547c00507c004e7c009478004078005874004474005670009a6c00986c00546c00506c004e6c003e6c009468003c68003c64003a64003664005460005060004e60005c5c00585c00445c005a58005858005658004458004258002e58005854002e54005650003850002c50002a5000a448009a48009048004448003a48002a4800a44400a044009e44009c44009a44009644002844009a40009840008c4000864000824000304000983c00323c009838008838006238005838002e38002c38002838002638002438001e3800a434009e34009a34009034008834002e34002434009830001e3000982c00882c001c2c00182c001c2800162800242400a220009c2000962000222000981c00901c008c1c00861c00181c00121c009a18009818009018008c18008818008618006218001c18001618000e18006214000c14009810008810008610005410005010004e10004c10004010003e10003c10003610000a1000a60c00a40c00a20c009e0c009c0c009a0c00960c00900c00880c00240c00220c001a0c00120c00100c009a08009808009608008e08008c08008808008608008408008208007808007608007408007208006808006408006208005a08005608005408005008003008001c08001608001408000c08000a08000808009804009004008e04008c04008804008604007e04007c04007804007604007404006204005c04001c04001604000e04000c04000a04000804000604000404006e00006600004800004400 3 41 12 3 42 12 (.R 0 0x0 59 3 38 60 3 41 (.R 20 0x9b08009ae80090e8008ec400849c008498008688008c68005850003a3800741c00861000780c00760c00540c009608002408002008001a08000608 3 60 0 3 59 0 (.R 55 0x7ce8008cc4007498007488007478005c58005858005650005448009840005838009808000608002404001a04001204000604048731318f192785052685053e90e92686e92286e92086e91e86e91b86e94d84e91e0ee92086e54d04c54d04a94308a143089d43089943088146347943087943086d2e28592c28592e58512b58512a06490106492c3a390106350106254d96094c96091196094d840903540903760500760c 9 1 2 13 1 5 (.R 147 0x4154994654814d04814d046d1656092654092054091b5409255c0500549800548000546c005608005c040144b9012eb92a04992a04812a046d2d4c092b4c092b2809179005178805227c05007c88008c80009a6c00905c00885c004c08004008003608002808004404002e042075351b75352075192073193e2489012489463c814d04814d046d481a5d441a5d011a5d480c5d440c5d4490354d5419171c192a1619142209161c09141c092608092008091b08091290050d9005009918009904008298007c88007480007280008c7800746c005a58009048007c48008c40008240002e38002c3800283800903400883400542c008808008608004008003608002208002008001c08001608000c080008080024040004040d05211e75194c05192005191005190d05112673054c05051005052274f92004e91b04e92674e52004e52d5c592e58594804493e04490104491758391658391458390224354804354402352a042d4898094498094398093e98092098091b98091098090e98090b98090698090498093e74090174091254091206091106090d06094402090e02090b02090602090402090298053a7c05121a05121205120605001a04 37 1 20 39 1 29 (.R 6 0x255a09005a082702152d2c09002c08004e04 37 2 20 39 2 29 (.L 110 0x4d8cc54d40c54604c5469a09009b18008d04009ac400829c0062804d41194d0d192086c54d0cc541989d4698814c4e814662194602194d40094698054662054c3005000c0400161b001c2c0032380036670086c400989c009a80006280009a6c009860009a18006218006204003004434ec5064ec5014ec54c209d41209d314e814c20814620814d04813104814d046d0150614c20614c0461204e41414c412788194d4e19314e19271619270a19270215204e091b4e092886052786052804051804050040400086a000889c00869c004e80004e6c009860005060009840008c40008240004e40004c40003040004e2c004e100050080030080050040030044304a10104a14d049d4c049d44049d43049d31049d27048127046d4c046101046127044126044118044127042d270419270215270411284e09264e09184e0927040500829c004e60004e08 49 77))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R9_pos3 : ckA 12 1025 2 9 11 14 0xb8409840794079307830693068309530943093201930093008320833 [] [(7, 0, 0), (0, 9, 0)] [(0, 7, 27, 0, 9, 27)] (.R 9 0x1a3300040e00162800121c00101c000404001a00001800000e00 0 7 27 0 9 27 (.LM 20 0x161c0b141d0b001d00141c0016000b101d0a001d0a18010712010b1001080e0100162000182c001828001420001018000c14000a1000080c001200 7)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R9_pos1 : ckA 13 2177 2 10 11 45 0xc940a9408a4089407a4079406a406940a5409540c930a9308a30893079306a306930c530a53095306530a43094305430a5209520a42094205420a32093208320532043201a3019301430142013200a3004200932093304220423 [] [(28, 2, 0), (2, 30, 0)] [(2, 28, 30, 2, 30, 30), (29, 2, 20, 32, 2, 26)] (.R 122 0x58af00366b003667003663000a2a00081e0056a80056a40056a00054a0005698005098005690005090004c90004a8c00568000548000428000547c00407c005078004e78004478004078003e78005674005074004c74003c74004e70004c70004870003c70003a70005068004c68004868003a68003868004664003c64003a6400386400346400485c00385c00345c00325c004658003258003054002e54004c5000484c003c4c00384c00344c00324c00284c004848002848003244002c4400264400244400343c002e3c00243c00223c003838003238002c38002238001e38001c34002a30001e30001c3000562c00482c00222c00202c001e2c00182c003428002228001e28001c28001c24001424004820001c2000162000561c00501c004c1c00481c00161c00101c005618003a18003418003218001018000e18000a0c005808005608005408005008004e08004c08004408003c08003808001608001008000e08000c08000804003600 2 28 30 2 30 30 (.R 163 0x2b407d2204792b50752b0475283a7126346519345d07185d26344d24344d1e324d1c324d02324d26284d2848452648452834452634452434451d34452424451934390234391a1e39021a39071839023235171e3124562d172a2d171e2d17042d1a1e29111e291a1c25172a21240e212404211a042119042117042128561d26561d24561d1d041d1a041d19041d17041d1d04191a04191904192a5609285609265609205609273c091c3c09193c09283a092638092438091d38091a38091938091738091338090e3809080e09060e0900222800261c00221c00324c003444003244002c4400343c002e3c003438003238002c3800323400342800486800466400485c00465800484800181c00440800428a0054a0004c90004a8c005680004280005074004c68004c50003444002444003438001e38003234001c34002a30002a2c001c28002a200010180054a300529f00549b005297003a8200204a00204600163e00163a0016360056a80056a40056a0005698005690005674005074003c74005068004c68003a6800386800346400485c00385c00345c003054004c5000344c00484800284800343c002e3c00243c00223c001e30001c3000562c00222c00202c001e2c00182c001e2800561c004c1c00481c00161c00101c005618003418003218003c08000e08 29 2 20 32 2 26 (.L 170 0x130e09002608000e0802261d13221d110c1d113a19113419133c09073c09003c4c003a44003444002644002228003c1c003a181e504d1e044d1d32451a32451132291e501d134c1d28261d1d32191132191d0e19110e19135009003e7b00547c003a6400504c003244004c1c003a1c00261c00221c0034180032180022182a3c7d0610691d4c6506106528384d194c45061045193429114821113221111621110e211d4c1d26321d13321d11321d1132191a0e19190e19005678005478004c6400384c00222c00342800482000342000322000341c00321c1938992a50792b40792a40792b3a792b04792a04792650711d38651c504d284c4d28484d26484d1e044d11482d1a1c29191c291a12291a1c251a3221242e21191c21111c211a481d13481d11481d1a321d191c1d111c1d0e101d134c091e4009001c28001c24001c20002c38003258003238003864005078004078003c74005070004e7000504c004c4c00484c00482c002e2000481c001c1c2b04812a567d2804792004791e047528047127047128224d26224d24224d284845264845242e2d24102d1a1c25240e21170e210e0e210e04211d561d17321d0e321d242e1d0e041d1d56191d50091e44090e320900567c004478005674004844003438003238002e2c003420003220003a1c00341c00321c002e1c005008004e08004c08004008003a08001c08 2 19))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R9_pos2 : ckA 13 2113 2 10 11 15 0xc940a9408a408a3089307a3079306a30a530a430a3201a300a3009320933 [] [(8, 0, 0), (0, 10, 0)] [(0, 8, 30, 0, 10, 30)] (.R 9 0x1c3700040e00182c001420001220000404001c00001a00001000 0 8 30 0 10 30 (.LM 21 0x18200c16210c00210016200018000c12210b00210b1a010814010c1201091001001a2c001824000e2e000e26001a30000e18000c14000a1000080c001400 8)) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_R9_pos0 : ckA 14 4417 2 11 11 84 0xdb31cb31da31ba319b319a316b316a31d531b531a5316531d431b431a4315431d521b5216521d421c421a4215421b32153211a411b3115310b410a410b310531da40ca40ba409b409a408b408a406b406a40b540a540da30ba309b309a308a307b307a306b306a30d530b530a5306530b430a4305430b520a520b420a4205420b320a3209320532043201b401a401b301a301530143014200b300a30053004200a320a3304220423 [] [(34, 2, 0), (2, 36, 0)] [(2, 34, 33, 2, 36, 33), (33, 2, 20, 38, 2, 29), (63, 3, 38, 64, 3, 41), (3, 64, 0, 3, 63, 0), (7, 1, 2, 12, 1, 5), (33, 1, 20, 38, 1, 29), (2, 79, 42, 2, 77, 42)] (.R 256 0xa74b0080ff006cea0068e20066cb0066c7003e7b003e77003e73000e3200082200a54000a13c00a33800a138009f38009b2c009b28009b2400992400952400971c00a518009518009318009d1400951400931400911000950c009508008f00008700008cfc0084fc008cf8008af80086f80084f8007ef80082f4008cf00088ec007aec007ce80078e40076e0006ed40092c4006ec40064c40062c00062bc0062b80060b80062b00058ac0062a80058a8005aa40056a400649c006298006098004e98006094004c9400a290005c90005a90005290005090004c90004a9000628c005c8c004e8c00488c00a288005a88005488005288004888004688006a84006284005884005684005484004484006a80005680004880004480004280006278005878005478004c78004478004278004078006a74005a74005274004874004474004074003c7400626c00546c00526c00446c003c6c003a6c006a68005268004868004468003a6800366800386400586000565c00545c00525c003c5c003a5c00305c005458003658003058003454002e54002c5400444c003c4c003a4c00364c00344c002c4c00a248009c48004848004448003a48003448002648009e4400244400324000264000244000283c00203c003638002c38002a3800a234003a34002c34002a34004430003c30003a30003430002c30002630002430001c3000a22c009c2c00442c003a2c00342c00242c00182c002028002424001c24001a24001824001424006220005420001e20001c20001a2000182000122000a218009c18004818004418003418002418001a18001618009a14009614009414000e14000c1400a60c00a40c00a20c009c0c008e0c008c0c00240c000e0c000c0c009c08009208008a08007c08006e08006c08006a08006608006408006208006008005c08005a0800540800520800500800480800440800120800100800a204009604009404009204008e04008c04008604008004007e04006e04006204005604005404001004000a04000804000604000404006800004400003e00003c00003600000400 2 34 33 2 36 33 (.R 350 0x20d4502233d020d394394f94294f94a8cf9038cf94a8af94904c54902c5326299324e99512499510499314c95512491280491315c8d324e8d32048d31048d05048d3204893104890504892a58853704853504853104853704813504813158792c54793104792d527537047535047531546d1d3c6d023c6d08206d31046d353a692a36693704693504692b525d2c3c5d2a3c5d2c305d2c54552c3c552a3c552a2c5508204d263c491d3c49023c491e26490026492422490222490820494e0c495106494e0649260449243a45023a451b26412a2c392a3c352a2c351e2a350234311e26311d26311a263102263102163102342d1e242d4e0c2d2a62211334210e12210d12210c12211d04211b04211a0421010a1d4ea219263c192434190234191e2419010a192604194d961546a40d408e0d40860d0594094e8a094a8a09498a093062092e62092a6209266209295a092d48092948092248092048091d48091a48092e46095144092a44092944092344092144092044091e44091d44091b44091a44091344091244090c44090b44090644090910094994054a8c05498c05467e052a62052144052044051e44051d44051a4405220405024401223c01133601122601006a080072d70078e4001a18008cfc008cf8008cf0002c38002a3800a234002a34002c30002e20002c20008c04009518009514003a5c003658003c54003454003c4c003a4c00364c00344c003c48003a48003448003a44003638003a34003c30003a30003430003a2c00342c003418009a14009614009414009404000a0400141700a338009b2c009b28009b2400547800527400546c00526c00526800525c00545800a248009e4400a22c00202800202000a21800a20c00500800a146009f37004ea200a13c00a33800a138009f38009b2c009b2400952400971c00a51800951400950c008cfc0084fc0086f80084f80060b80058a8005aa40056a400649c006298004e9800628c005c8c004e8c00488c005878005860003c54002c54009c48003c48002648003a44002444003240002a38002430009c2c009c18009614009414008e0c008c0c00860c00240c008c0400860400360000260000993a00912e00912a00912600891e00891a00891600830e00830a007afa0060bb005eb70060b3005eaf00429a00428e00285a002856001e4e001e4a001e4600a54000992400a518009d140093140091100084fc008cf8008af8007ef80082f40088ec007aec007ce80076e0006ec40064c40062c00062bc0062b80062a800649c006284004484006278005878004c78004478004278004078006a74003c7400626c00546c00526c00446c003c6c003864005860003c5c00545800305800444c003c4c003a4c00364c00344c002c4c00264000244000283c00203c002630001c24001a24001824001424006220005420001e20001220004808001008006204 33 2 20 38 2 29 (.R 210 0x9ac80086a800649000629000609000868400867400866c00565c003c30003a20007e0c001808001800037cfd3f84f94d62c90140ad0134a94304a9510499305c91324c91314c91304c913246913146915104913204913104913004914d628d245a8943048543047543046d2b585d2c545d013a311d34311e24311d24311e16311d16311e242d1d242d1754210d54211d2421121221260419240419437c091d5a09244c095124094e24090c24090b24090624094f22090c0009216e05206e051d6e051a6e052b40051610050e10050c10050c240100a218009c1800161800161b00243000a22c009c2c00242c00242400241800a248009c48003448003430003a68003a480040740040040044830086f80084f8009ac4005c90004c9000488c005a88006e84006e80006e74005a74006e6800585c00545c005420002c20002420001c200018200022083193354394f94294f95104993204993104993062955104912e049126049132628d4d0a8d24048d3262894d0a892d0489376a85376285374085376a81376a752d0475376a69373a692c2a5d2a2a5d2c54550224451e242d1d242d121025120425123a212a36211636210e36210c26211204212604192404192162091e62091b6209235c091b5209245009123a095124094e24090b2409062409123c010094f80092c400649800629400509000648c00628c006488006288006a84006284006e80006a80006278006e74006a7400626c006e68006a68005454003c48003a48005434003a20003620002620004614004414007c0c00a208009e08005c08005a08005408005208004c08004608004208003c08003608002408002208001808001608000c08004004003c04000400 63 3 38 64 3 41 (.R 1 0x800c 3 64 0 3 63 0 (.R 22 0x4a93006094002e20001a20001608000e044336a93048954d448d4d6489324889433a6d02182d173a210d3a2101061d0c3c090b0009037e050c3c050b1801007e0c 7 1 2 12 1 5 (.R 34 0x21860521560500868400a204005604000c044354852b2e05511a05061a050086a8002e04001a044302a91754050d54050054042a2c052a1c05002c04001c045104995104912604192404195116094e16090616092a1a051618050e18051710050d1005001804 33 1 20 38 1 29 (.R 19 0x9e084f9c09009c084ea2094e0c0900a208000c0851480906480900a290004818514c91510c91244c1900a298004c18510299260219004c04 2 79 42 2 77 42 (.L 10 0x4d628d4d488d009ac4009a90009a8c4d04c54d04914d048d319a09009a08 35 77)))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm3012_BASE : ckA 12 1089 2 9 11 93 0xb931a931b831a83198317931783169316831b531953185316531b431943184315431b521952185216521b421a4218421542183215321194118411541183115311321094108410531a940b840a8409840794078406940684095408540b830a83098307930783069306830b530a53095308530653094308430643054309520852075209420842074205420932083207320532043201940184019301830153014301420094008400930083005300430042003200832083304220423 [] [] [(3, 45, 12, 3, 46, 12), (2, 42, 0, 2, 40, 0), (70, 3, 32, 71, 3, 35), (3, 71, 0, 3, 70, 0), (9, 1, 2, 16, 1, 5), (41, 1, 20, 43, 1, 23), (3, 65, 0, 3, 59, 0), (85, 2, 36, 87, 2, 36), (41, 2, 20, 43, 2, 23), (42, 2, 27, 40, 2, 27)] (.R 962 0x242b5d0ab1593e9b592e9b59049f390403395aad3516ad350fad3508ad3506a53556a32555a325538b25528b254f8b25078b25068b254f032506032553a5154aa51507a51506a5155b9d15539d15529d154f9d15179d15169d150f9d15099d15079d15069d15039d15569b15529b154f8f153105152f05154aa511529d11529b114e8b114d8b114e85114f9d0d4e8b0d4e8b09458909569b014a8cfd4680fd0180f95b9ced456ac94d6ac1456ac1406ac13b6ac1386ac12458b94d5cb52458b54d5cb13e58ad2e58ad2d58ad5a2cad4d04ad4004ad0256a95a2ca92f62a12e5a99386c953260953e58953658952e58952d58951f40955b2e95592c95582c95562c954e0095386c893e58893658892e58895b2e893c2e89382e89362e890c28895b16894e0c894e00893f008925468130447d326079315e75324a75304a75224a75323c75324a71224a712f4871323c71563471326069324a69304a692c4a69303669561469315e653148652f4865303665386c5d2d585d2d4c5d1d4a5d2d445d2c445d26445d59065d58065d57065d4e065d2d4a592c4a592b4a592a4a59284a59244a592e2e59252e592a2a59282a595710595610594e10594d10595806595706595606594e06594d06592a4855284855222e51326a4d306a4d223e4d222e4d303649304a452c4a452b4a453036452534453c1e455614452d4c41262e414f06412b4a3d1c343d252c3d3c203d1e203d56103d4e103d4d103d223e351b2035172035321835301835326a31306a31121a31111a310f1a315b062d4f062d304a29253429301629561029010e254e062557b42156b42153b4214eb4214db4212b4a212a4221252c21010e21529e19223e191f1a19520e19490e19224a1158b60d57b60d52b60d4eb60d479e0d47960d2d4c0d2b440d262e0d222e0d569a09326a09316a09306a092f6a092b6a09529c054a96054e8c05408c05438a05326a05306a054e8401008d04008d0000b62c00602c00b02800222800222000160c00160400140400242f00222b009d18009d14009d08009d04009cec00364800344800b444007844003444003c40003640003a3c00343c003c30003630003428009c10009c0400a53c00a53800a53400a510004a7800487400487000446c004a68004268004864004a5c00445c004a5800485800485400444800442c00422000a41c00921c00440c000e0c00a404000e04001c1f00b55c00b55800b54c00ab4800ab4400b53800b53400acb8009ab8007cb80078b800589800b69400609400b090005e9000589000b688007888006088005e84006078005e7400606c005e6800b25c005c5c00b45800b25800b05800ae5800ae5400604800b43c00283800283000602c00b42000b22000b02000ae2000b40c00b20c00b00c00ae0c005c0800b16a00af570058ba00b76000b36000b75c00b55c00b15c00b55800b15800af5800b54c00b74800a74800ab4400a73c00a53c00b73800b53800a738009f3800b53400a53400b728009d18009518009514009af8008ac40064c0008abc0062bc009ab8009ab4007cb4005cb4009ab0007cb0006cb0005cb0005ab0006aac0058ac00649400527c004a7c006478004a6800366800486400366400b05c00ae5c00ac5c009c5c009a5c00785c006c5c004c5c00ac58009c58009a58004a58002e58004854002c54003e50003e4c003c4c003448009e4000ac3c009c3c009a3c003e34009c2400ac2000a620009c20009a2000a41c009c1c009e18009c18009a18008a18009e1000a40c009e0c009c0c00960c002c0c009e04009c04009604008a0400440000a95a00a14e00a14a00a14600993e00993a00993600912e00912a0091260089160068cb0066c70052ae00306e00306a00306600265e00265a00265600b76400b76000b75c00b74800ad4400a94400b73800ad3400a33400a130009518009f14009d14009b14008d14009510009110008b10009908008908008d04008d00008b000084f400b6f00076d40070d4006ad0006acc006ac8006ac4006ac0006abc006cb0005898006494005894005694005494005294005094004c94005c90005a90005890004a90006088005888005688004a8800468000467c006478004a74004a7000487000606c003c6c004a5c00445c00365c002e50006a4c00364c00344c00304c002e4c00284c007840002e40002434002234002034001e34001c34006a30006430006030002630001a30004a10004810008004006a0400b96f008f1b0075020072f6006edb006ed7004e9b004e97004e93004e8f001242000a3200b96c00b96800b76400b76000b36000b75c00b55c00b15c00b55800b15800af5800b54c00b74800ab4800a74800ad4400ab4400a94400a73c00a53c00b73800b53800a73800a538009f3800b53400ad3400a53400a33400a13000a52800972800ad2400a72400a52400a324009f24009f1c00971c009d1800951800ad14009f14009d14009b14009514009314008f14008d14009d10009b10009510009110008b10008b0c009908008b08008908009d04009504008d0400ad00009b00008d00008b00008300008cfc0088fc0080fc00acf8009af80086f80080f80084f400b8f000b6f00080f0007ef0009cec0094ec0082ec0078ec0076e00070d8009ad40092d4008ad40080d40076d40070d4006ad0006acc008ac8006ac8008ac4006ac40064c400b6c0009ac0008ac00080c00076c00070c0006ac00064c0008abc006abc0062bc0060bc00acb8009ab80080b8007cb80078b8009ab40080b4007cb4005cb4009ab00092b0008ab00080b0007cb0006cb0005cb0005ab0007cac006aac005cac005aac0058ac00b4a80056a80064a40062a0005ea00052a0005c98005a9800589800b694007c94006494006094005c94005a94005894005694005494005294005094004c9400b090006290005e90005c90005a90005890005490005090004a90004a8c00b688007c88007888006088005c88005a88005888005688004c88004a88005e84005484004a8000468000527c004a7c00467c00447c00407c006478006078004a78006274006074005e74004a74004874004474003c7400ac70005e70004a70004870004470003c70003a7000606c00446c003c6c005e68004268003a6800386800366800386400366400346400b65c00b25c00b05c00ae5c00ac5c009c5c009a5c00785c004a5c00445c003a5c00365c00b45800b25800b05800ae5800ac58009c58009a58005458005058004858002e5800ae54002c54003e50002e50006a4c00644c00604c003c4c003a4c00364c00344c00304c002e4c00284c00604800444800364800344800b44400784400364400344400244400ac40009e40009a40007840003c40003640002e4000244000b43c00ac3c009c3c009a3c00783c003a3c00383c00343c002c3c00223c00203c002838006434006034002e34002634002434002234002034001e34001c34006a30006430006030002630002430002230001e30001a3000b62c00602c00442c00362c00242c00b028003428002228001628009c24002e2400202400162400b42000b22000b02000ae2000ac2000a620009c20009a20005420004220002c20002220002020001e2000142000122000a41c009c1c00921c002c1c001e1c00121c00101c00a418009e18009c18009a18009218008a18002618001a18000e18009e10009c10005010004a1000481000441000b80c00b60c00b40c00b20c00b00c00ae0c00ac0c00a40c009e0c009c0c009a0c00780c00560c00440c002e0c002c0c00200c00160c00140c00120c00100c000e0c00ac08009a08009208008a08008008007608007408007008006e08006a08006408006208006008005e08005c0800b40400a60400a404009e04009c04009604009404009204008e04008c04008a04008604008004006a04006404006204006004001804000e04000c04000a04000804000604000404008400007e00007200004e00004a00004400 3 45 12 3 46 12 (.R 0 0x0 2 42 0 2 40 0 (.R 176 0xb72800ab240094f00092d40092c80092c4008ac40092c000607c006274006270005e7000925c008c58004a4c003c4c003a4c00344c003a3c00363400942400940c00920c008c0c0086045b8b29098b29038b2955a52506a525318b25168b19038b194695154a7ef14902d54902c94550c54902c54902c14550bd4548bd455091572a9130267d316475326075316471323a713132712f3271561e714f0c6d315e6549065d4d5059455059491059490e5949065925604d1e604d1d604d1a604d1d3c3d1c3c3d49103d490e3d1b263549a621490e211b2619490e0d018a0949a405439e0545940500a72400a524009514009f0c0094fc009aa0008aa0009a94008a94009a88008a88006474006074005e68005e6400485400604c00364c003c3c00921c2e07712e076d288b35258b35228b35538b25528b25078b254aa515289d15259d15249d15229d154f9d0d4a88fd5a2cad5a2ca94e08a14d04a14504a1592c95582c95562c95582c914e08914e08893234753034753260692f60692f60653034652e4c5d2e4a592d4a592e48592d48592c4859450659242c5530444d1b444d2d2e411e4a3d2b2c3d252c3d2b2c212a2c21499e192d2e0d439c05009f2400b71400a71400a514009510009d0c009aac009c94006068008a5c005a5c004c5c005858005658005458005058004a5800485800444c006044004430006028008a24008a1c009c10008a0c005c0c005008 70 3 32 71 3 35 (.R 1 0x8e0c 3 71 0 3 70 0 (.R 65 0x94f0009294009288004a7c009274008a74008a7000805800644c002e34002434009c0c007c04002e040020040012040006043b956d4ab6f1496ac9496ac1490c95490c8925607d496275456275490c75450c75496271456271490c69450c6901065d408c59490659460659324a4d323a4d0c1a49010641323a35223a35173a353036352236351736351236353034352526351e26351d26351a26351b1a314e06254a0625010625223a192526191d26191a26194ab60d4e8c0d038c053e8605008c0c 9 1 2 16 1 5 (.R 389 0x2b81055a03012280fd2b80f92580f92280f92b22f92522f95a02f94058ad405899404a99405895406089405889404a89572e89404a5d402c5d405859404a594002210fb40508b40529640500aec00080c00080b00080ac00809400ae8800ae5c008058009a44007c44007844009a3c00b4040064040014040010041181350f81352c23012b23012523011180f91180f1574ac15744c14022c1574a89592e89574a5d401e5940223d324a05323c055a22050a220508220529180500ae9400b28800b25c008044005230004a04003c04002204572c95594a894d5a5d564c5d594a5d4002453e024540023d291a312560051e60051160050a60051e18051118050f1805009ab400ac9800b29400b28800ae5800ac44005234005230003c30002230001e3000600425b76522b76525b16522b16525b76122b76130b75d25b75d22b75d269359119359268b59118b351193154d4cb5582e894d4c5d5748592964352964311e64311e4a31114a310f4a314194253b942541940d3b940d30440530360530240525180500b6c0009a98009298008a9800b69400ae9000b68800b08800b05c008048009244008044006434006430004a3000942400822400762400940c00440400360400240430b16d25b16d22b16d30b15d25b15d24b15d22b15d17b15d0c1ac9584ac15844c15744c14944c10116c14d2eb54d58ad4d2cad4d58994958994558994d4a99494a99454a99562e994d2e99492e99452e994d58954958954558954d2c95584a914d5889495889584a89574a89562e894d2e8901168901166d584a5d4d58594036490116494034454d0c45490c45450c45324a35323a35251a311e1a31111a314aa425419c253b9c255216254e1625520625111a194aa40d52160d0b9c05222e051b1805121805009ab00092b0008ab0009aac00b09400ae9400b08800ae8800806c00806800ac5c009a5c00925c008a5c009a58004a34003c34003a34002234004a3000363000243000a42c009c2c002e0425ad6122ad6125ad5d22ad5d162f351b8b011a8b014d4ab1494ab1454ab14d44b14944b14544b14d4aad4d44ad56445d4d445d49445d45445d01365d2560351e60351d6035116035293e352560311e60311b60311260311160311b4431124431529e2d4e9e2d0ba4051b9e05129e050b9e0522180500b0c000aec000ac94009a94009294008a9400ac88009a88009288008a8800527c009e6c008a6c008a68009e4800924400603400603000443000a42c009e2c30ad6130ad5d2535592c35252535250c1ac14d4495454495563895492c955660894d608949608945608956388929647d45606d4f206d455e694f2049491e45304435221a31529c2d4f9c2d0b9c050078ec00acc800acc0009ac00092c0008ac0008abc00647c00ac7000ac68009268009258009e4000923c004434009c2c3293593093591c93591a9359328b59308b591c8b59308b35168b350f8b353b94f1493ac9453ac9493ac1453ac14934c14534c14538bd4534bd324a7d32267d25267d493a71453a71493a69453a69491e59451e5925644d4f0c494f0241493a3d453a3d222e354e062d121a19419c0d3b9c0d1b2005172005122005171205170605002004 41 1 20 43 1 23 (.R 79 0xb8b800b4b800b4b400b4a8008098007c48008040005c40005a4000822400820c00800c005c0c005a0c00560c5a57350357350357055a57010357015a56f95c56b95a56b90356b95a56b50356b5402eb55cb4ad4d1ead5c06ad5a56a95a10a9402e993e4449402e414012412e12412d12414d10414010412e10412d10414d103d4056252e56252d56254110254010252e10252d10252b06254d56214156214056212e56212d56212a56212bb40d2b100d00b4ac007c8800788800805c00563c0056202280f9227ef15a02ad404c5d40445d2b023d2b0221007cac008098007c94008088007e88005604005204 3 65 0 3 59 0 (.R 172 0x5a5d355a5d012e0445559209574a09564a09324a09114a090a4a09009ab80080b8009208004a084d44b94044b95760095660094960092560092260091160090a6009005c8800b4080060084d04894004892e04895a4409574409564409304409572e09562e094d2e09004a08004408002e08024a89024a5d257009007094257d5d227d5d38769500aef8007694575cf922aeb93b60953860953b44953b608900aef80076c00070c000aeb800b448227d69127d6902455d257d59227d59024525575cf93b44c13844c15aacb957acb922acb911acb938768938048900b4f800acf800acb80076880044085a5b355a5b015a5cf9565cf9255cf9225cf95a5af925b2b922b2b956b0b925b0b922b0b95610b93b2e89022e8900b4b800b2b800b0b800b4b400765c005c2000ae08002e08022f5d255cf9225cf930b6ed25b6ed22b6ed2278ed59b6b958b6b925b6b922b6b91178b9592eb9582eb9572eb9572cb95620b94d20b94020b94d1eb95a10b95910b95810b95610b94d20b55a10b53b125d2e2e414006412e2c3d2e2c212d2c21405a0d175c0900b6ec0078ec00b6b80078b80080b4005c5c005c58005a58009a4800ac40009a40005c400076241081591281351081355b06ed3c06ed5bb8b93cb8b95b06b93c06b9404cb53b065d2e065d2e06592d06594020494d06412e06413b82253b06252eb4214d5a0d4d560d40560d00760c 85 2 36 87 2 36 (.R 15 0x5a9a895a80895a24895a9a494d22494d5c4556ae095a9a0956640929640900b53400b500005c4400ae08006408 41 2 20 43 2 23 (.R 13 0x2ab40902b40502140500b4080014085aac090aac092a56095a440900b48800ac08005608005208 42 2 27 40 2 27 (.LM 5 0x5208295009290209005008000404 2))))))))))) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L2_R2_pm3012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 3 0 1 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 11 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R0_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R0_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R0_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R0_pos0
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
  have hR0 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R1_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R1_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R1_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R1_pos0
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
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R2_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R2_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R2_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R2_pos0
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
  have hR2 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R3_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R3_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 5) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 3) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R3_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 5) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 3) (v := 5) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R3_pos0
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
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR3 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R4_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R4_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R4_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R4_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 11) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR4 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR5_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R5_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R5_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R5_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R5_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 11) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR5 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR5_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR6_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R6_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R6_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 4) (a + 5) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R6_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R6_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 11) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 4) (k + 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR6 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR6_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR7_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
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
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R7_pos3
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm3012_R7_pos1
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
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R7_pos2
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
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 10) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R7_pos0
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
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 10) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 5) (v := 10) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 5) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 5) (v := 11) (k := 2) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (k + 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 5) (v := 11) (k := 3) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 11) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 5) (v := 11) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR7 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k₁ → Wc n (b p₂) true (a + 2) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR7_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR8_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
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
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R8_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R8_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R8_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R8_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 11) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 11) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR8 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k₁ → Wc n (b p₂) true (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR8_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR9_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R9_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R9_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR6 (a + 4) (a + 5) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R9_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR6 (k) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_R9_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR6 (k) (k + 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y' (by decide) hc4
          rw [ps_val (e := 12) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 13) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 11) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 11) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR9 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR9_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 11) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R2_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR9 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 4) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 4) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR7 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
set_option maxHeartbeats 2400000 in
private lemma solve_pm3012 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hbit : b x' (2 * e + 1) ≠ b x' (2 * e)) (ha : b x (2 * a + 3) = b x (2 * a + 2)) (hc : b x (2 * (a + 2) + 3) = b x (2 * (a + 2) + 2)) : False := by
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
  have hlt_c : lt (b x) (2 * (a + 2) + 2) = 1 := by unfold lt; rw [show 2 * (a + 2) + 2 + 1 = 2 * (a + 2) + 3 by omega, hc]; cases b x (2 * (a + 2) + 2) <;> rfl
  have hm0_val : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 3 := by omega
  exact branch_L2_R2_pm3012 hn d b bd rev tri anti isl fit ha2 hce hr2 full hxy hxy' ⟨hm0_val, hm1, hm2_1, hm3⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  exact solve_pm3012 hn d b bd rev tri anti isl fit ha2 hce hr2 hfull hxy hxy'' hbit ha hc
