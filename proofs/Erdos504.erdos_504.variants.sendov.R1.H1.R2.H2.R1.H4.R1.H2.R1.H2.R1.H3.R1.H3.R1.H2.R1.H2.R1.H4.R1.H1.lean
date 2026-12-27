import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
H4.R1.H1: a = 0, a + 5 < e < n - 2 (layouts L0_M2_R1 and L0_M2_R2).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1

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

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (2560 * i + 40 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (2560 * i + 40 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 37 ∧ st.testBit (2560 * i + 40 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 64) (hq : q < 64) (hx : ∀ s, x.testBit s = true → s < 37)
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

lemma oT_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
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
        (Nat.blt t 37 && (Nat.blt s 37 && (df a b && (df p q &&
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
  Nat.ble P 64 && (allb P (fun p => okc Z A E (cd Q p)) &&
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

lemma addSt_ok {P : ℕ} {R : ℕ → ℕ → Prop} {Z : ℕ → ℕ → ℕ → Bool} (hP : P ≤ 64) :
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



private theorem cert_L0_M2_R1 : ckA 8 8 0 6 0 54 0x761175116511461145113611351172116211521132117601750165014601450136013501720162015201320171015101210176107510651046104510361035107210621052103210760075006500460045003600350072006200520071006100510021000502050301020103 [] [] [] (.M 0 0x0 0 4 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.L 48 0x89f08189e08101f0800227c00227800258800279430289c002aa0002a0c00050c00141400175000195c301a64001c6800290c001e08001c08001008001f040029a000289800103c000f34002e04002304002bb820249820208c200b34202484002178002b74002074001550000b20000814001d00001500000700001d7820041c20041420050c001e08000404001d000 2 34) (.L 68 0x8d20810234800120808c14814810810120404ae04102308002e04009f8c10ad7c1bad041b5f04102d7c0b5e7c102d780b4278109e04101f08001e08002d7c002c780030b4002fb00032c03031bc3033c80033c40034cc00340c00060c00091800290c002304001f04001e040029a0002898002e48000c24002e04002304002bb8202bb420249820208c201448300e30302484002178002b74002074001550000f38001d00001500000700001d7820041c202eb400237c001f7800113c002d08001e08001108000404001d000 2 35)) (.LM 93 0x1f3807db3817da38101f6c001f6806ad7c138f7c17d06c17d03c102d7c002d68001f400691b41b417c17c1401b6e04101a44002e040010040b4168168d4417c2401042401b62041b9f04109f04101f08002e7c00227c00220400258800279430289c002aa0001a38002a0c00050c000c38200c2400091800131400060c001008001f04001a0400164c00103c001b38001a34000f34000e3400340c00290c002e04002304002bb8202bb420208c201858300b342034cc0033c40029a0002898002278002b74002074001a60000b20000814001d00000700002fc4202498201d7820041c200414202eb4002fb0002d88002484002c78002178001b68002d44001b40000f3800113400050c001e08001b08000404001d000 14)) (.LM 63 0x35140035000d4a141d4a001035280d49281d74241034240d0624103418000a140d0a1812b4141034280d07281d002810341c0034000d46281d05241d031c1d050010341400350c00340c0034cc0033c4002fc4202fb0002c7800290c001e080011080010080029a000289800113c00103c000f38002498200c38202484002178000c24000a1800091400070c000500001d7820041c2004182004142035d0000a24000a1c00351800091800050c001e08000404001d00000a000007000 5)) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_m1 : ckA 9 136 0 6 0 11 0x82113211820132012101820032008100210001020103 [(1, 1)] [] [] (.LM 13 0xa0400080400092820072020091800071800060000050000030000041420020c2004080002040 1) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_m0 : ckA 9 136 0 6 0 4 0x8100210001020103 [(0, 12), (1, 254)] [] [] (.LM 3 0x20c2002040003000 3) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_2_m2 : ckA 9 136 0 6 0 40 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 [(0, 251), (1, 254), (2, 2)] [] [] (.L 51 0x69708169608101708001a5c001a58001c68001e70301f7800217c00228430220c00060c000f1800103c00114030124400270c00269c20269400134800249420144c30248c00235800200c001608001408000e08000c08001f80200d38200b30201f74000d2c000b28001b74200928201b6400195800091c00071400185c30155820081c30041420050c0016080018040004040015000008000 2 26) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_2_m3 : ckA 9 136 0 6 0 17 0x85016501450135015201510185106510451035105210510021000502050301020103 [(0, 251), (1, 254), (2, 253), (3, 4)] [] [] (.LM 16 0x61400050c00071800100c000f4020081c300f38000920000d38200a24300414200d30000c2c000b08000a080004040 5) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_3_m2 : ckA 9 136 0 6 0 32 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 [(0, 247), (1, 254), (2, 6)] [] [] (.L 42 0x5d40815d30810140800175000174c00195c001b64301c6c001e70001f78301f0c00050c000b14000d2c000e34300f3800103c001140301d0c001308001108000a08001c74200928201c6800092000186820072020185800164c00071800061400155030124c200c2c30041420050c001308001504000404001200000c000 2 23) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_31_m3 : ckA 9 136 0 6 0 17 0x85016501450135015201510185106510451035105210510021000502050301020103 [(0, 247), (1, 254), (2, 253), (3, 4)] [] [] (.LM 16 0x61400050c00071800100c000f4020081c300f38000920000d38200a24300414200d30000c2c000b08000a080004040 5) = true := by decide +kernel

private theorem cert_pm_L0_M2_R2_32_m3 : ckA 9 136 0 6 0 18 0x850165014501350152015101210186007600650046003600620061000502050301020103 [(0, 247), (1, 254), (2, 251), (3, 2)] [] [] (.LM 17 0x51000040c00061400110c00104420071830103c00081c000e3c200e34000d30000920000b30200a24300c08000a08000b000 4) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R0_pos3 : ckA 9 128 0 6 1 32 0x86017601650146013601620181017101510141013101210185106510461046004500360035008200620052003200610051004100310021000502050301020103 [] [(14, 2, 0), (2, 16, 0)] [] (.L 55 0x3c40413c204100f10000f0803c21013d10810113c00110800040804523c111a0816970813d008144e08110108109804101808001a60001a5c001b68001c6c301d70001138000404001e7400124400123c001a10000910001f78301960301348300c2430175800165400155000103c000f34000e2c000d28000b20000a1c000718000614000510001f0c00080c00070c001708001308001904001804000404001400000c000 1 15) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R0_pos1 : ckA 10 272 0 7 1 32 0x97018701760157013701720132019101810121019610761057105610471037103610721062104700460037003600720062007100610021000602060301020103 [] [(10, 2, 0), (2, 12, 0)] [] (.LM 55 0xb0402c204100b0800892c12510810112404472414501c10101c04051c140e14100e1400110803831412cc08144a08109704101708001a5c00050c001b68000d14001c6c301d70001038000f3400112800134430134030123c301e7400144c00144800091c000714001f7830196820185c301550300414201958001140000c2c000b24000a20000818001f0c000e0c00060c00050c0015080018040017040004040016000 1) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R0_pos2 : ckA 10 264 0 7 1 29 0x97018701760157013701720191018101610121019610761057105700560047003700360092007200620032007100610021000602060301020103 [] [(13, 2, 0), (2, 15, 0)] [] (.L 52 0x38404138204100e10000e0803821013900810103800100800040804113811170815d408138f08140d0811010810950410150800175400175000185c001960301a64001138001034000404000b38201b68001140000b20000814001710000710001c6c301654301350201244300c34200a1c300414200f38000c24000918001c0c00060c00050c001408001208001604001504000404001300000a000 1 14) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R0_pos0 : ckA 11 552 0 8 1 31 0xa80198018701680138018201a101910171012101a710871068105810670058005700480038003700a2008200720032008100710021000702070301020103 [] [(13, 2, 0), (2, 15, 0)] [] (.LM 70 0xe10038210138110139108139304101138001304044d3813933414c40410133800131004c23814c210138f08110f08100f10000f0803c21013d10810133400110800040804d03814c234111908165608144d0811010810970410170800195c001958001a64001b68301c6c001340001134000404001244300b40201d70001348000b20000814001910000710001e7430185c30155820144c300c34200a1c30041420113c001038000f38000c24000918001e0c00060c00050c001608001408001308001804001704000404001500000a000 4) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R1_pos3 : ckA 9 8 0 6 1 26 0x86017601650146013601620132018101710121018510850075006500460036008200720062008100610021000502050301020103 [] [(17, 3, 0), (3, 18, 0)] [] (.LM 47 0xf1403c61413c214114e08100f18000e1403c01813cd1413481413831413820c10d10813c200101108001444001550001654301758000e0800185c000f34000e34000d30000c2c000814000600001350200a2c200418200414201960001244001340000d20000920000a1c00071400061400190c00110c00050c000f080012040004040010000009000002000 5) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R1_pos1 : ckA 10 264 0 6 1 28 0x9601760165014601360172016201320191018101710151012101951065104510351052109200720032006100510021000502050301020103 [] [(17, 3, 0), (3, 18, 0)] [] (.LM 57 0x122804852814961415861410161800121405831815801814831414811415910c11440415950015500011880014020010154000050c001754000a1400185c301960000b28000404000c2c301a64001648000d30000818000710001b68301458201348300e3430092030091c30041820041420165400164400143c000614000510001b0c00120c00110c00060c00050c001008000e08001304001204000404000f000009000008000002000 10) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R1_pos2 : ckA 10 136 0 6 1 22 0x8201320191018101210195108510651045103510521092008200520032005100410021000502050301020103 [] [(18, 3, 0), (3, 19, 0)] [] (.L 50 0x5531414cb1410132c00151404c62c154414101318000b1400151004c31814c11812c81412c61415431415431015520c11840410060c000b18000c2c000404000d3030154c000e34000814000710001454200f3830092030091c30041820041420154800144400103c000a24000b2000061400061000051000130c00120c00060c00050c00040c001008001304000404001100000a000 5 21) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R1_pos0 : ckA 11 648 0 6 1 21 0x82013201a101910181012101a5106510451035105210a200520032005100410021000502050301020103 [] [(16, 3, 0), (3, 17, 0)] [] (.L 50 0x51114144a14101128001414044628150414101118000a1400141004431814411812881412861415031415031015100c11840410060c000a18000b28000404000c2c301444000d30000814000710001350201244300e3430092030091c30041820041420144000133c000a2000061400061000051000110c00100c00060c00050c00040c000e08001204001104000404000f000009000 5 20) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R2_pos3 : ckA 9 128 0 6 1 23 0x86017601650146013601620185106510451035105210820052004200320051004100310021000502050301020103 [] [(18, 3, 27), (3, 19, 27)] [] (.LM 53 0x1230048730148530130914100c2400121c03052414841c130614100c1800121400121004831c130a1813071814831414811014930c14910410070c001104001348001244000c1c00134830144c000d3000050c000404000e34301550000f38000a1800091400081400081000165430103c300b28300b24300b20300c2800071800061400071000051000160c00130c00120c00070c001008000404000b000 12) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R2_pos1 : ckA 10 272 0 7 1 34 0x9701870176015701470137017201620132019101810161012101961076105710561037103610721062103600920072006200320071006100310021000602060301020103 [] [(28, 3, 30), (3, 29, 30)] [] (.L 93 0x71014140c14101c40001030000c14071740140930131d14101740001d30001024041a7015ca40175c3015db28140624140e18101a40001c30001b28000e18001d14001c1406814017433017033016c32816c028138318174314170314171d0c16dc0c13060c169b0414130416d600158200101b58000a0c00060c001b04001d70001c6c001c68001c5c000e28000d18001e74301e70301f78001038000f3400102800050c00124030113c30207c001c68001b68001348001344000c2400091800081400130400218030196820185c30144c300b20300418201b5c001a58001954001340000a1c000c1800051000210c001d0c001c0c000e0c00070c00060c001608001408001804000404001500000b00000a000002000 5 28) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R2_pos2 : ckA 10 264 0 7 1 31 0x9701870176015701470146013601620161014760961076105710561037103610721062109200620052009100710061005100410021000602060301020103 [] [(26, 3, 30), (3, 27, 30)] [] (.LM 78 0x1a14069b14168e14138a1416c714100e28001b1c03852816d51c15481c138614101a38001520000e18068838155a20138b18101a54000e2c001a20055b6813862c168920138718101b54001a24000e1c05596c15436c16832416832016c31c13831c10080c00070c001b68001b64000e20000d1c001c6c001038000f3400124030113c301d70001348001344000b18000a1400071400090c001e7430186420144c300c2c300c2830042420041c20041820041420185c00175800195400092000081c000718000614001e0c001b0c001a0c00150c000e0c00080c001608001408000404000c000009000 5) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_R2_pos0 : ckA 11 552 0 8 1 58 0xa8019801a70187016801670158014801470138013701a201820172013201a10191017101210148709810a710971087106810671058104810381037109210821072103210a70097008700680067004800470038003700a20092008200720062003200a10081007100610021000702070301020103 [] [(50, 3, 33), (3, 51, 33)] [(2, 20, 0, 2, 16, 0)] (.R 417 0xdf5cc19b1cc1dc3cc1983cc1003c81df4c41dc3c4165a8c1a417418e2681b416018d65c18945c1c825c18c25c18825c199f48199e4815d4481cc3481c83481c434819a2441893441cc3441c8344198344174b3c189d30199a30189a30175a3015d43016cd301646301c83301b43301b40301a403016192c18932c15d32c174c2c16872c1c832c19832c174c28174b281646281044281b44241c8320189a1c16da1c16cd1c12cc1c18861c1c831c196318189a18175a1816d91818d418174c18168c18150c18148c18128b181dc3181cc3181c43181b43181a43181943181743181683181b41181a41181b40181a4018164b14144b141dc6141686141646141dc3141cc3141609101289101b41101cf50c1d730c1cb30c1c730c1b720c1a720c19720c14870c12070c10070c14860c14460c12c60c11460c1cad081b69081b680817620815220813000812c0081b6e0410a9041762041646041184041144041a6d001b680011cd00118c0010c70010c6001a0200102908002900002da4002da0000c0c000b0c00070c00060c002d04000c04000b040006040035cc0033c80033c40032b40030b4001a3000193000192c001a1c003718001a180019180035cc3035c83035c03037d40036d40037d00037cc0037c4002678002668001d68001c6400235000175000224c00174c00144c001f48001344001d30001d2c00370c00350c0017080004040036dc20217c30217830217430207030155c200f4c200f442038d80037d40037d00036d00035d00030b00032a4002da4002da0002284002280002274002268001758001654002250001550002648001f4800113c001130000d3000172c00132c00112c000f2c000c2c000c28000b28000d1c00081c002218001918001218001118000c18000b18000718001114000b14000614002d1000091000080c002908002e040022040007000006000039e0302fd0202fc4202bb8202bb4202bb0202aa43027a020248c302488301050201048200e34300e30300e2c300e28300e2430042020041c2004182004142038d80037d40036d40037d00036d00035d00037cc0035cc0033c80037c40034c40033c40032c40032b40030b4002eb40030b0002fb00032a4002da4002da0002ca0002b9c003298003198003294002d9400258c00268800238800228400228000267c00267800297400227400236c002668002368002268001d68001b68002964002364001c64001b64001a6400296000236000226000196000235c00225c00235800175800165400225000175000155000174c00144c002648001f48001e48001748001448001344001244001140001d3c00113c00103c001b34002630002230001d30001b30001a30001930001730001430001230001130001030000d30001a2c00192c00182c00172c00132c00112c000f2c000c2c001928000c28000b28001824000a2400261c00221c001a1c00121c000d1c000c1c000b1c00081c003718001918001218001118000c18000b18000a18000718003714001114000b14000a14000614002d10000a1000091000061000051000390c00370c00350c00330c00320c00310c00260c001d0c001a0c00120c00110c000c0c000b0c00070c00060c00050c002908002808002408002308002208001d08001708002e04002d04002a04002904002204001d04001904001804000404000204002700000e00000d00000c00000b000008000007000006000002000 2 20 0 2 16 0 (.LM 186 0xc08031d08131708131108101730001130001d08001108008b7415f2301ca63014663015e23015cb30108b3015e32c15e22c12e30813220812e208174f08144f0812cf0810325c00263000223000232c00222c000f080c925c19b23018b23018d82c18982c18ca2c18d92818c52818d91418cb1417410813c108174a0410236400324800323000232c00182c001d28000f0408c6641cb1481ca6481c8b30198b301c803016292c1c9a2c199a2c18c62c17452818e21818db18188718175a1413e90410326800266800296000314800264800264400293c001d3c00292c00221c002318001b18001a14000f04000a04003200062da41ca68811e6881c87681987681c734819b34819914819b34419b2441a4b3c174b3c104b3c1a5d2c189d2c199a2c189a2c175a2c1a4a2c1a452c1a412c1a5928174b281a452819b21c18e51816cc18175a141a5914174b14168b1412dd04129904174b041c8700103298002974002964002d60003348003344001b30001d2c001a2c00192800321c002518001d04000b0409b3c81604b41a4c74104c741c87681a46641a41641b49601cd1481cc6481c46481cf2441cc5441a6d3016c73016c63017462c16862c16852c1645281b44241c881c1cf7181c7718196d18175a1816c7181cf71416861414500813d008132d0413190412d9041645041037cc0037c4003398003248003244002d30002930003220001b1c003718002d18002918001a18003714001914002d10001810001008000b08001904000a040 2)) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm2012_BASE : ckA 9 136 0 6 1 42 0x860176016501460145013601350182017201620152013201810171015101210185106510461045103610351062105210321046004500360035008200620052004200320061005100410021000502050301020103 [] [] [(2, 16, 0, 2, 14, 0), (3, 29, 0, 3, 28, 0), (36, 3, 27, 38, 3, 27)] (.R 311 0x9a58c111f8c18e48810e17018607018014415d83c14583c14483c18c23c16c23c154b2814c728198528154b24154a24150a2414c72414862410442418c420188420180420108420128b1c124b1c15d31815531815cb18154b1814cb18124a1815c31815431814c318170118170018151214150a14148a1413ca1414c61414861414481012881012481014861019011018c11018011017c11019a80c19280c17620c124a0c120a0c13460c12860c12460c12060c11060c12040c17010c112008181c0818db08181b0814180813d80811010819200418e00417e004109c0414860410c604120404118404114404172000181b00118b0016c200101c08001c0000207000206c000a0c00060c002004000a0400060400289000268c00248800248000247000132c00122800131c00131800121800240c00269030279800154c00144800183c00113c00152c001528001428000f24000f20000d1000260c00040c000404001754301650300d3c20289c00289800279400269400289000248800238800218000247c00207c00247000207000206c001c6c00185c001858001840000f34001428000f28000d28000b28000f24000b24000a24002220000f20000a20001218000d18000b18000a18000918000a14000614002410002310002210002010001f1000081000220c00210c001c080022040006000029a0302394201e88201e84201e80201e7c201d70301a6c201960300e40200c2c300c28300c24300c2030041c20041820041420289c00289800279800279400269400289000268c00258c00248c00248800238800248000238000218000247c00237c00207c00227400247000217000207000236c00206c001f6c001c6c001e6800185c00185800175400174c00154c001c48001448001c4400184400174400184000173c00113c001434000f34000e3400172c00152c00132c000e2c001428001328001228000f28000d28000b28002624001324001224001124000f24000b24000a24002320001120000f20000a2000092000131c000b1c000a1c00091c001218000d18000b18000a18000918000818002614000a14000914000614002410002310002210002010001f10000d10000a1000091000081000061000051000290c00280c00260c00240c00230c00220c00210c001c0c00170c00150c00130c000a0c00090c00070c00060c00040c002308001c08001b08001908001808002404002304002204002004001f04001d04001c04001204001104000404000304000204001a00000c00000b000006000002000 2 16 0 2 14 0 (.R 0 0x0 3 29 0 3 28 0 (.R 135 0x8c43415d124190a0c134108134404102428001124000f24000d10091c28145c2413dc2415d52415d324155324135410101c28001c2400172400152400132400141000c49013db8c13dc6c17113c17092817052819042818c42817122417052415c52415452414c52418c42417012415d31415531417121415091011090c18c80c101c48001c44002320001314001410000a10000910000904035b8c14607017064815d52815d328155328170128151224154a2414442418e22018c22017011815d314155314154a1414ca14151210129210125210125204118a04102044001b34001528001328001424001224002220001c18001210000808000a0401248c13db8c14448017014818084418c23416c23415cf2815c62815462814c62814c52814c62419852415052414c52414852418042018c22018812015d31815531817031815121415cf1414c61414851014811019040c134e08120408129204148504101b3c00173c00113c002628001318002614001214002410002310002010001110001c0c000e080008080004080012040009040008040 36 3 27 38 3 27 (.L 26 0x9a32418d72418cf24198a2418c32410268c00235c00233c00262800232400230c024a8c19838c18cf5c18ca5c18cd3c18c23c18cd2815c92819832818cd0c13cd0810233400172400260c000d080 9 38)))) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R0_pos3 : ckA 9 128 0 6 2 26 0x86017601650146013601620181017101510141013101210185106510451045003500520051004100310021000502050301020103 [] [(9, 18, 1), (18, 10, 1)] [] (.LM 35 0xa04029204101228048928148b2410122c04892c101448001550001654301758000b2400185c000c2c001960301348300d3030144400114000103c000f38000a2400092000081c00071800061400051000190c00070c001108000d08001304001204000404000e000 1) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R0_pos1 : ckA 10 272 0 7 2 23 0x97018701760157013701720132019101810121019610761056104610460036006200610021000602060301020103 [] [(7, 14, 1), (14, 8, 1)] [] (.LM 31 0x804020e04100e2003872013891c100e2403872410113800124400134830144c00091c000a24301550000b28000718000614001654301044200f38300c2c30041420103400081c00160c00050c000c08000f04000e04000404000d000 1) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R0_pos2 : ckA 10 264 0 7 2 23 0x97018701760157013701720132019101810121019610761056105600460036006200610021000602060301020103 [] [(8, 14, 1), (14, 9, 1)] [] (.LM 31 0x904024e04100e24038824138a20100e2803882810113800124400134830144c000a20000720201550000b28000718000614001654301044200f38300c2c30041420103400092000160c00050c000c08000f04000e04000404000d000 1) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R0_pos0 : ckA 11 552 0 8 2 24 0xa801980187016801380182013201a10191012101a7108710671057105700470037007200710021000702070301020103 [] [(8, 15, 1), (15, 9, 1)] [] (.LM 32 0x904024f04100f2403c82413ca20100f2803c82810123c00134800144c301550000a20000b28300720201654000c2c00071800061400175830114820103c300d3030041420113800092000170c00050c000d08001004000f04000404000e000 1) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R1_pos3 : ckA 9 8 0 6 2 20 0x72013201810171012101851075106510451035108210721052105100410021000502050301020103 [] [(16, 5, 5), (5, 17, 5)] [] (.L 33 0x4471410111c00111401d34411504411534014c51c10131400071401504c11c614100718000a1c000b28301344000c2c00124c200d3030081c30041820041420134000114000123c000e3400092000061400060c000e08001104000404000f000009000 5 17) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R1_pos1 : ckA 10 264 0 6 2 19 0x7201320191018101710121019510651045103510921052105100410021000502050301020103 [] [(14, 5, 5), (5, 15, 5)] [] (.L 32 0x3c714100f1c000f1401d23c114e3c11523814851c101214000714014e4811c61410071800091c000a2430123c000f38000b2800114820103c300c2c30081c30041820041420123800113400061400060c000c08001004000404000d000008000 5 15) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R1_pos2 : ckA 10 136 0 6 2 20 0x82013201910181012101951085106510451035109210821052105100410021000502050301020103 [] [(16, 5, 5), (5, 17, 5)] [] (.L 33 0x4471410111c00111401d34411504411534014c51c10131400071401504c11c614100718000a1c000b28301344000c2c00124c200d3030081c30041820041420134000114000123c000e3400092000061400060c000e08001104000404000f000009000 5 17) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_R1_pos0 : ckA 11 648 0 6 2 19 0x82013201a101910181012101a510651045103510a21052105100410021000502050301020103 [] [(14, 5, 5), (5, 15, 5)] [] (.L 32 0x3c714100f1c000f1401d23c114e3c11523814851c101214000714014e4811c61410071800091c000a2430123c000f38000b2800114820103c300c2c30081c30041820041420123800113400061400060c000c08001004000404000d000008000 5 15) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3012_BASE : ckA 9 136 0 6 2 35 0x86017601850165014601450136013501820162015201320181017101510121018510651045103510821052104210321045003500520042005100410021000502050301020103 [] [] [(5, 22, 5, 5, 21, 5), (21, 10, 1, 21, 9, 1)] (.R 69 0x2d95413c51c13451c15a01413cd14130d1410192c000b28002014000d1402da6416412c12d12813c81c13461418031411460c10195400060c001904001c64000d18001e70301f78000f34001128000f2000200c001f8020103c30092820217c001f74001140001a2c000920000818002284301b74201768201764201654301244300e34300e2c300418200414201a64001b6000205800185000174c000d3000112c00091c00081c00071400061400220c00060c001408001208001a04001604001504000b04000404001300000e000 5 22 5 5 21 5 (.R 8 0x54b28130d1c11550410152c000f1c000d1c001514000c140 21 10 1 21 9 1 (.LM 20 0x904025504101524054724154f1c10153c05473c10151c05451c15411c154c1410153000070405453011cc04101514000c040541141305041005040 1))) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R0_pos3 : ckA 9 128 0 6 3 33 0x851165114611451136116211460145013601350162015201510141013101210182106210521086007600650046003600620051004100310021000502050301020103 [] [(24, 3, 27), (3, 26, 27)] [] (.LM 70 0x1b3803976c16dc5c16c73815c638101c5c001b1c000e1c001718000e18071e5c17995c11875c15d81c16d61c138f1c16031c138f1813c718161f0c101e64001f6000161c000f1c079f6417c360119d5c13c81c15831c15980c10081c001b58000920000a24301e70001c6c001d5c000b28001e70301f78001f74001f64000c2c00207c30103c301038300d3030195c00185c00185800175400155000144c001348001244000f38000f20001d1800071800061400051000200c001f0c00180c00070c001408000d080004040011000010000 14) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R0_pos1 : ckA 10 272 0 7 3 36 0x961176115711561147113711361172116211321147014601370136017201620132019101810161012101921072109700870076005700370072007100610021000602060301020103 [] [(23, 3, 30), (3, 25, 30)] [] (.L 82 0x60500101814001800061f14161f0017c500101f60001f1407d66017d714101f5c001f5800175400154400171400110807d45817de50109c4415cd14101e50001c44001734079050171044179c4015c33413470c101c4000070c07024016031415c31416190c11c60c11c50c10060c000718000714001008001b4000081c000920301e70001d6c000a2400217c302178302074302284002280001650001440000b28000d14000500002388301a70201354201244300f40200e34300c2c300414201f78001960001858001140001a3c00133c000d1c00230c00190c00170c00050c001c08001008000c08001204000404000f00000e000 0 24) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R0_pos2 : ckA 10 264 0 7 3 28 0x9611761157115701560147014601360162016101210192107210621097008700760057003700720071006100510021000602060301020103 [] [(22, 3, 30), (3, 24, 30)] [] (.LM 62 0x1638058638158538101618001614015958158f1810195800163c000e1806555811435816575415833c138f18159a0c13c80c10195c001a58000f1800080c065a5c16835813c81815831812070c12060c10070c00081c000818000920000a24301a5c001754000b28001454201a6400144c001348000c2c000e1400050c001b6830114820103c301038300d30300418200414201654000f38000f20001914001b0c001a0c00160c00060c001208000d080004040011000010000 14) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R0_pos0 : ckA 11 552 0 8 3 35 0xa7118711681167115811381137118211721132118701680158014801380182013201a101910171012101a2108210a80098008700680038008200810071000702070301020103 [] [(21, 3, 33), (3, 22, 33)] [] (.LM 68 0x183806053810181406031416160c10160c059e0c101e0c060c1417950c10183000185c001e5400145c20145420144c001340000e14001008009b40138014114c00101b40000c1406cf40130314101b3c000c0c06c23c13060c11840c10050c000614000610000f08001a3c00071800081c301d6c001c68000920002078302074301f7030218000217c000a2400228430196c20124c201140300e3c200d30300b28301e5800185800103c001938001238000c1800220c00040c001b08000b08001104000e00000d00000c000 14) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R1_pos3 : ckA 9 8 0 6 3 20 0x72013201810171012101821072106210860076006500460036006200610051000502050301020103 [] [(16, 3, 0), (3, 17, 0)] [] (.L 37 0x4d10c144c0c10113000130c04433014d00c13060c10100c000c0c00060c03060c11850c11840c14010c10050c00061400061000071800081c300920001344000a2400124c200d3030134000123c000e34000b28000c1800110c00040c000b08001104001004000304000f00000e000 3 19) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R1_pos1 : ckA 10 264 0 6 3 20 0x72013201910181017101210192106210960076006500460036006200610051000502050301020103 [] [(15, 3, 0), (3, 16, 0)] [] (.L 37 0x4d00c140c0c10103000130c04033014cf0c13060c100f0c000c0c00060c03060c11850c11840c13c10c10050c00061400061000071800081c300920001340000a2400124c201140300d30300b2830133c001238000c1800100c00040c000b08001104000f04000304000e00000d000 3 19) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R1_pos2 : ckA 10 136 0 6 3 21 0x820132019101810121019210821062109600860076006500460036006200610051000502050301020103 [] [(17, 3, 0), (3, 18, 0)] [] (.L 38 0x5120c148d0c10123400140c04833415110c13460c10110c000d0c00060c03460c11850c11840c14410c10050c00061400061000071800081c300920001448000a24001350200e34300b28301444001340000f38000c2c000d1800120c00040c000c08001204001104000304001000000f000 3 20) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_R1_pos0 : ckA 11 648 0 6 3 20 0x82013201a101910181012101a2106210a60076006500460036006200610051000502050301020103 [] [(15, 3, 0), (3, 16, 0)] [] (.L 37 0x4d00c140c0c10103000130c04033014cf0c13060c100f0c000c0c00060c03060c11850c11840c13c10c10050c00061400061000071800081c300920001340000a2400124c201140300d30300b2830133c001238000c1800100c00040c000b08001104000f04000304000e00000d000 3 19) = true := by decide +kernel

private theorem cert_L0_M2_R2_pm3021_BASE : ckA 9 136 0 6 3 35 0x85116511461145113611351162115211321146014501360135018201520132018101710151012101821062105210860076006500460036006200510021000502050301020103 [] [] [(3, 18, 0, 3, 17, 0), (3, 25, 27, 3, 23, 27)] (.R 67 0x2164001c4000143c000d1400120c000d0c085864170240175b3c15003c13461414950c13460c11850c14810c100614001008001400001b50001c44001b40001b3c00071800081c301e70001d6c002160001d50000920002078301f7430166020218000217c001650001440000a2400150c002284301a70201354201244300f40200e34300b28300414201960001d58001758001548001140001a3c00133c000d30000d1800220c00210c000f0c00050c001c08001008000b08001204000404000304000f00000e000 3 18 0 3 17 0 (.R 9 0x79050171044179c4017543c130d1414431416610c130d0c10110c0 3 25 27 3 23 27 (.L 19 0x7160c170c0c101c3000160c071e58170530158f0c101e5800163c001c14079458159d3c17111415970c101e50001c44001d3c001114000c140 3 28))) = true := by decide +kernel

private lemma pm_cases_L0_M2_R2 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 0 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 1, 0 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {0, 0 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 < m) ^^ decide (e - 1 < m))) :
    PmAt 2 0 1 2 0 e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 1 2 0 e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 2 1 0 e (b x) (b y) (b x') (b y') := by
  have Y := lay_of (n := n) (Z := 9) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have mx_lt : lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) < 4 := by
    have := lt_lt (b x) (2 * 0 + 2); have := lt_lt (b x) (2 * (0 + 1) + 2); omega
  have my_lt : lt (b y) (2 * 0 + 2) + 2 * lt (b y) (2 * (0 + 1) + 2) < 4 := by
    have := lt_lt (b y) (2 * 0 + 2); have := lt_lt (b y) (2 * (0 + 1) + 2); omega
  have mx'_lt : lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b x') (2 * 0 + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b y') (2 * 0 + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hm1 : lt (b y) (2 * 0 + 2) + 2 * lt (b y) (2 * (0 + 1) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_m1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0x82113211820132012101820032008100210001020103 1) 1 = true ∧ ei (cd 0x82113211820132012101820032008100210001020103 1) 8 = 0 + 1 ∧ b1 (cd 0x82113211820132012101820032008100210001020103 1) 0 = false := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) = 2 ∨
      lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_m0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x8100210001020103 0) 1 = true ∧ ei (cd 0x8100210001020103 0) 8 = 0 + 1 ∧ b1 (cd 0x8100210001020103 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; have h2 : lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) ≠ 2 := fun h => hne (Or.inl h); have h3 : lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) ≠ 3 := fun h => hne (Or.inr h); rcases (show lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) = 0 ∨ lt (b x) (2 * 0 + 2) + 2 * lt (b x) (2 * (0 + 1) + 2) = 1 by omega) with hv | hv <;> (rw [hv]; decide)
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x8100210001020103 1) 1 = true ∧ ei (cd 0x8100210001020103 1) 8 = 0 + 1 ∧ b1 (cd 0x8100210001020103 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
  rcases hm0 with hm0_2 | hm0_3
  · have hm2 : lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_2_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 0) 1 = true ∧ ei (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 0) 8 = 0 + 1 ∧ b1 (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 1) 1 = true ∧ ei (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 1) 8 = 0 + 1 ∧ b1 (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 2) 1 = true ∧ ei (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 2) 8 ≠ 0 + 1 ∧ b1 (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 2) 0 = true := by decide
        have heq8 : ei (cd 0x8511651145113511521186017601850165014601450136013501620152018101710151012101861076106510461036106210860076008500650046003600820062006100510021000502050301020103 2) 8 = 6 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    have hm3 : lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_2_m3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 0) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 0) 8 = 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 1) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 1) 8 = 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 8 ≠ 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 0 = true := by decide
        have heq8 : ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 8 = 6 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 8 ≠ 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 0 = false := by decide
        have heq8 : ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 8 = 6 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact Or.inl ⟨hm0_2, hm1, hm2, hm3⟩
  · 
    have hm2 : lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨
        lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_3_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 0) 1 = true ∧ ei (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 0) 8 = 0 + 1 ∧ b1 (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 1) 1 = true ∧ ei (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 1) 8 = 0 + 1 ∧ b1 (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 2) 1 = true ∧ ei (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 2) 8 ≠ 0 + 1 ∧ b1 (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 2) 0 = true := by decide
        have heq8 : ei (cd 0x86017601850165014601450136013501620152018101710151012101861076106510461036108210621085006500450035005200510021000502050301020103 2) 8 = 6 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; have h1 : lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 1 := fun h => hne (Or.inl h); have h2 : lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 2 := fun h => hne (Or.inr h); rcases (show lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 0 ∨ lt (b x') (2 * 0 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 by omega) with hv | hv <;> (rw [hv]; decide)
    rcases hm2 with hm2_1 | hm2_2
    · have hm3 : lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_31_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 0) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 0) 8 = 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 1) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 1) 8 = 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 8 ≠ 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 0 = true := by decide
          have heq8 : ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 2) 8 = 6 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 1 = true ∧ ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 8 ≠ 0 + 1 ∧ b1 (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 0 = false := by decide
          have heq8 : ei (cd 0x85016501450135015201510185106510451035105210510021000502050301020103 3) 8 = 6 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inl ⟨hm0_3, hm1, hm2_1, hm3⟩)
    · have hm3 : lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 1 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L0_M2_R2_32_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 0) 1 = true ∧ ei (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 0) 8 = 0 + 1 ∧ b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 1) 1 = true ∧ ei (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 1) 8 = 0 + 1 ∧ b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 2) 1 = true ∧ ei (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 2) 8 ≠ 0 + 1 ∧ b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 2) 0 = true := by decide
          have heq8 : ei (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 2) 8 = 6 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_2]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 3) 1 = true ∧ ei (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 3) 8 ≠ 0 + 1 ∧ b1 (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 3) 0 = false := by decide
          have heq8 : ei (cd 0x850165014501350152015101210186007600650046003600620061000502050301020103 3) 8 = 6 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 0 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inr ⟨hm0_3, hm1, hm2_2, hm3⟩)


set_option maxHeartbeats 2400000 in
private lemma branch_L0_M2_R2_pm2012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 0 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 1, 0 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {0, 0 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 0 1 2 0 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 1 0 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (0) (e) k → Wc n (b p₂) false (0) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 3 ∧ k + 1 = e - 2) ∨ (k = 3 ∧ k + 1 < e - 2) ∨
                 (3 < k ∧ k + 1 = e - 2) ∨ (3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 6) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 7) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 7) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 552) (l := [0, 1, 2, 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
  have hR0 : ∀ k₁ k₂, 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (0) (e) k₁ → Wc n (b p₂) false (0) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (0) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (1) k → Wc n (b p₂) true (0) (1) (k + 1) →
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
    · have Y := lay_of (n := n) (Z := 9) (f := 8) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 648) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (1) k₁ → Wc n (b p₂) true (0) (1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (e) k → Wc n (b p₂) true (0) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 3 ∧ k + 1 = e - 2) ∨ (k = 3 ∧ k + 1 < e - 2) ∨
                 (3 < k ∧ k + 1 = e - 2) ∨ (3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 6) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 7) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 7) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm2012_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 552) (l := [0, 1, 2, 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L0_M2_R2_pm2012_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 0) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 0) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 0) (v := 8) (k := 3) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (e) k₁ → Wc n (b p₂) true (0) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 9) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_M2_R2_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 0) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 0) (v := 6) (k := 3) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 0) (v := 6) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := true) (u := 0) (v := 6) (k := 4) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (3) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L0_M2_R2_pm3012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 0 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 1, 0 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {0, 0 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 1 2 0 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 2 0 e (b x) (b y) (b x') (b y') := hpm
  obtain ⟨q0, hq0⟩ := full true (0) (1) (e + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hmem : (e + 1) ∈ ({0, 0 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega)
  obtain ⟨q1, hq1⟩ := full false (0) (1) (e - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp)
  have hR0_step : ∀ k, 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (0) (e - 1) k → Wc n (b p₂) false (0) (e - 1) (k + 1) →
      p₁ ≠ q0 → p₂ ≠ q0 → Zo (2 * n - 1) (d p₁ q0) (2 * (0) + 1) = true → Zo (2 * n - 1) (d p₂ q0) (2 * (0) + 1) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q0 p₂) (2 * (0) + 1) = true := by
      rw [Zo_rev (rev p₂ q0 hne2) (bd p₂ q0 hne2) (bd q0 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q0) (2 * (0) + 1)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 3 ∧ k + 1 = e - 2) ∨ (k = 3 ∧ k + 1 < e - 2) ∨
                 (3 < k ∧ k + 1 = e - 2) ∨ (3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 5) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 5) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 6) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 6) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 6) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 552) (l := [0, 1, 2, 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (0) (e - 1) k₁ → Wc n (b p₂) false (0) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ q0) (2 * (0) + 1) = true → Zo (2 * n - 1) (d p₂ q0) (2 * (0) + 1) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (0) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq0) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (1) k → Wc n (b p₂) true (0) (1) (k + 1) →
      p₁ ≠ q1 → p₂ ≠ q1 → Zo (2 * n - 1) (d p₁ q1) (2 * (1) + 2) = true → Zo (2 * n - 1) (d p₂ q1) (2 * (1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q1 p₂) (2 * (1) + 2) = true := by
      rw [Zo_rev (rev p₂ q1 hne2) (bd p₂ q1 hne2) (bd q1 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q1) (2 * (1) + 2)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 8) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 648) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (1) k₁ → Wc n (b p₂) true (0) (1) k₂ →
      Zo (2 * n - 1) (d p₁ q1) (2 * (1) + 2) = true → Zo (2 * n - 1) (d p₂ q1) (2 * (1) + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq1) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 9) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_M2_R2_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have w_hc3 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 9 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
    subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have w_hc2 := hc_std (s := false) (u := 0) (v := 5) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have w_hc3 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have w_hc4 := hc_std (s := false) (u := 0) (v := 5) (k := 3) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 9 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 0) (r := 0) (by decide) (by decide) (show 0 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0
    subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L0_M2_R2_pm3021 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 0 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {0, 0 + 1, 0 + 1, 0 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {0, 0 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {0, 0 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (0 < m) ^^ decide (0 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (0 < m) ^^ decide (0 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (0 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (0 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 2 1 0 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 3 0 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 3 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (e) k → Wc n (b p₂) true (0) (e) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 3 ∧ k + 1 = e - 2) ∨ (k = 3 ∧ k + 1 < e - 2) ∨
                 (3 < k ∧ k + 1 = e - 2) ∨ (3 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 6) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 7) (k := 3) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 7) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 552) (l := [0, 1, 2, 3, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 3 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (e) k₁ → Wc n (b p₂) true (0) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 3) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (1) k → Wc n (b p₂) true (0) (1) (k + 1) →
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
    · have Y := lay_of (n := n) (Z := 9) (f := 8) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 264) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 648) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R2_pm3021_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (0) (1) k₁ → Wc n (b p₂) true (0) (1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (0) (1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({0, 0 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 9) (f := 136) (l := [0, 1, 2, 3, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_M2_R2_pm3021_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 0) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 0) (v := 6) (k := 3) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (3) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit _gr near a e ha0 hae hen _hem full x y x' y' hxy hxy'
  subst ha0
  rcases Nat.eq_or_lt_of_le (show e + 1 ≤ n - 2 by omega) with hR1 | hR2
  · have Y := lay_of (n := n) (Z := 8) (f := 8) (l := [0, 1, 2, 3, e - 2, e - 1, e, n - 2]) rfl (show 0 < 8 ∧ 8 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
    exact close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 0) (E := 6)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial
      (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M2_R1
  · rcases pm_cases_L0_M2_R2 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' with h1 | h2 | h3
    · exact branch_L0_M2_R2_pm2012 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' h1
    · exact branch_L0_M2_R2_pm3012 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' h2
    · exact branch_L0_M2_R2_pm3021 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' h3

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1.sol
