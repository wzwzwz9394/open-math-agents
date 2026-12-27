import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
The opposite pairs (a, a + 3) and (a + 2, e - 1) cannot coexist when e = a + 6 or e = a + 7,
e < n - 1 and only the class (true, a, a + 3, e) is empty, for all n >= 10. Fourteen contracted
layouts, each refuted by a kernel-checked propagation certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1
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
    · cases x.testBit k <;> simp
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


def bad (S q c : ℕ) : Bool :=
  bif b1 q 1 then Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) else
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


def im (Z A C E Q p q : ℕ) : Bool := (fun a b =>
  !b1 a 1 && (!b1 b 1 && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Nat.blt (ei a 4) (ei a 8) && (Nat.blt (ei a 8) Z &&
      (Nat.ble (ei a 12) (ei b 12) && (Nat.blt (ei b 12) Z &&
        ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
          ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
            (!b1 a 0 ||
              ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) C) || (Nat.blt (ei b 12) E || Nat.blt E (ei a 12))) &&
               ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) C || Nat.blt C (ei a 12))) &&
                (!(Nat.beq (ei a 4) C && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) A || Nat.blt A (ei a 12)))))))))))))))))
  (cd Q p) (cd Q q)

def wn1 (A C x : ℕ) : Bool := (Nat.beq x A || Nat.beq x (A + 1)) || (Nat.beq x C || Nat.beq x (C + 1))
def wn2 (C E x : ℕ) : Bool := (Nat.beq x (C - 1) || Nat.beq x C) || (Nat.beq x (E - 1) || Nat.beq x E)

def nx (A C E q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) C && Nat.beq (ei q 12) E)) ||
    ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) C)) ||
      (Nat.beq (ei q 4) C && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) A)))))

def okc (Z A C E q : ℕ) : Bool :=
  bif b1 q 1 then (Nat.beq (ei q 4) A && Nat.beq (ei q 8) C) || (Nat.beq (ei q 4) (C - 1) && Nat.beq (ei q 8) (E - 1)) else
  Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) &&
      (((wn1 A C (ei q 4) && wn1 A C (ei q 8)) || (wn2 C E (ei q 4) && wn2 C E (ei q 8))) && nx A C E q)))))

def ckA (Z f A C E P Q : ℕ) (T : Tr) : Bool :=
  Nat.ble P 128 && (allb P (fun p => okc Z A C E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A C E Q) (fun _ _ _ _ _ _ => false) T 0 rm)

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

structure Mm (n Z S : ℕ) (κ : ℕ → ℕ) (q : ℕ) (f : ℕ → Bool) (m : ℕ) : Prop where
  lt : m < 8
  ds : Ds (2 * n - 1) f (b1 q 0) (ps n Z κ (p1 q m)) (ps n Z κ (p2 q m)) (ps n Z κ (p3 q m))
  c1 : Ct Z (p1 q m)
  c2 : Ct Z (p2 q m)
  c3 : Ct Z (p3 q m)
  nb : bad S q m = false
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

lemma mm_std (Y : Lay n Z f κ) {q : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = false) (e1 : ei q 4 < Z) (e2 : ei q 8 < Z)
    (e3 : ei q 12 < Z) (n1 : ei q 4 ≠ ei q 8) (n2 : ei q 12 ≠ ei q 4) (n3 : ei q 12 ≠ ei q 8)
    (h : Wc n g (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) :
    ∃ m, Mm n Z (SL Z f) κ q g m := by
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
  refine ⟨g1 + 2 * g2 + 4 * g3, by omega, by rw [P1, P2, P3]; exact D, by rw [P1]; exact C1, by rw [P2]; exact C2,
    by rw [P3]; exact C3, ?_, fun _ => ⟨h, by rw [← l3]; omega⟩⟩
  rw [bad, h0, cond_false, P1, P2, P3]
  rw [aj_no Y C1 C2 C3 D (by omega) (by omega) isl, aj_no Y C2 C1 C3 D.p1 (by omega) (by omega) isl,
    aj_no Y C1 C3 C2 D.p2 (by omega) (by omega) isl, aj_no Y C3 C1 C2 D.p2.p1 (by omega) (by omega) isl,
    aj_no Y C2 C3 C1 D.p1.p2 (by omega) (by omega) isl, aj_no Y C3 C2 C1 D.p2.p1.p2 (by omega) (by omega) isl]
  rfl

lemma mm_x (Y : Lay n Z f κ) {q i j : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = true) (e1 : ei q 4 + 1 < Z) (e2 : ei q 8 + 1 < Z)
    (k1 : κ (ei q 4) = i) (k1' : κ (ei q 4 + 1) = i + 1) (k2 : κ (ei q 8) = j) (k2' : κ (ei q 8 + 1) = j + 1)
    (hj : j < n - 2) (hij : i < j) (x0 : g 0 = b1 q 0) (x1 : g 1 = !(b1 q 0))
    (hw : ∀ m ≤ n - 2, g (2 * m + 2) = (!(b1 q 0) ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) (anti : g (0 + (2 * n - 1)) = !(g 0)) :
    ∃ m, Mm n Z (SL Z f) κ q g m := by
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
  refine ⟨g1 + 2 * g2, by omega, by rw [P1, P2, P3, one, E1, E2]; exact D, by rw [P1]; exact ⟨by omega, by omega, by omega⟩,
    by rw [P2]; exact ⟨by omega, by omega, by omega⟩, by rw [P3]; exact ⟨by omega, by omega, by omega⟩, ?_, fun h => ?_⟩
  · rw [bad, h0, cond_true, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · cases r : Nat.ble 4 (g1 + 2 * g2) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true r; omega
    · by_contra hadj
      rw [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hadj
      have hj_eq : j = i + 1 := by rw [← k2, ← hadj.1, k1']
      have hg1 : g1 = 1 := by omega
      have hg2 : g2 = 0 := by omega
      exact Dorig.no isl (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [h0] at h; cases h

lemma Mm.rd (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {t : ℕ} (ht : t < 37) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 36 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 36 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {e d : ℕ} (he : e < 36)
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


lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {a c e A C E q : ℕ} (hAE : A + 2 < C ∧ C + 2 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (C) = c ∧ κ (C + 1) = c + 1)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e) (_kC : κ (C - 1) = c - 1)
    (h : nx A C E q = true) (h48 : ei q 4 < ei q 8) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z)
    (n1 : ei q 12 ≠ ei q 4) (n2 : ei q 12 ≠ ei q 8) :
    ¬ (b1 q 0 = true ∧ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ) = {a, c, e}) := by
  have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
    intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
  rintro ⟨hs, heq⟩
  have mem : ∀ z ∈ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ), z = a ∨ z = c ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (κ (ei q 4)) (by simp)
  have m2 := mem (κ (ei q 8)) (by simp)
  have m3 := mem (κ (ei q 12)) (by simp)
  have e1 : ei q 4 = A ∨ ei q 4 = C ∨ ei q 4 = E := by
    rcases m1 with m1 | m1 | m1
    · exact Or.inl (iq (by omega) (by omega) (m1.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq (by omega) (by omega) (m1.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq (by omega) hE (m1.trans kE.2.symm)))
  have e2 : ei q 8 = A ∨ ei q 8 = C ∨ ei q 8 = E := by
    rcases m2 with m2 | m2 | m2
    · exact Or.inl (iq h8 (by omega) (m2.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h8 (by omega) (m2.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h8 hE (m2.trans kE.2.symm)))
  have e3 : ei q 12 = A ∨ ei q 12 = C ∨ ei q 12 = E := by
    rcases m3 with m3 | m3 | m3
    · exact Or.inl (iq h12 (by omega) (m3.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h12 (by omega) (m3.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h12 hE (m3.trans kE.2.symm)))
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;> omega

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
    {a c e : ℕ} (hae : a + 2 < c ∧ c + 2 < e) (he : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))
    {A C E : ℕ} (hAE : A + 2 < C ∧ C + 2 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (C) = c ∧ κ (C + 1) = c + 1)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e) (kC : κ (C - 1) = c - 1)
    {P Q : ℕ} {T : Tr} (h : ckA Z f A C E P Q T = true) : False := by
  have wnk : ∀ e1 e2, ((wn1 A C e1 && wn1 A C e2) || (wn2 C E e1 && wn2 C E e2)) = true →
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
      ({κ e1, κ e2} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1} := by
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
      have q1 : c - 1 + 1 = c := by omega
      have q3 : e - 1 + 1 = e := by omega
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kC, kA.2.2.1, kE.1, kE.2, q1, q3]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kC, kA.2.2.1, kE.1, kE.2, q1, q3]
  have ex : ∀ r, okc Z A C E r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x, mm_x Y (i := a) (j := c) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)⟩
        | false =>
          exact ⟨y, mm_x Y (i := a) (j := c) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x', mm_x Y (i := c - 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kC)
            (by rw [hr1, show C - 1 + 1 = C by omega, kA.2.2.1]; omega) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).1
              rw [t0, h']; simp) (isl x') (anti x' 0)⟩
        | false =>
          exact ⟨y', mm_x Y (i := c - 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kC)
            (by rw [hr1, show C - 1 + 1 = C by omega, kA.2.2.1]; omega) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).2
              rw [t0, h']; simp) (isl y') (anti y' 0)⟩
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hAE hE kA kE kC h7 h1 h2 h3 h4 h5)
      exact ⟨z, mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z)⟩
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) κ (cd Q u) (b z) m) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => M⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 M using pick
  have Z36 : 3 * Z ≤ 36 := by have := Y.z1; omega
  have top : ps n Z κ 36 = 2 * n - 1 := ps_top Y Z36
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
  refine ck_ok (P := P) (rm₀ := bits (fun k => bad (SL Z f) (cd Q (k / 8)) (k % 8)) (8 * P))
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
        · have u_mem : κ (ei (cd Q u) 4) ∈ ({a, c, e} : Finset ℕ) := by rw [← hset]; simp
          have v_mem : κ (ei (cd Q u) 8) ∈ ({a, c, e} : Finset ℕ) := by rw [← hset]; simp
          have k_mem : k ∈ ({a, c, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at u_mem v_mem k_mem
          have eu : ei (cd Q u) 4 = A ∨ ei (cd Q u) 4 = C ∨ ei (cd Q u) 4 = E := by
            rcases u_mem with h' | h' | h'
            · exact Or.inl (iq (by omega) (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq (by omega) (by omega) (h'.trans kA.2.2.1.symm)))
            · exact Or.inr (Or.inr (iq (by omega) hE (h'.trans kE.2.symm)))
          have ev : ei (cd Q u) 8 = A ∨ ei (cd Q u) 8 = C ∨ ei (cd Q u) 8 = E := by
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
              have hkv : κ (ei (cd Q u) 8) = c := by rw [ev]; exact kA.2.2.1
              omega
            · have : e < κ (ei (cd Q u) 12) := by rw [← kE.2]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = c := by rw [ev]; exact kA.2.2.1
              omega
          · rcases c14 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < c := by rw [← kA.2.2.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : c < κ (ei (cd Q u) 12) := by rw [← kA.2.2.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
          · omega
          · omega
          · rcases c24 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < a := by rw [← kA.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = c := by rw [eu]; exact kA.2.2.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : a < κ (ei (cd Q u) 12) := by rw [← kA.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = c := by rw [eu]; exact kA.2.2.1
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
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hex; cases hex
    · intro u hu
      rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
  · refine ⟨fun p q _ _ _ t ht => ?_, fun u hu => ?_⟩
    · have := ((rd_tb _ _ _ _).mp ht).2
      rw [Nat.zero_testBit] at this; cases this
    · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]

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

def Q_G11_L0_R2 : ℕ := 0x853165318431543186217621852165214621452183216321532184116411541183116311531143111621152124112311840164015401830173015301430106210521240123014101310186307630853065306430543086207620852065204620452063205320841064105410831063105310431016201520241084006400540083006300530043000620052024002300410031000522052303020303
def T_G11_L0_R2 : Tr := (.M 0 0 0 254 (.LM 8 0xa04000804000e14000c1000141c001418001a2b001a00 1) (.M 0 0 0 247 (.L 62 0x1e3255003c540032541e38551e3655191655192c2d002c2c003858003854003c70003c6c003e7800427c0044870044080060080076c00082ec009504009928004008009b33003e82003e74003a6c003654002a2c009a0c00160c00100c002423009b2c00970c0086f4002a4800162800101c001418000e18000c10007a04000804003054008004006a04007d020074f60066d6003467003463007ce80074dc0066bc0060bc005eb0006ea80058a8003c64003258005400003400 21 30) (.M 0 0 1 247 (.LM 10 0x2e0000200000285e001c42002844001c2800141c002214000e14000a04 0) (.M 0 0 2 254 (.LM 22 0x180c00160c002c30002a2c00120c00262700385800365400384c003c70003a6c003e78003e74008e0c008d1e00407f008d100089040082e00070b4005a08004008 3) (.M 0 0 2 251 (.LM 63 0x1418000c1000080400162b002c2c006a040066d6002e5b0066c00060bc005eac0056a4005200002e00002000001e42001e2c0f322d00322c192a2d003254193c55003c541e38551e3655192c2d0f062d0f180d0076c00082ec009504009928003c6c003854003654002c2c002a2c00160c009b33009a0c00180c002c30003858003c70003e7800427c00920c008e0c009126008d1e004487009118008d14008b080084e40072b8003c6400325800323c001e30006008005c08004408 6) (.M 0 0 0 251 (.L 43 0xc160d00180c002c30003858004870004a90004e9400509f00160c005008004c08004a9a004a8c00466c003654002a2c001628001418000c10000804001c2c009a0c008e0c006a04009936008d1e0066d600203b009928008d100095040089040082ec0076c00066bc0060bc005eb00058a800182c00160c006008005400002000 3 12) (.M 0 0 2 253 (.LM 63 0x281c142a1d15101d140c1d002a2000101c002818000e18000c10000804006a040068d60068c0347ec1007ec03f76c1007eec3f8aed008aec4584ed4582ed3f78c10078c00084f00084ec008b08008b04008d1400911800100c00932300920c00180c002c3000385800365400487000466c004a90004a8c002a50009a0c008e0c009936008d1e004c97002e57009928008d10009504008904008afc007ef00082ec007ed00076c00060bc005eac0056a4006008004c08005200002e00 7) (.L 59 0x3462093460090068c40062080064c7006404006a040068d60068c0347ec1007ec03f76c1007eec3f8aed008aec4584ed4582ed3f78c10078c40078c00084f00084ec008b08008b04008d1400911800932300920c00180c002c30003858004870004a90004e94009a0c008e0c006008007a04009936008d1e0074f600509f009928008d10009504008904008afc007ef00082ec0074d8007ed00076c00060bc005eac006ca40056a4006008005008005200 2 52))))))))
private lemma ok_G11_L0_R2 : ckA 9 128 0 3 6 78 Q_G11_L0_R2 T_G11_L0_R2 = true := by decide +kernel


def Q_G11_L1_R1 : ℕ := 0x864176417541654187318631763157315631743164318421742164215421273126313521851175116511841164115411173116313511521107410641054107310631043105210421051187408640764075406540873086307630573056307430643085207520652084207420642054202730263035203420851075106510841074106410541017301630351034105210421007400640054007300630043005200420051004100632063304120413
def T_G11_L1_R1 : Tr := (.M 0 0 0 254 (.LM 15 0xe04000c04000a04000804001e1c001c18001e14001c1000223c002038002844002840002c53002e58002e00 1) (.M 0 0 1 247 (.LM 18 0x4a00004400003400004a9000488c00448400428000467c00407c003e7000346400326000305000284400383c00223c001e1c000e04 0) (.M 0 0 2 254 (.LM 25 0x1a0c00180c002c34002a3000425800405400140c003c2b004e84004c80004e7800529c0050980054a40054a000a20c00a34000a138009d30009918008cf4007ad80056a8006c08005608 3) (.M 0 0 3 247 (.LM 14 0x62080060080058080062bc0060bc005eb80058a80054a4005c9c00529c004e84004258002c34001a0c 2) (.M 0 0 1 253 (.M 0 0 74 85 (.LM 11 0xac0c00a40c00a20c00ad5400ab5000a54000a34000a13c00a934009f34009b28 3) (.L 59 0x3f70d5007ed40070d43f76d53876d50076d43b78e13b64d53566c90066c8006acc0070d40078e00072e0007208006e08007cdf0094f84a7af90094f44a92f50092f44978f50092f04a80f54990f1497ef10080e40095000092fc0080fc0090f0007ef00078ec0076c80064000068000076d0008aec0091140044000095270095230097280095240093200080f4007cf4007af0007eec007ee000448400428000407c003e6c003638001c18009604000c04 53 63)) (.M 0 0 1 254 (.M 0 0 2 253 (.L 46 0x4d1621009a2c0016204da02d08a02d00a02c50a42d52182d00a43052a23100a230089f4151063100180c002a30009f34004054009e2000a13c004c8000a540005a9800a40c005eb400ac0c00a20c00ad5400ab4c00a54400a34000a13800a13400a730009d300099240093000080e40060bc00182c009a20001620001018000c10007208006008000804 8 77) (.M 0 0 2 251 (.LM 48 0x4854244055243255003254003464003400004a00004a90004880245281005280294e81294c81242a8124425500425400440000428a004e84004e8000529c005298004c80004254004054002a3000180c0054a400a40c00a20c00a54000a34000a13c009f34009b1c008ef8007cdc0058a8005290004884004864002a50002840002038001c10006e08005808000804 21) (.M 0 0 0 253 (.L 37 0x21404921264900424c00262800140c00120c002427004048202249203e45003e442042491f204500180c002a30004254004248004e84005c9c005eb800428000407c003e4000428300427f0062bc004484002a50002648002444002840002240002038001c10006208000804004400 18 33) (.M 0 0 0 251 (.L 51 0x294c81294881005298004880295c99242a81005c98004c80004054002a3000303018163100302c18102d0030200016201822210b2221002220110c21111e19001e1824325511282d0f0819004864001e1000529000223c005ca4002844005eb80032540030500030440032630062bc003464002a5000284000203800282c00182c001620001018001c10000c1000180c006208000804003400 32 41) (.M 0 0 3 253 (.LM 23 0x82e80080e8009504009300009b2800992400a93400a73000ab5000ab4c00ad540095240093200091140080fc007ef0008aec0078ec0076d000ac0c007408008204006800 58) (.L 41 0x427ee10084fc0084e04272fd4274e54274e10084e84286e94382e90072e0007ee40074e40082e8009504009b28009f3400a13c00a54000a40c00120c003a2700407400870400468000488f0095240093200091140087080084fc007ef0008aec0078ec007ee00074e00076d0004a90007408008204006800004a00 56 66)))))) (.M 0 0 33 85 (.LM 11 0x62080060080058080062bc0060bc005eb80058a80054a4005c9c00529c004e84 2) (.LM 46 0x424821404921264900424c00262800140c00120c002427004048202249004044204249212a49203e4520284500180c002a30004254004050003e4400428300427f0044840044000068000076d00078ec007ef00084fc00340000870b00890c00428000407c003464003260003050002a50002a4800264800284400244400223c001e14008804000a04 18))))))))
private lemma ok_G11_L1_R1 : ckA 9 0 1 4 7 87 Q_G11_L1_R1 T_G11_L1_R1 = true := by decide +kernel


def Q_G11_L1_R2 : ℕ := 0x9641764175416541973187319631763157315631743164317521942174216421542127312631352134219511751165119411841164115411173116313511341152114211074106410541073106310431052104210511974087409640764075406540973087309630763057305630743064309520752065209420742064205420273026303520951075106510941074106410541017301630351034105210421007400640054007300630043005200420051004100632063304120413
def T_G11_L1_R2 : Tr := (.M 0 0 0 254 (.LM 14 0xe04000c04000a04000804001e1c001c18001e14001c1000223c002038002844002840002e53002e00 1) (.M 0 0 1 247 (.LM 14 0x4800004200003400004492003c8600306a004478003c6c00305000284400363c00223c001e1c000e04 0) (.M 0 0 2 254 (.LM 25 0x1a0c00180c002c34002a30004058003e5400140c003a2b004c80004a7c004c74005098004e940052a000529c00ae0c00ad5e0054a700ad5000a94800a52c0097000080dc006e08005408 3) (.M 0 0 3 247 (.LM 16 0x64080060080058080062ca005ec20056b20062bc005eb80056a40052a0005c98005098004c80004058002c34001a0c 2) (.M 0 0 2 253 (.M 0 0 0 253 (.L 72 0x1f3c451f2445003e48003c441f26491e2045002648002444003c40002240002038001c10000804009004008f22008f0c47a30d00a30c519d0d00a33851ab3900ab3855a73955a539519f0d1f404d009f0c00a73c00a73800ab4c00ab4800ad5400404c00b158004c8000b363005c9800262800b20c00140c005eb800407c003e7800ba0c00ae0c00a00400b97600ad5e009b420060bf00428300427f00b96800ad5000b54800a94800ab4400a33c00a538009b2400a31c009d0c0087080084f80092f0007cf00086e80078d0007408006008006800004200 17 31) (.M 0 0 0 251 (.L 80 0x1816210030200016200b2221181221003024002220183225110c21111e1900302c003224001e1811282d18182d1918251914250f081900323000303000182c001620001220001018001e10000c1000080400a004009f4200a73c00ab4c002a3000322800ad54004664003e5400b15800508c004a7c00223c00b363005ca0005a9400284400b20c00140c005eb8005eb400305000ba0c00ae0c00900400b97600ad5e008d220060bf00346700346300b96800ad5000b54800a94800a538009f0c009d0c008d080087080084fc007ef40086e8007acc00326000282c00182400142400180c007408006008006600003400 8 24) (.LM 92 0x5e402f50412f3041005040003040285c41185c41005c402e4c41005e60005c60004c401022992f2a612e2a612f5c55264445222445004c88005c54004448263a89223e752f46612e46552e4055224649232649263c4100464c00508c004c74005ea0005ca0005c98005098005e8c005c80004680004c74004074003e74004654002a50003a4c002648002444003c40002840002240002038002628001c1000140c000804005eb800468800447c00447800ba0c00ae0c00a00400900400b97600ad5e009b42008d220060bf00488f00488b00b96800ad5000b54800a94800a538009b28009d0c008d080084fc0094f4007ef40086e8007ad4005c8c004c78004660004054003054007408006008006a00004800 16))) (.M 0 0 2 251 (.M 0 0 21 15 (.LM 45 0x4654233e5523325500325400346700340000480000469200467c23507d00507c284c7d284a7d232a7d234055004054004200004086004c80004c7c0050980050940052a0004a7c004054003e54002a3000180c0056a400b20c00ae0c00b16600ad5e0058af00b15800ad5400ab4c00a7300099040082e000508c004680004664007008005808 21) (.LM 11 0xc04000a04000804001c18001e14001c1000223c002038002844002840002a53 1)) (.M 0 0 1 251 (.LM 50 0x4048203e4920264900404c00262800140c00120c002427003e481f2249003e441f4049202a491f3c451f284500180c002a30004054003e50003c4400428300427f00427b004200006a00007ad4004c80007ef4005c980084fc005eb8008d080062bc00340000911b0064c700306a00407c003e78003050002a50002a4800264800284400244400223c001e14006408009004000a04 18) (.M 0 0 0 253 (.L 43 0x203e4920264900404c00262800140c00120c002427003e481f22491f3c45003c441f40491e204500180c002a30004054004048004c80005c98005eb8002a50002648002444003c40002840002240002038001c100008040062bc00407c003e7800a004009b420064c700428300427f009b240092f00078d0006408006800004200 18 32) (.M 0 0 0 251 (.M 0 0 1 254 (.L 52 0x284a7d28467d00509400467c285c95232a7d005c94004a7c003e54002a3000303018163100302c18102d0030200016201822210b2221002220110c21111e19001e1823325511282d0f081900466400508c001e10005ca000223c005eb80028440062bc0032540030500030440064c7003467003463002a5000284000203800282c00182c001620001018001c10000c1000180c006408000804003400 31 40) (.M 0 0 57 254 (.L 24 0x4272d90084d80072d8427ad9397ad9007ad83d7ee53d66d93668cd007acc0094f40068cc009b28007ee4006cd000a1370084fc0084f4007ef40084e40072d8007acc00a004006600 54 66) (.LM 29 0xba0c00b20c00ae0c00b97600b16600ad5e00b96800b15800ad5400ab4c00b54800a73c00a538009f0c009d0c0086e80074e4007ee40094fc009b2800a13f00a1370087080084fc007ef4007acc00740800a004006600 3))) (.M 0 0 3 253 (.LM 26 0x88ec0086ec009f10009d0c00a73c00a538008b1300b74c00b548008a0400b96c00b96800a00400bb73009b42009f38009d34009b280087080084fc0094f4007ef4007ad400ba0c007608006a00 59) (.L 44 0x4684e5008d08008ce44675094676e94676e5008cec468eed4788ed0074e40084e80076e80088ec009f1000a73c00ab4c00ad5400b15800b363008f1000b20c00120c008b13003827003e70008a0400447c00a004009b4200488b009f38009d34009b28008f18008d080084fc0094f4007ef40084e40076e4007ad4007608006a00004800 57 70)))))))))))
private lemma ok_G11_L1_R2 : ckA 10 256 1 4 7 94 Q_G11_L1_R2 T_G11_L1_R2 = true := by decide +kernel


def Q_G11_L2_R0 : ℕ := 0x87518651874168416741854175418631763185317531653138413741463145318621762175216521284127414621632153211631153116210841074106310531062187508650874068406740854075408630763085307530653038403740463045308620762085207520652028402740462045206320532018501750165015401630153016201520085007500840074006300530062005200742074305220523
def T_G11_L2_R0 : Tr := (.M 0 0 0 254 (.LM 19 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830002e54002c5000345c00345800366b00386c003800 1) (.M 0 0 0 247 (.LM 23 0x9e0c009a0c009f38009b30009d28009928009518008c04009004007e0400911c008d14008f10008b10008904007ef8007cf00078e40082e00072e00070d80062da006200 3) (.M 0 0 1 247 (.LM 13 0x4a00003c00004a9000488c004680003c74003a6800345c004054002e54002a3c000e3e000e04 0) (.M 0 0 2 254 (.LM 24 0x160c00140c00262f00242b00384c003648004a7000486c00120c004427005294005090005288009a0c009b2c0097240093080056a40054a000650a0058ac0058a8006408005808 3) (.M 0 0 2 251 (.LM 44 0x8ae8458ce94572e9008ce8008ae4467ae94676e94588e54578e5008cf4008af0007af00088e40078e40072e00070d0005ed2005e00006000006ac3006ed40080dc008900008cec008d17008d13009518009d28009f38009e0c009a0c009b3000992800950c008d0c00670e0066ee008d14008b10007ae80076e80074e4006608008c04 58) (.M 0 0 37 239 (.L 58 0x274849273849003848002444002240002038001c30000832000804000c04001c1b002838003e5000467c00488f004e90004e702756912b50912700710056a00038002b5aa11c4a01005aa000509000486c00364800144a00140c00100c004223004884004c90004e00004e9b00569c00160c007e0400262f007ef8007cf00078e40072e00070d0005aac00384c00120c005ed2004427005cb4004a88004a70004848005c08005e00004e00004a00 18 39) (.M 0 0 1 254 (.L 45 0x253801004a00004a8800128a00120c00100c004223004884004c90004e98004e00003800006000006ac3006ed40080dc008900008d13009518009928009b30009a0c00160c00140c00262f00242b00384c003648004a70004a6c00569c005294005aac005aa400386c003668003458002c50002830000832005cb4005c08008c04000804004a00 0 37) (.LM 48 0x4a60254861253261004a6400126600120c00100c003023004860242e6100485c244a6125366124465d24345d00140c00242b003648004a6c00486800366800465c00345c002e54002a34000a36000a04000c04001c1b00283800160c00262f003e5000384c00467c004a70004a93004a8f005294005aa4005cb4004a9000488c00366000326000305c005c08004a00 24))))))))
private lemma ok_G11_L2_R0 : ckA 9 1 2 5 8 80 Q_G11_L2_R0 T_G11_L2_R0 = true := by decide +kernel


def Q_G11_L2_R1 : ℕ := 0x9751875196517651984197418741684167419541854175419531853175316531384137414631453196218621762195217521652128412741462145216321532118511751163115311621085107510841074106310531062198509750875096508650765098409740874068406740954085407540387096308630763095308530753065303840374046304530962086207620952085207520652028402740462045206320532018501750184015401630153016201520085007500840074006300530062005200742074305220523
def T_G11_L2_R1 : Tr := (.M 0 0 0 254 (.LM 19 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830002e54002c5000345c00345800386b003a70003a00 1) (.M 0 0 1 247 (.LM 19 0x56000050000040000056a80054a400509c004e98005294004c94004a8800407c003e78003c6800345c004454002e54002a3c000e3e000e04 0) (.M 0 0 2 254 (.LM 26 0x160c00140c00262f00242b00384c003648004e70004c6c00120c004827005c9c005a98005c900062b80060b400c20c00c38000c17800bd6c00b7540064c40064c0007d560066c8007c08006608 3) (.M 0 0 3 247 (.LM 15 0x74080072080068080074e00072e00070d80068c80064c4006cb80062b8005c9c004e7000384c00164e00160c 2) (.M 0 0 1 253 (.M 0 0 2 253 (.LM 42 0xb96400b338009d34009b2800952000910800770a00bf7000760000c17c007a000088f700c58000911000c40c00a92000cc0c00c20c00500000cd9400cb8c00c38000c17800c76c00bd6c00b76000af5000b138009d1400509c004e98004c94004a8400425000283800b35f008116000c3a00b56400800800b404000c04 89) (.M 0 0 2 251 (.LM 57 0x54982a62992a369900629800546c315c99315a992a4e6d2a3e6d003e6c00407c0040000062b4005c98005a98004e6c004c6c003648007a000088f700144a009110005c9c00140c00a9200062b800c40c00c20c00500000c58000c38000c17c00bf7000b95800af500064c400509c004e98004c94004a84003668003458004250002c5000283800b35f007f5a000c3a00b5640068c80062a800549c00547c007e0800680800b404000c04 38) (.M 0 0 3 253 (.L 42 0x315a993154990062b4005498316cb52a36992a3e6d003e6c00407c00400000547c007a000088f70091100062a800a920006cc4006cb400500000af500070d800509c005a98004e98004c94004a84004c6c003668003458004250002c5000364800283800b35f00144a000c3a00b5640074e000140c00740800b404000c04 38 49) (.M 0 0 3 254 (.LM 88 0x6c38364839362e39006c90006c5c004838362c910e2091362c5d244e41006c58004e40363459272e41006c68004858002e403654692a4669244e59171c4100548c004668004e58002e382a308d364c69234c69263c692a3e6127305d2734592730592734411a2c41242e39172a39172839002a38002e54002e5000345c00345800547c004c78003c68004e60003e60003e7b0062a8005c9c00407c004000006cc4006cb8006ca8006c980056000050000070d80056a80054a400509c005298004e98004c94004c8c004a8400466000305c003458002e58004250002c50002838001062000c3a0074e0004e90004e68004c6800485c003058002c4000203800100c007408000c04 14) (.L 264 0x375e45005e44003044004663004c8c0052980054a7006ebc0056a8006e44005e44005600374ebd1138bd37549d2f7a713d56712f32713754453750452f5045373a452f3a452b3801006ea8006ea0005e9c006e74007a70005670005e64005044003a44194ebd3772a93958a93738a12f7a9d2f489d3738753d50712b50713d00712f00712f50652838451d3245007abc0072b0007a9c005e90006e70005070005064003a640036440038003d50bd3d00bd3974b13d00a13d009d2f5091374e713740712b40712f32712832713d00712f50651d50652848652f50452a48452848451d38451b38452a32452f50011c4e012740011c40012f3a01003660003c6c003e7b004e8000407c004070003a64003a44003844004000003a00003800007aac005090004e8000547c004e7c005074004e70005464005064004e64005444007a00005000004e000088f70091100062a8005ea0005c9c005e90005e7400400000a920006cc4006ebc006cb8006ea0006e9c006e80004e80006e74003044007a00005600005000004e00003a0000af500072dc0070d8006cb80062b80074b00072a80058a8007aa0007a9c00569c00549c00509c004e98004c94005e90005c90005490005090004e9000488c004688004a84004484004070003a7000386c003668004864003a6400326000305c003458002e58004250002c5000484400324400283800b35f001292001266001246000c3a00b56400af5000a9200091100074e40074e00072dc0070d8006cc4007abc006ebc006cb80062b80072b0007aac006ea80062a80058a80056a8007aa0006ea0005ea00056a0007a9c005e9c005c9c00569c00549c00509c005298004e98004c94005c90005490005090004e90004c8c00488c004688004a84004484006e80005680004e8000547c004e7c00407c006e74005e74005074005e70005070004e70004070003a70003c6c00386c003668005464004e64004864003a6400386400366000326000305c003458002e58004250002c5000544400484400384400364400324400304400283800120c00740800720800b404000c04007a00005600005000004e00004000003a00 17 55))))) (.M 0 0 1 254 (.M 0 0 2 251 (.LM 48 0x546c2a4c6d2a3e6d003e6c00407c0040000056000056a80054982a6299006298315c99315a992a36992a4e6d0050000062b400509c005c98005a98004e6c004c6c00364800144a005c9c00140c0062b800c40c00c20c00c58000c38000c17c00bf7000b9580064c4003668003458002c50002830007f5a0008320068c80062a800549c00547c007e08006808000804 27) (.M 0 0 3 253 (.L 41 0x2a4c6d2a3e6d003e6c00407c0040000056000056a80054982a6299315a990062b4316cb52a369900547c00546c005000004ea20062a8005c9c006cc4006cb8006cb40070d80074e00074080072080072e00070d4006ab4005a98004e6c004c6c003668003458002c5000364800283000144a00083200140c000804 27 42) (.M 0 0 3 254 (.M 0 0 0 253 (.LM 28 0x8208008008008d07008b03009f18009d18009d1400b33c00b13800b96400b76000bf7000bd6c00c17c00c17800b36000b15c00af4c009d34009b2400a71c00931c008f0c00790e00c38000c20c009e04007800 2) (.L 55 0x59b12d00b32c00b12c59992d58952d00b33000b128598d31599d2d58af29589b29599f1900b33800b13400af2800b15f00b36000b33c009f1800991800831a008208008008008b03009d18009d1400b13800ad3300b96400b76000b958009d34009b2800952000910800770a00bf7000bd6c00760000560000c17c00c1780056a80054a4005298004c8c00108e00c38000b15c009d2c00992c00972800c20c00100c009e04 75 89)) (.M 0 0 2 253 (.M 0 0 93 127 (.L 27 0x64bb7100c97400c97064c17564c17100c98064cd8166c58160bf7500bf7400bf7000cd8800c58000c17c00c17800bd6c00b76000b138009d1400811600cd9000c58000c97400c17000bb7000c40c008008 92 100) (.LM 34 0x76000084ef009108007a000078000088f70086f3009520009110008f0c009b2800a92000a71c009d3700af5000af4c00b33800b56700b55f00bb6800b96400bf7400bf7000c17c00bf7800bd6c00b76000b138009d1400811600c58000c40c00800800b404 0)) (.L 64 0x264a5d26305d004c60004a5c264e61252c5d004c94004e60004a58004e9b004e9700509c005090285e91005e902f6e91006ebc006e90375cbd3762b9375491006ec4006ea83772c53964c53772a93958a90072c80072b03974c93974b1273261004e64005ea0005c9c006ebc006cb80072dc0070d80074c80064c40062b80074b00058a800549c005c90005490004e9000305c002e58002c500028300012920012660008320074e40074e0005eb8004e9800326000120c007408000804005000 23 38))))) (.M 0 0 39 85 (.LM 11 0x74080072080068080074e00072e00070d80068c80064c4006cb80062b8005c9c 2) (.LM 49 0x4e60274c61273261004e6400126600120c00100c003023004c60262e61004c5c264e61273661264a5d26345d00140c00242b003648004e6c004c68004a5c004e9b004e9700509c005000007a000088f7009110009520009b2800400000a13400407c003e78003c6800366800345c002e54002a3400a343000a3600a544004e98004c9400366000326000305c00a404000a04 24))))))))
private lemma ok_G11_L2_R1 : ckA 10 1 2 5 8 103 Q_G11_L2_R1 T_G11_L2_R1 = true := by decide +kernel


def Q_G11_L2_R2 : ℕ := 0xa75187517651a8419841a74187416841674185417541a5318531753165313841374146314531a62186217621a5219521752165212841274146214521632153211851175116511631153116210851075108410741063105310621a8509850a750875086507650a8409840a74087406840674085407540a63086307630a5308530753065303840374046304530a62086207620a5208520752065202840274046204520632053201850175015401630153016201520085007500840074006300530062005200742074305220523
def T_G11_L2_R2 : Tr := (.M 0 0 0 254 (.LM 18 0xe04000c04000a04000804001e1f001c1b001a1700181300283c002638002834002630002c50002a4c003258003254003867003800 1) (.M 0 0 1 247 (.LM 15 0x5400004e00003e000050aa00489e003a7e005090004884003a64003258004250002c5000283c000e3e000e04 0) (.M 0 0 2 254 (.LM 26 0x160c00140c00242f00222b003648003444004c6c004a6800120c00462700589800569400588c005cb0005aac00c00c00bf8200bf7400bb6c00b754005eb8005eb40079560060bf007808006008 3) (.M 0 0 3 247 (.LM 17 0x7008006c08006408006ee2006ada0062ca006ed4006ad00062bc005eb80068b0005cb0005898004c6c00364800164a00160c 2) (.M 0 0 1 253 (.M 0 0 2 253 (.LM 41 0xbd7000b96400b334009b3000992400931c008f0000730200bf7800720000c37c00760000c5870084ef008f0800c40c00a91c00ca0c00c00c004e0000c99600bf8200489e00c98c00bf7400c76c00bb6c00b76000af5000b134009b1000488000404c00263800b56700b55f007d12000c3a007c0800b404000c04 92) (.M 0 0 2 251 (.LM 56 0x5294295c95293495005c940052682e58952e5695294c69293c69003c68003e7b004c68003e00005cac005898005894005694004a680034440076000084ef001446008f08005cb000140c00a91c005eb800c40c00c00c004e0000c38a00bf8200489e00c37c00bf7800bd7000b95800af500062bc00488000346400325400404c002a4c00263800b55f007b5a0064c7000c3a005ca4005298005278007a0800640800b404000c04 37) (.M 0 0 3 253 (.L 40 0x2e56952e5295005cac0052942e68ad293495293c69003c68003e7b005278003e00005ca40076000084ef008f080068b80068ac00a91c006ad0004e0000489e00af50006ed4005694004880004a6800346400325400404c002a4c00344400263800b55f0070df001446000c3a00140c00700800b404000c04 37 46) (.M 0 0 3 254 (.LM 86 0x6838344639342c3900688c006858004638342a8d0e208d342a59234c41006854004c40343255262c41006864004654002c40345265294465234c55161c41005288004464004c54002c38292e89344a65224a65253a65293c5d262e59263255262e55263241192a41232c39162839162639002838002c50002c4c005278004c5c003258003254005ca4005898004a74003a64003c5c003e7b003e770068b80068b00068a4006894003e00006ad0005400004e000050aa00489e006ed4005094004a8800488000445c002e58003254002c5400404c002a4c0026380070df00105e000c3a004c8c004c64004a64004658002e54002a4000203800100c007008000c04 14) (.LM 61 0x6854345855343255006864005854343a652c4655006874004654343275343465234c55006868004c54344c69343c692c3255263255263055003254003c68003a64003e7b003e77004c60003e0000589800588c0076000084ef008f080068b000689800a91c006ad0004e0000489e00af50006ed400588c004c8c00488000346400325400404c002a4c00263800b55f0070df00128e001262000c3a006878004c68005864004c6400305400120c00700800b404000c04 21))))) (.M 0 0 1 254 (.M 0 0 2 251 (.LM 51 0x5268294a69293c69003c68003e7b003e000054000052aa005294295c95005c942e58952e5695293495294c69004c68004e00004c9e005cac005898005894005694004c68004a68003444001446005cb000140c005eb800c40c00c00c00c38a00bf8200c37c00bf7800bd7000b9580062bc003464003254002a4c002630007b5a0064c7000832005ca4005298005278007a08006408000804 26) (.M 0 0 3 253 (.L 42 0x294a69293c69003c68003e7b003e000054000052aa005294295c952e5695005cac2e68ad293495005278005268004e00004c9e005ca40058980068b80068b00068ac006ad0006ed40070df007008006c08006ada006acc0066ac005694004c68004a68003464003254002a4c00344400263000144600083200140c000804 26 41) (.M 0 0 3 254 (.M 0 0 0 253 (.LM 29 0x7e08007c08008aff0088fb009d14009b14009b1000b33800b13400b96400b76000bd7000bb6c00bf7800bf7400b36000b15c00af4c009b3000992000a718009118008d0400c17f009f3b00750600c00c009e04007400 2) (.L 55 0x59b12900b32800b12859972958932900b32c00b124598b2d599b2958af25589925599d1500b33400b13000af2400b15f00b36000b338009d14009714007f16007e08007c080088fb009b14009b1000b13400ad2f00b96400b76000b958009b3000992400931c008f0000730200bd7000bb6c0072000054000050aa00bf7800bf74005094004a8800c17f009f3b00108a00b15c009b2800972800952400c00c00100c009e04 74 89)) (.M 0 0 0 253 (.LM 32 0x7008006c08006ee2006ada006ed4006ad00068b0005898004c60262e61264a5d004a5c252c5d254859004858242a59004c94004a9000305c002e58004854002c54002a4c002630004e9b004e97004e9300126200083200120c000804004e00 2) (.M 0 0 0 251 (.M 0 0 2 253 (.LM 49 0x6854345855343255006864005854343a652c4655006874004654343275343465234c55006868004c54344c69343c692c3255263255263055004c6000589800588c0068b0006898003254006ad000588c004c8c003c68003a64003464003254002a4c002630006cd7003e7b003e7700128e001262000832006878004c68005864004c6400305400120c006c08000804003e00 21) (.LM 50 0x6854345855343255006864005854343a652c4655006874004654343275343465234c55006868004c54344c69343c692c3255263255263055004c6000589800588c0068b0006898006ad0003254006ed400588c004c8c003c68003a64003464003254002a4c0026300070df003e7b003e7700128e001262000832006878004c68005864004c6400305400120c007008000804003e00 21)) (.M 0 0 2 253 (.LM 70 0x6a54355c55353a55005c54003a542e68551d6855006854345855006a74006874005854152cb13534753434753568692c5059282e590058a000686800505c2c46a1284a8d355275345269344c6928525d29305d2c4855005260005ca400588c0068b80068b0006898004a8c004854006ad0006ab8005cb0006aa40052a000529800509400509000588c004c8c00526800346400305c002e58003254002c54002a4c002630006cd70054a70054a300128e0012620008320068a4005890005274004c68003a6800120c006c08000804005400 21) (.L 38 0x50990d00a13000a10c508931508b11508b0d00a11450a315519d1500890c009910008b10009d1400b33800b96400bd7000bf7800a33800c37c00b36000b15c00af5000a34000a13000992400a91c00931c008f0800c587009f3b007f1600770a00990c008b0c00c40c007e08009e04007600 67 80))))))) (.M 0 0 2 253 (.LM 59 0x4a5c254c5d252c5d004c5c004a5826345d26305d254859253259004c68004a64004858004e9b004e97004e93004e000076000084ef008f08004c6000126200931c00589800120c0099240068b000ca0c00c00c003e0000c99600bf82003a7e00c98c00bf7400c76c00bb6c00b76000b13400a130009b10006ad0003a64003464003258002c5000283400a543007d12006cd7000a36004c94004a9000345c00305c002e58007c08006c0800a404000a04 23) (.M 0 0 2 251 (.LM 39 0x7600004e000084ef004c9e008f08005898004c6800344400144600931c005cb000140c009924005eb800c40c00c00c003e0000c38a00bf82003a7e00c37c00bf7800bd7000b95800a1300062bc003a64003464003258002c5000283400a543007b5a0064c7000a36007a0800640800a404000a04 0) (.LM 53 0x4c5c264a5d26305d004c6000126200120c00100c002e23004a5c252c5d004a58254c5d26345d25485925325900140c00222b003444004c68004a64004858004e9b004e97004e93004e000076000084ef008f0800589800931c0068b0009924006ad0003e00003a7e00a130006ed4003a64003464003258002c5000283400a5430070df000a36004c94004a9000345c00305c002e5800700800a404000a04 23)))))))))
private lemma ok_G11_L2_R2 : ckA 11 513 2 5 8 102 Q_G11_L2_R2 T_G11_L2_R2 = true := by decide +kernel


def Q_G12_L0_R1 : ℕ := 0x873186317631563164318721862176215721562147214621732163211761741164118311731163115311431117211621231184017401640154018301630153014301072106212401230181017101510141013101873086307630573056307430643087208620762057205620472046208320732063208410741064105410831073106310531043101720162024102310840074006400540083007300630053004300072006202400230081007100610051004100310021000622062303020303
def T_G12_L0_R1 : Tr := (.M 0 0 0 254 (.LM 9 0xc04000a04001818001614001e30001e2c00243f002648002600 1) (.M 0 0 1 247 (.LM 20 0x4800004000002e0000488c00468800448400407c003e78003c74004270003a70003864002e58002c54002a5000283c001e30003218001818000c04 0) (.M 0 0 2 254 (.LM 25 0x240c00220c003e48003c44001c0c00363b004c7c004a78004c6c0052980050940056a70054a30058ac0058a800b20c00b36000b15800ad5000a94800a5200090f4005ab0007a08005a08 3) (.M 0 0 3 254 (.LM 21 0x6e00006c000078dc0076d8007ef0007eec0082ff009904008208007c080092fb00a53000a72400ab4c00a94800af5700ad5300b15c00b15800b36000b20c 0) (.M 0 0 3 247 (.LM 15 0x6a08006808005c08006acc0068cc0066c80064c0005cb00058ac0056a4006098005298004c7c003e4800240c 2) (.M 0 0 6 247 (.LM 19 0x4800004000002e0000488c00468800448400407c003e78003c74004270003a70003864002e58002c54002a5000283c001e30003218001818 0) (.M 0 0 6 127 (.LM 19 0x4800004000002e0000488c00468800448400407c003e78003c74004270003a70003864002e58002c54002a5000283c001e30003218001818 0) (.M 0 0 11 253 (.LM 17 0x8d14008b1000890c0086fc007ef00078dc008c04000a04006e0000400000407c003e78003c74003a7000386000302c001614 69) (.M 0 0 11 251 (.LM 788 0x70803814813812810070280070240914e1381481389e29009ee04f90e13836250090e000706c4822e14810e138106d0090e00090440070440090200070204810e1487a45485a45381045487a21383421480621487a0d485a0d007068007a44005a44007a20007a0c005a0c0326b5380e693d3e452d3e453d10452d10453d3e212d3e213d36212d36213d3e0d2d3e0d007a7c005a7c007a6c005a6c005a4c00701c1a86e10786e13d127d2d127d3d126d2d126d430e692d244d2d7a49383a1d007074007a48007a24005a2400861c2d127d381e75380c752d126d3d40492d40493d12493d40252d1425433a1d381e19007a80005a8000867400703c005a283d14812d1481430c75380c7538863d2d7a2938861900863c00703c007a280086180070181a86e10786e13d1481430e7538863d43203d3da229388619430e1900a2f4005a7c005a6c008668005a4400864000861c037b211a890d10890d07890d038af5517cf50788e12d107d2d106d440e692d5c452d5c2100a2f8005c44008840005c2000881c008a0c117b21087b21037b2103bf155110f903bef51f88f51b88f51188f50888f54410693810692e7c454422412e7c2144101d38101d480a0d00bf1400bef400887c00886c008844007c44007044008820007c20007020000a0c117b21087b215f8d151f8b111b8b11118b11088b115110f95f8cf5118af5088af5118ae1088ae145107d45106d3e3e452e3e453e10452e10453e3e212e3e213e36212e362105020d033e0500bf18007c7c005c7c007c6c005c6c008a44007c44008a20007c20003e045f2519118af9088af945127d3e127d3d127d2e127d01127d45126d3e126d3d126d2e126d4824454524453d24452e7c254512213d1221098c05009048008c48008a48007a48008c24008a24007c24007a245f2519488c49458c493d8c49464049461249458c253d8c253e84253e7225464025394025008c80007280008c48008c24008424091509461481391481462649428c294626294600293d00293900293800292d00294274253a4025461425007480008c4c008c28008428007228008c000014000003193a028146024d2d12294602294202293902292e4e252d4e252e40252d40252014050a4001012601008428004028004e24004024002604001404429c294e26292012294e0029273e25203e251300050a00054e0201009c4c003e24003624003e20003620003e0c0002004602813a028145027d43027538027545026d4402694e0a4d1f10251b10251f3c211b3c211b34211f3c0d1e100d2038051f38051d38051b38051a38051b32051a3205130005013201011601003c2000342000341c002614003c0c0038040032040032000016001e0e211a0e211e3a1d1a3a1d1300151e3a0d1d0e0d1c0a05190a05190a010b0a01003a1c003a18003814003214009c00000a00000b391d0c1d1d38191916151c0c15000c1506380100322c007a28003818005a00000a003e3e6d2d004d19382d3d00292d00293a0c251c16192d7801050201007c7c008c4c00382c007418003814003a0c008c00007a00007800000200059921488b19488519487b154883091b00f9518af5468af54682f54582f51b00f54f88e14588e14586e14486e13d008127407d3e007d3d007d1e3e6d1c3e6d1d3c691c3c694e064d46004d2d004d2d404943023d1c182d00182d3900293800292000293a02251d0c1d1c32191c16194302193a02191c1615131615061615190c151d380d1c320d1c180d19180d05160d190c0d05020d398c053888050318050c1605130c050f0c050a0c05090c05030c050f08054686013e78013d78012d7801436e013d6e013c6e01396e01386e01016e013c6c011938010c380100180c0018040032300032180080f40078b4003e78007074003c74003e70003c70003a70003864003e44003a3c00383000382c003e20003c1c003a18009c14009814009c0c003e0c00380c009c04003e7b003e77003e73009d34009b3000992c00972800951c008d04008b040085040083000080fc007cf0007af0007eec0078ec008ed80078d80076d800748000407c00407000404800402400260c002604006c00004000003e00003800003600003200002600008ce4008ae00088e00072dc0070dc007480007074007404007204007004006e04006e00006eea006ee6006ee20086dc007adc0078dc0078d8007ef0007eec0087000086fc0086e00086dc001e1000180c000604007200007000006e00006c00004000002e00002600008b13008b0f008d14002e58002c54002a5000264800244400224000283c00203c003830002030001e3000a228009e28009c2800142400902000122000101c003818003218001e18001818001618001418001218000e18001e1000180c00100c000e0c000c0c008c04008a04008804008604008404007404007204007004006e04003804003204001e04001804000c04000a04000804001400000c2a000c26000c22000c1e000a13009d34009b3000992c009728009f2000992000951c00bf1800911800a314009114008d14009f10008b10008d0c008b0c00890c009d08009108008d08009104008d04008b040085040087000083000086fc0080fc00a2f8008af80084f80090f4008cf4008af40088f40082f40080f4007cf4007ef0007cf0007af0007eec0078ec0084e8008ce4007ce4008ae00088e00086e00086dc007adc0078dc0072dc0070dc008ed80078d80076d8007cb80090b4007ab40078b4005cb4005c9c005a9c007480007280007080005c80005a80004e80004e7c00407c003e78007074003c74004070003e70003c70003a7000706c003e6c003c6c00386c007068003c68003a68003868003668003864003664003464002e58002c54002a50005a4c00be48004048002648003e4400244400224000863c003a3c00283c00203c003830003230002030001e3000322c00262c00182c00a228009e28009c28005a28004028002628003e2400362400242400142400a220009020003c20003420002220001220003a1c00101c008618003818003218002618001e18001818001618001418001218000e18009c14009814009014002614001614000c14001e1000be0c003c0c003a0c00380c00320c00240c00220c00180c00160c00100c000e0c000c0c000a0c008208007c08007a08005c08005a08009c04008c04008a04008804008604008404001604000c04000a04000804000604006e00006c00005a00004000003e00003800003600003200002e00002600 32) (.M 0 0 11 247 (.LM 17 0x8d14008b1000890c0086fc007ef00078dc008c04000a04006e0000400000407c003e78003c74003a7000386000302c001614 69) (.M 0 0 12 254 (.LM 5 0xa04001614000c0400182c001818 1) (.M 0 0 12 253 (.LM 5 0xa04001614000c0400182c001818 1) (.M 0 0 12 223 (.LM 18 0x4800004000002e0000488c00468800448400407c003e78003c74004270003a70003864002e58002c54002a5000283c003230001e30 0) (.M 0 0 12 127 (.LM 18 0x4800004000002e0000488c00468800448400407c003e78003c74004270003a70003864002e58002c54002a5000283c003230001e30 0) (.M 0 0 15 254 (.LM 6 0xc04000a04001818001614001e30001e2c 1) (.M 0 0 15 253 (.LM 6 0xc04000a04001818001614001e30001e2c 1) (.M 0 0 2 253 (.LM 405 0x3e300038301f3c311c3c311f1e311f06310c000d0cb20103b201033e010c3c01003e3c003c30003e0c00b2001fae3d1e1e311fb20d593e01591a0100b27c00ae7c003c3c001a001fb5651fb1651fb5611fb55d57207d1eae3d5926010d260100b47c00ae7800b24c003e400026341fb1691fb15d1eb15d583e79591a4d1fb0411fb03d1340350d400100b07c00ae7c0040341fad611fa95d1fad5154347d541a6959244d543e35543c352024351e1a3100ac7c00a87c00a868003e6800b248003c340024341fad511ead51563a7d591a7d581a7d561a7d563a79581a79561a79561a75543c691f1a69591a49203e351e3e351d3e35133e35123e350d3e0100a87800ac74003e341da959591a7d581a7d561a7d543879572079542079543875542075561e75541e7554327120004d1d3c411f22411f223d1e203d1f22351c323100180c00b230003230003e78003e74003c7400a870003c70003a7000a864003864004048003e44003e40003c40003e3c003c3c003a3c004000003e7b003e77003e7300407c00406c201c6d031c01004038001c0054ae4154ae3d2026390e260103260100400000260000ae4000ae3c00263800260c57b04157b03d58203d13063913b40d00b44c00b04000b03c5a244d58b4415a224158b43d5a223d00b44c00b44800b4440fa5591ca5510fa5515a224d59224d5a22495922495ab2455ab24158b2415ab23d58b23d56b23d59203d00a47000b24400b24000b23c00a43c1d1b591daf5110af5157ad511aad510dad511cab490fab490d1c815a1c7d562279561a69541a691f244d59064d5a064959064956b245561a455a06455906455922415822415a064159064156b23d59223d58223d5a063d59063d203e391f363913063956b23554b2351d3c351322351222351f1c35001c351f1c31001c3113240d13220d10220d0f220d1f1c0d1e3e010e3e010d1c010c1c0100240c00220c003e4c00b448003e4800b44400b24400b044003c44003e38003c34003e0c003e0000af5000ab4800b47c004c7c00b078004a7800af5700b15c00b158006098005e94003e00001c0000b56400b56000b55c00b35800b3500064c00062bc006098004c6c003e6c00363800b40c00b20c003e0c00240c001c0c001a0c00180c0066c80066c400ac6800b23400b03400ac3400bc0c00b20c00bd7400bb7000b96c00b56400b56000b36000b55c00b15c00b35800b15800af5800b35000af5000ad5000b74800ad4800ab4800a94800a5300099040068cc0066c80066c40064c00062bc006098005e9400b47c004c7c00407c00b078004a78003e7800ae7400ac74003e74003c7400aa7000a870003c70003a70004c6c00406c003e6c00ac6800a868003e68003c6800a86400386400404c003e4c00b448004048003e4800264800b44400b24400b044003e44003c4400264400244400b24000b04000ae40003e40003c40003a4000224000b23c00b03c00ae3c00ac3c00aa3c00a83c003e3c003c3c003a3c00223c00203c00b438003e3800363800263800b23400b03400ac3400a834003c34003a34003434002634002434002234001c3400b230003830003230001e30001c30001a3000bc0c00b40c00b20c00220c00200c001e0c001c0c001a0c00180c008208006808004000003e00003c00002600001e4e001e4a001e46001e42 12) (.M 0 0 2 251 (.LM 42 0x4644233c45232c45002c44002e58002e0000480000488c004678235279005278294c79294a79232279233e45003e44004000003e82004c7c004c78005298005294004a78003e44003c4400220c0056a70058ac00b40c00b56000b15c00af5400ab4c00a7240092f8005cb000528c00467c004658007c08005c08001e46 17) (.M 0 0 0 253 (.L 51 0x458409458209008b08008408008404008c04008d14008b0445a10500a10450990500a13050ab3100ab3055a73155a531509b05009b08009b0400a73400a73000ab4c00ab4800af5700b15c00b56000b40c00bc0c008208009c0400bd7400bb7000b96c00b74800ab4000a134009d3400a530009b3000992c00972800951c00a1140099040083000080fc007eec008ed80076d8008208006c00 2 69) (.L 50 0x50990500a13000a10450ab31508b0500ab30008b0455a73155a531509b05450505458409008b08008408008404009b08009b04009c04009b3a00a73400a73000ab4c00ab4800af5700b15c00b56000b40c00bc0c008208008c0400bd7400bb7000b96c00b74800ab4000a13400a53000a114008d14008b1000890c009b040099040083000086fc0080fc007ef00078dc008208006e00 65 80))))))))))))))))))))
private lemma ok_G12_L0_R1 : ckA 9 0 0 3 7 96 Q_G12_L0_R1 T_G12_L0_R1 = true := by decide +kernel


def Q_G12_L1_R0 : ℕ := 0x8741684185418731683167315831573184317431852175216521842174216421542128312731352134218511751165115411183117313511521142110831073105210421051187406840854087306830673058305730843074308520842074206420542028302730352034208510751065108410741064105410183017303510341052104210084007400830073005200420051004100732073304120413
def T_G12_L1_R0 : Tr := (.M 0 0 0 254 (.LM 15 0xe04000c04000a04000804001a1c001818001a14001810001e34001c3000243c00243800284b002a50002a00 1) (.M 0 0 0 247 (.LM 27 0x9c0c00960c009d34009b30009728009520009918009118008d0400820400880400720400890c0087080083000080fc0084f8007ef8007cec0072e00070dc006ed8006ccc0076c80066c80064b8005c00 3) (.M 0 0 1 247 (.LM 14 0x400000300000407c003e78003c74003a6800305c002e58002c4800243c003434001e34001a1c000e04 0) (.M 0 0 2 254 (.LM 26 0x160c00140c002a2c002828004054003e5000120c00382700468000447c004670004a8c00488800960c004e97004c9300972400931c008f14008af00078d00068bc00509c005098005e08005008 3) (.M 0 0 2 251 (.LM 64 0xc04000804001818001810001c3000243800284b003050184251004250213e5100427c214a7d004a7c25467d25447d2140510072040072e00070dc006ed8006ccc0066c80064b0005800003000005a000062b40074c4004a8800467c00447c004050003e5000282800140c007ce800160c0082fb008d04002a2c009918004054009b30004680009d34004a8c009c0c00960c004e97009728009520009118008cf40082f4007ad4006ac000509c004a84004280004260006008005008008204 1) (.M 0 0 1 253 (.LM 51 0x5280296c81296681006c800066803658813358810058802c5c81334a81005c80004a803664b12e0081250081255c01005c000040000064b80066b00064b00046800076cc0076c80066a4005c9400529400528c007cec006ccc0066c80064b0005cb00054a40058000040000080fb008300006cc80056a8006ca400669400407c003e78003c74003a64003230001818005608008204000c04 32) (.M 0 0 1 251 (.LM 95 0x4040203e4120224100404400222400120c00100c002023003e401f1e41003e3c1f243d003e481f9049009048488c49008c481f9521461a4900947c008c344a3c7d460a354682150094780082144a1e79410e15003c3c00821c4a267d1f40412028411f3a3d1e3a3d1e243d41021d008204008d0400952000911800952300972800960c00140c002828000e04004050001a1c001a1400468000343400160c00528c003a68003e4c003c48003a3c002a2c002a00003e7b003e770083000080fc007ef8007ce80074c40062b40054a400407c005a000040000030000056a8003e78003e74003c7400305c002e58002a5000944c00284c002c4800264800284000224000943c00243c00203c002434001e34001a14000e14005608000a04 16) (.M 0 0 3 253 (.L 28 0x25447d25427d004a8800427c25528921287d004250004200004000004a8400468000529400528c0052880054a40056a800447c004050003e5000284c002648002438001c3000282800181000140c005608000804 31 37) (.LM 297 0x6654335855335255334a55332055335241334a41294041292a41332841331041291041335221334a21292a21252221291621005280005854005254004a54006650004a50004a44004a4000522c002a200016202928812c5c55255c55254055292855252855334a51254251254051213e51255c45253845251045334a4125424125404125384121364120284129282d29142d2542212136210b2a21152021004a8000427c004a7000426c005c54005250004250004050005c44004040002a4000522800422025008121287d25007121206d2e4255335251293e51212a512020512e42452e20452e42411540412036412e1041293e292e42212122210b22212120210b062100527c00406c003e6c004240004040003840003640002a2000222000202000100c00384400140c00120c00380000384700382700407000406c0042540042440040000038002e00852e00552c00552500552100552930512530512e0045250045210045253041212841182841152841142a2d112a2d293029182829253021212821182821255c01202a011c2a01112a010026400066a4002c4c002e5b0066c80066b00064b0005cb000305c003854004250003050002a44002a40002a24005800004a00004200003000002a00002200005c94005c84005c00005a000064b80062b40066b00064b00066940076cc0076c80074c4007cec007ce80082fb008d0400911800120c00100c00952300972800960c00160c002a2c002a24004260004254004054004244004200004a84004a80004680004a70004a60004a54004a44004a00005c9400529400528c00528000526000525400522c0066a40054a400282c002a00009728009118008d04007cec007ce80076cc0076c80066c80074c40064b80062b40066b00064b0005cb00056a80066a40054a4006694005c9400529400528c005c84004a84005280004a8000468000427c004a7000407000426c00406c003e6c005260004a6000426000305c005854005254004a54004254004054003854004050003e50003050002a50002c4c00284c002648004a44004244003844002a44003840003640002a40002840002640002240002438001c3000522c002a2c00282c00222c003e28002828001628002a2400362000282000222000202000162000181000960c00160c00140c00120c00100c005608008204000804005c00005a00005800004a00004200004000003800003000002a00 21)))))))))
private lemma ok_G12_L1_R0 : ckA 9 0 1 4 8 79 Q_G12_L1_R0 T_G12_L1_R0 = true := by decide +kernel


def Q_G12_L1_R1 : ℕ := 0x9841974187416741754198319731873168316731583157319431843174318521942184217421642154212831273135213421187195118511751165119411741164115411183117313511341152114211084107410541083107310431052104210511041198409740874068406740954085407540983097308730683067305830573084307430952085207520652094208420742064205420283027303520342095108510751065109410841074106410541018301730351034108210721062105210421008400740054008300730043005200420051004100732073304120413
def T_G12_L1_R1 : Tr := (.M 0 0 0 254 (.LM 15 0xe04000c04000a04000804001e1c001c18001e14001c1000283c002638002e50002e4c00345f003668003600 1) (.M 0 0 1 247 (.LM 21 0x5800005000003e000058ac0056a80054a400509c004e98004c94005290004a90004884003e78003c74003a7000385c002e5000423c00283c001e1c000e04 0) (.M 0 0 2 254 (.LM 28 0x1a0c00180c003434003230004e68004c6400140c00462b005c9c005a98005c8c0060b8005eb40064c30062bf0066c80066c400d20c00d3a000d19800cd9000c98400c36400b33000990c0068cc008608006808 3) (.M 0 0 3 247 (.LM 16 0x7a08007808006a08007aec0078ec0076e80074dc006acc0066c80064c0006eb80060b8005c9c004e68003434001a0c 2) (.M 0 0 2 253 (.M 0 0 80 15 (.LM 1067 0x5800005000003e000058ac00589c00509c003e78003e68003c68005664004e6400340c00320c003c0419daad6dbcad19da9d6dbc9d0132790118791ea2655102652b02652702651e02651ea2311e34315102311e023119660d1a320d19020d19dc050cdc0519a2050ca2051976050c760500db7800a27800a26400766400666400566400a23000763000343000da0c00660c00dc0401a3b96d77796edb4519db450cdb456d64ed1964ed0c64ed6d02ed19dacd6da2cd19dac90cdac96da2c96d02c919daad6da2ad6d349d6d1a9d5102790cda696da2696d1a696da2356d02356da20d33020d6da20533a20500db4400bcec00a2cc00da04006604003c040032046d77455e64ed5176cd5164cd5176c95156795176655176311ebc056d76053376051976051e560500a2ec00bcc800bcac00a2ac00bc780076040064040056046d75795e64ed5164ed0164ed5ea2c95e74c95e60c95e74c151bead5f74ad5e74ad5e0cad51be795f74795e74795e0c792bbe051ebe0532a20500bee800bce800a2c800beac00be78005618003c180064046d75455f60e95e60e95174c95160c95174c15174ad5f60ad5e60ad5174795f60795e60795f56795e56792b60191e60196d74053274052b74051e740500a2e800bec000bcc000beac00bcac0060180074046d6f796d6eed6d6ee95f60e95e60e95160e90160e95ea2c15f6ec15e6ec15f5cc15e5cc15f02c15f6eb95e6eb95f6ead5e6ead5160ad0160ad5f4ead5e4ead5f6e9d5e6e9d5f6e795e6e795160790160795156790656790156795e34795f14795e6e695fca2930081930021151ca0d30a20500dae800dadc00bedc00bcdc00a2c000beb800bcb800a2ac00a26800a23400ca2800601800561800601000ca0c0060040056046d76e96d76dd5f4edd5e4edd516ec1515cc1516eb95f4eb95e4eb95f46b95e46b9516ead514ead51bc9d516e9d5fbc8d5f4e8d516e79513479516e695e4e69510269516e35510235651a29650629306e192b6e191e6e19300211651a0d306e052b6e05276e051e6e0500daec00dae800a2dc00be9c00bc9c00bc8c00ca34006e18006e04004e04003404001a043bcdb53acdb532a37930a3796676e95f5cdd515cdd015cdd5e34dd0134dd5e1add011add5e34b95e1ab95f02b9515c9d015c9d5e349d01349d5f2c9d5f249d5e249d5e1a9d011a9d5e2c8d51bc695fc65965c43551bc35374e191abc050dbc052ea20500ccec00cce800a2cc00bcc800a2c800bec000bcc000a2c000a2b800a29c00bc6800c65800be5800bc5800be4800bc4800c43400bc34004e18005c04004e043bcf993acf9930697d2edf7927df791adf790ddf793269793069793369453269453069452e69456776e95f34dd5fa2d15ea2d15198d15146b90146b95f34b95f349d51249d01249d5e2c8d5f028d51be695e14695ea2596334595f34596302595f02595ea2495f34495f02496206355e0635373419273419272c191610191abe0523a20516a20512a20500df7800a33000ceec00cee800a28c00c66800be6800a25800a24800bc28002c20004e18003418002c1800c40c00bc0c0006043a779d6fbf7951bf316778ed5f1add5f1ab95e1ab95f1a9d5e1a9d061a9d5f148d5e148d51148d01148d5e068d51068d01068d5f1a695e1a69061a696314695f14695114690114695f14595e14595114590614590114590610595e06595106590106595f14495e14495114490114495e06495106490106495ebe3551be355fc62951c6295ea2295e06291634210dbe190abe191a10190a08190a021162a20d5ea20d03d4050dbe056aa8050aa20503a20500df7c00d55000bf3000cef000beb800be9c00a28c00be6800a25800a24800be3400c62800be2800a22800342000a20c0014040ddf950ddf892edf7d27df7d1adf7d0ddf7d6fc57d6fbd7d6fc5796aa15123a14516a14512a1450aa14503a1455fb33167aaf15fb2d15f068d5e068d631a69081a696314595f06595e06595f06495e06495fc63551c63508c6355fc62951c629631a29011a295f06295e06290dc6195ed40d51be0d0dc60503be056abc0500df9400df8800d57800bf6400d54000aaf000be8c00a08c004e7c00be5800a05800a04800c63400be2800a02800be0c00a00c51bfb53b19b56fc7950dc7951adf8d0ddf8d0ddf896fc7896fcb7d6dcb7d6fc77d6dc77d65c77d6abf7923bf7916bf790abf7903bf795fc7656ec7456dc74565c74565bf4562bf456abf4123bf4116bf410abf4103bf4151a9415504f15e02ed5f02e95e02e95f02dd5e02dd5f068d27347d5f06595ebe4950be495f06493b32315f06291a10190a10193708190a10115fd40d5fc60d51c60d55a0096dc60554aa056da2055ea2053a080537080500c76400c54400bd4400a94400a340003e68007664003c6400346400326000305c002e4c002638003420001420001018006e10001c10000c1000c60c00a204007604007404006e04000c0400080400df8c00dd8c00db8c00cb8c00d57c00cb7c00c77c00c57c00c60400be0400bc0400aa0400cf5400ab5000ab4000a94055c14154c14100c14060bb4100c15400c174631bbd5f1bbd6fc58d6fbd7d6fc57960cb7563c5655fc56500df8800cb7400c56400c63400be3400a2345ec5bd01cbb551bdb55fc5a95ec5a954ada96dd1996fd5956acf950acf9503cf9551bd956dc58d6fd5896acf8903cf8951bd896dbd7d65bd7d62bd7d6dc57965c57960cb7565c57565c37560a17563c56562bb655f99656ad15960bd415fbd415fbd315ea13151a1316604ed5f08e95e08e95108e96d18dd5f08dd5e08dd5108dd3466c93a6ec13466c13466b93a6ead3a6e793a5679374e69061069630659272c496306355f0635510635371a316706296506296306291a142116142163be193708193a76113776116dd40d67d40d63d20d51be0d335c0d2e460d1a140d19140d66c20963be05001a20001a18001a0c00aa0400a204001a0400180400080400bf7800bd4400bd4000bcec00bee800bce800bedc00bcdc00be4800bc4800de34006e3400343400dc3000da30003230003c2800342800322800be1800bc1800be1000bc1000be0c00340c00320c00be0400bc0400bd7e00c57c00d57800c57800c57400c544005678004e7800de68004e6800dc6400da64004c64004e58004e3400cf9400db8800cf8800cb8800cb840060ac00de9c005c9c005a98005c8c006078005c34005c0c00ca0400cf9700d19c00d198006ec000deb8006eb8006cb4006eac006e9c006e78006e68006e3400dba800d5a000d59c00d38c0074dc0072d800b2d00098d00068cc0076c80066c80074c00064c0006eb80066b80060b80074ac006e9c00569c005c8c004e8c004658004628002c2800242800d40c00d20c00ce0c00ca0c00c60c00c40c00660c005c0c00460c00340c002c0c00240c001a0c00140c00060400dba80076e80076e40076dc00dc6400da6400da3400dc3000da3000ce2800761000de0c00dc0c00da0c00d20c00ddb400dbb000d9ac00dfa800dba800dba000d5a000d3a000d59c00d19c00d19800cf9800db9400cf9400cd9000df8c00dd8c00db8c00d38c00cb8c00db8800cf8800cb8800c78800d78400cd8400cb8400c98400cb8000df7c00db7c00d57c00cb7c00c77c00c57c00db7800cb7800c57800c17800bf7800c57400c37400c17400bf6400bb6400d15800cf5400c15400c15000ad5000ab5000dd4400db4400cb4400c74400c54400bf4400bd4400a94400bf4000bd4000bb4000ab4000a94000a34000b33000a33000a13000a11800ccec00bcec00a2ec0078ec00bee800bce800a2e80076e80076e400bedc00bcdc00a2dc0076dc0074dc0072d800b2d00098d00076cc0068cc0076c80074c80068c80066c80074c0006ec00068c00066c00064c000deb8006eb80068b80066b80060b8006cb40074ac006eac0060ac0058ac00de9c006e9c005c9c00589c00569c00509c005a98005c8c004e8c004e7c007478006e78006078005678004e78003e7800de68006e68005c68004e68003e68003c6800dc6400da64004e64004c64003c6400346400326000305c00c658004e58004658003458002e4c00be4800bc48003448002c4800263800de3400da34006e34005c34004e3400343400dc3000da30003430003230001a3000ce2800ca2800c628004628003c28003428003228002c28002428001a2800c620002c20001a2000142000c61800be1800bc18006e18001a1800141800101800be1000bc1000a210007610007410006e10001c10001410001010000c1000de0c00dc0c00da0c00d40c00d20c00460c00320c002c0c00240c001a0c00180c00140c00cc0800c20800a008008c0800780800760800680800dc0400da0400ca0400c60400be0400bc0400aa0400a80400a204000c04000804000604005800005000003e00 0) (.LM 11 0x8200008000007e000093040091000092fc009724009520009d2c009d2800a13b 0)) (.M 0 0 2 251 (.M 0 0 25 15 (.LM 45 0x56642b4c652b3c65003c64003e78003e000058000058ac0056982b6099006098305c99305a992b32992b4e65004e64005000004ea2005c9c005c980060b80060b4005a98004e64004c6400323000180c0064c30066c800d40c00d20c00d5a000d3a000d19c00cf9400cb8800c56800b534009b10006acc0060ac00569c005678008808006a08 25) (.LM 11 0xc04000a04000804001c18001e14001c1000283c002638002e50002e4c00325f 1)) (.M 0 0 1 251 (.M 0 0 3 254 (.LM 72 0x303c184c3d184a3d004c3c004a3c26423d25203d004c84004a40261e85254c4126283d004c50004c40102299262a51262a45004c54264e55273255264851263041252e3d00423c004884004e64004c60004a5c004850004e9b004e97004e9300509c005000008200009304005c9c009724006eb8009d2c0074dc00a5380076e8003e0000a94b00ab50007aec004e98004c94004c90003e78003c74003a70004a6000326000385c00305c003254002e50002a50002a44003040002240002e3c00283c00203c002a24001e1400120c007a0800aa04000a04 15) (.LM 114 0x8a00458401457c01008b08008af8007c58008400459d094536f93e92594946593e0059424601009d0800928c008a6c004600002c00239d25239d094e9709002c8d45706d163601009708009c8c00706c0036584b81094e5c8d38346d1b50590097000092f8009cb80070680050582e85394e95094b93014b91014980f94e6eb945006d386e69385069374e69284e59283459458201006eb8006e9c005c8c004e8c004e58004658002c2800140c00180c003230004e64009d2800972000952000930000910000509c005068008000007c00005000008200009304005c9c009724006eb8009d2c009d240074dc00a5380076e8003e0000360000a94b00ab50009d14009508008b040085000080f8007aec008ae0009cdc0070dc0084b80070a0003e78003c74003a70007c6c00506c004e6800366800346400326000385c00305c003458002e5000283c001e14007a0800aa04000a04 0)) (.M 0 0 1 254 (.M 0 0 3 253 (.L 37 0x2b4c652b3c65003c64003e78003e000058000058ac0056982b6099305a990060b4306eb52b3299005678005664005000004ea20060ac005c9c006ec0006eb8006eb40074dc0076e8007aec005a98004e64004c6400326000305c002e4c002638003230001c1000180c007a08000804 25 43) (.M 0 0 3 254 (.M 0 0 71 51 (.L 32 0x62bf3500c53400bf344dc7895fbd3500c73400bd34638f355f8f355e8f3563a31d5fa31d5ea31d00bd44009b1c00b53700c57c00c57800c56800cb8800cf9700d19c00d3a000c78800c77c00bf7800c74400bf4400a31c00d20c008e0800a204 77 98) (.LM 20 0x8200008000007e000093040091000092fc009724009520009d2c009d2800a13b00bb4000c37400c98400cd9300d19800d3a000a11c00d20c008e08 0)) (.M 0 0 0 253 (.L 43 0x54a31d54a11d00a94400a94054c14100c14060bb4100c17460cb7500cb7465c57565c37560bd4100cb8400c57400c37400bd4000bb4000a11c00a31c00bd4400c57800cb8800cf9700d19c00d5a000cb8000c17800bd7400bb7000b96c00b75c00c15000a13c009f38009d2800af2000952000910000d40c008e0800a204008000 71 84) (.M 0 0 0 251 (.LM 57 0x6e5c37385d37265d006e70006e4c372e7137305d375c4d006e60005c4c373a612e464d006e7400464c373075373261234e4d006e64004e4c374e65373c652e2e4d272e4d272c4d004e58005c9c005c8c006eb8006e9c0074dc002e4c0076e8003c64003a6000385c003c77003c73007aec005c8c004e8c006e78003e78004e64003260005c5c004e5c00305c004658002e4c002c4c002638002c28001c1000140c007a08000804003e00 23) (.L 46 0x60bb4100c17400c14060cb7560a94100cb7400a94065c57565c37560bd41548f4154a31d00cb8400c57400c37400bd4000bb4000a11c00a31c00bd4400c57800cb8800cf9700d19c00a94400d5a000cb8000c17800bd7400bb7000b96c00b76000c15000a94c00a74800a13c00a538009f38009d2c00b12400972400930400d40c008e0800a204008200 80 96))))) (.M 0 0 3 253 (.L 42 0x305a993056990060b4005698306eb52b32992b3c65003c64005678003e78003e000060ac008200009304006ec0006eb400b1240074dc00b7600076e800500000bd6f00bf78007aec00509c005a98004e98004c94004a90004880004c6400326000305c002e4c004038002638003230001c1800180c007a0800be04000c04 38 48) (.M 0 0 3 254 (.LM 295 0x6e18374619372a19372819371219370819374611006e8c006e54006e50006e2437268d372655372651371051372625006e4c006e20372e4d371621006e5c006e2c00461037385d37104d37382d374e21230c11006e9c006e70001620004618004610374c9d06108d04108d373071372e7137305d37304d37302d234e213730210b2e21006e98006e60004e20002e20374499373a613734212728211728210b2821006e88006e74006e68006e5400464c006e24002820001218375689373275373075373271372e7137326937326137325d3756552b4455234e4d37324d37182d3756252b44252b2a25273421373221230c21140c21232819092819005688006e64005654004e4c006e30003420002a180028182b4c892b2a89373c75373c71374c65373c651c3a65374c611d3861374c5d2b3c551e3255272a51232a51272e4d192e4d272a4d371c4d231c4d232a39232839152839152639142639150c39374c31373c311e3231374c2d1c2e2d142e2d2b3c251e3225272e211a2e21192e211826211726211a1221370c21230c21140c21232819152819092819151e19141e19141c19090219090e0500121c000e04001e1c001e1800283c002838003054002e5000304c002e4c003c74003c70003a70003c64003a6000386000385c003424003c77003c73005678003e78004e68005654004e54003e000060ac005c9c008200009304006ec0006eb8006eac006e9c006e98006e78006e6800b1240074dc003e0000b7600076e800282400262400820000500000bd6f00bf7800b76000b124009304007aec0076e80074dc006ec0006eb8006eac0060ac006e9c005c9c00509c005698004e98004c94004a90006e8c004e8c005688004c88004880006e78005678003e78006e74003c74006e70003c70003a70006e68004e68004c64003c64003a64003864003464004c60003a60003860003260004e5c004c5c00385c00345c00325c00305c004654004454003254003054004650002e50002a50006e4c00464c00304c002e4c002a4c00284c002a3c00283c006e38004038002a38002838002638004c30003230004c2c00302c002e2c00282c00182c004424003224002a24002824002624006e20004620002820002620001620001220001e1c00121c006e18001e18001c18001218001018006e10001010000c1000180c00120c007a0800be04000e04000c04000804008200005000003e00 6) (.LM 71 0x6e5c37385d37265d006e70006e4c372e7137305d375c4d006e60005c4c373a612e464d006e7400464c373075373261234e4d006e64004e4c374e65373c652e2e4d272e4d272c4d002e4c003c64003a6000385c003c77003c73003e78004e58003e00005c9c005c8c008200009304006eb8006e9c00b1240074dc00b7600076e800500000bd6f00bf78007aec00509c004e98004c94004a90005c8c004e8c004880006e78004e64003260005c5c004e5c00305c004658002e4c002c4c004038002638002c28001c1800140c007a0800be04000c04 23)))))))))))
private lemma ok_G12_L1_R1 : ckA 10 0 1 4 8 112 Q_G12_L1_R1 T_G12_L1_R1 = true := by decide +kernel


def Q_G12_L0_R2 : ℕ := 0x9631763156316431972187219621762157215621472146219321732163217411641154119311731163115311431117211621241123119401740164015401930183016301530143010721062124012301410131019730873096307630573056307430643097208720962076205720562047204620732063209410741064105410931073106310531043101720241023109400740064005400930073006300530043000720062024002300710061005100410031000622062303020303
def T_G12_L0_R2 : Tr := (.M 0 0 0 254 (.LM 8 0xa04000804001414001210001a28001a24002237002200 1) (.M 0 0 1 247 (.LM 13 0x4200003a00002a00003c86003276002456003c6400325c002434001a28002e14001414000a04 0) (.M 0 0 2 254 (.LM 25 0x200c001e0c00384000363c00180c00303300467000446c004660004a8c004888004e97004c9300509c00509800ae0c00ad5e0052a300ad5000a94800a53c009f14008ae0007008005208 3) (.M 0 0 3 254 (.LM 21 0x6a00006800006ed4006cd00074dc0074d80078eb0092f0007808007208008ce7009f2400a11800a74000a53c00ab4f00a94b00ad5400ad5000af5b00ae0c 0) (.M 0 0 3 247 (.LM 17 0x66080062080056080064ce0060c60054ae0064c00060bc005eb40054a000509c004e94005a8c004a8c00467000384000200c 2) (.M 0 0 5 247 (.LM 12 0x4200003a00002a00003c86003276002456003c6400325c002434001a28002e14001414 0) (.M 0 0 5 127 (.LM 12 0x4200003a00002a00003c86003276002456003c6400325c002434001a28002e14001414 0) (.M 0 0 9 253 (.LM 12 0x7f0a007ee80074dc006ed4008404000804006a00003a00003276003258002c24001210 66) (.M 0 0 9 247 (.LM 12 0x7f0a007ee80074dc006ed4008404000804006a00003a00003276003258002c24001210 66) (.M 0 0 10 254 (.LM 5 0x804001210000a04001424001414 1) (.M 0 0 10 253 (.LM 5 0x804001210000a04001424001414 1) (.M 0 0 10 223 (.LM 11 0x4200003a00002a00003c86003276002456003c6400325c002434002e28001a28 0) (.M 0 0 10 127 (.LM 11 0x4200003a00002a00003c86003276002456003c6400325c002434002e28001a28 0) (.M 0 0 13 254 (.LM 6 0xa04000804001414001210001a28001a24 1) (.M 0 0 13 253 (.LM 6 0xa04000804001414001210001a28001a24 1) (.M 0 0 2 251 (.LM 44 0x403c20363d20283d00283c002a53002a0000420000408600406c204a6d004a6c25466d25446d201e6d20383d00383c003a0000387600467000466c004a8c004a88004e9700509c00446c00383c00363c001e0c0054a000b20c00b1660056ab00b15800ad5400ab4c00a74000a118008ce4004a80004070004050007208005608001a3e 15) (.M 0 0 0 253 (.LM 308 0x1c140e36151b34150e34150036140034141b2e151b1e151a0c1500365c003418001e141b125d1b085d0514390e36291a36190f38151b14151b121100362800362400361800381405146d04126d1b145d1b16291b16251b0e191a0a191c2e151b0e151b0e1100385c00362c00361c003414001414000a041c125d1c085d05143d1b382d0f38291b381d1c14151c1211052e0500382c00382800382400381c002e14002e10002e040514710710710510711c145d1a36391c182d1c32291b32291c18291c18251c18211a36191708151c181117121117120500383c00363c00363800383000382c00362c00381c00361c00361800467000446c005a8c005888005eb4005cb00060bc0060b80062c3006208003228002e24001810007a081912291c32251b32251732250c2c110c12113d82094178090082f4007a08007cf7001828001628003224001824001624001424002e10002c10001210007c0400080400840400830a0082f0419cf1009cf04e92f1009d244ea72500a7244ea72553a125539f254e94f11c325d1b325d1c30311c1e2d192e290f1a290e1a290c06290c06251c1e1d1b1c191a1a150f1a150e1a150094f40094f000a12800a12400a74000a73c00ab4f00ad5400b15800140c00120c00120400080400b363005a8c004660003860003030002c30002e28002c24002e14002c1000b20c00180c00160c00140c00120c008404007c040094f400386c00366800386400366400325c00325800383c00363800343400ba0c00780800960400b976008f2e003a73003a6f003a6b003a6700b96c00b76800b15800ad5400ad5000ab5000a94800a74000b53c00a73c00a53c00a73800a128009d2800a124009f24009d2400952400932000911c008f0c009d040094f40082f40094f00092f00082f00078ec0076e80074d80086d0006cd00060bc0060b8005eb4005cb0005a8c00588800467000446c00386c00366800386400366400466000386000385c00365c00325c00325800383c00363c003638003438003434001e34001c34003830003030002c3000362c001e2c00182c003228002e28001e28001c28001a28001828001628002e24002c2400182400162400142400182000361c001e1c00101c003418001c18000e18002e14001e14001c14001a14001414001014000e14000c14002c10001810001210000e10000a1000ba0c00b20c001e0c00180c00160c00140c00120c007a08007808006208009604008404007c04001204000a04000804006800003a00001a3e001a3a 5) (.M 0 0 0 251 (.L 109 0x2d1a25005a34005a242d24352d4625005a480046242d1a492d1c35233025005a380030242d2639183825005a4c0038242d1c4d2d1e391c1825005a3c00363c00383000467000446c004660005a8c005888005eb4005cb00060bc0060b80062c3006208007a083d82094178090082f0419cf1009cf04e92f1009d244ea72500a72453a125539f254e94f12d283d231a251c1a250082f4007cf7007c040094f40094f000960400952e00a12800a12400a74000a73c00ab4f00ad5400b15800b363004660003030001a2400121000b20c00180c00080400283c00263800243400ba0c00780800840400b976007f0a002a53002a4f002a4b00b96c00b76800b53c00a738009d28009f24009d040083000080fc0094f00092f00078ec007ee80076e80074dc006ed4003860005a50001e38004634003834001c34001824001e0c007808006a00002a00 9 45) (.LM 619 0x2424095c490958492e60252c60252e4e252c4e252e08252c08252e60112c60112e4e112c4e110060b80060b0005c9c00589c004e98004c4c3026b9301eb10902b10402b12e269d2c1e9d27604d26604d00604c004e4c00603c004e3c00580430124d27124d30083d27083d2760252760112c1e05006024006010004e10001e040412c1304e252712110f4005004e240040042732252096050f9605009680004e6400963c4b5a814b38814b08814b5a71275e654b5a3d4b083d0096b4005e64004e64004e24004e10004010001e104b38b54b02b52f4a652f40652f12652712652512652012654ba23d275e25255e25205e25275e11205e11204a110f4a110fa205205a050f5a05009670004a6400406400a23c005e24005e10004a10005a040412bd010ab54ba2714b0871255a65205a65013c3d51123d2f4a252f40252f26252d14152512112012110f121100a270005a64005a28004a24004024002624001e24005a14004a10004010003810004004003c04010a81010a795118714b18712d12654ba2312d1229255a25205a25135a250f5a25203c151e0c152d0815255a11205a111c5a110f5a111c461100a230009630005a24003c18005a100046100412b55120714ba2315120312d46251e3e1923121100a240004624003e18193495253c692e58495112412330251f0e19233011181211004a78005c48005848003024002024003e1c0030102546792d4665041261305e4d305a4d2f5a4d2e1c492c1c492e58392d38252338251838251038251f401d1c1211006098004678004a6400466400604c005e4c005a4c005838003c3800382400401c4b02b52c4c9d2c5c99304e992f5a952f5a810514810710810510812330792530692d38652530652330652e584d26484d2f404d301e4d2f1e4d2d1e4d2e2649510641305a3d2f5a3d274a3d1e1c3d51063d4b063d2e58391e3e392c1e392018291c18252f08252d08252018211e3e192f60112d60111c18112d6005002624005e4c005c4c004c4c00263c00200c001e0c003e4c00384c003e4800384000603c005e3c005a3c00583c004e3c004a3c00403c003c3c00363c003e3800403000383000401c003e1c003e18004a8000487c00467000446c004a6000466000484c004a3c005a94005890005a8c005888005a80005a7000584c005a3c00583c005838005eb4005cb0005e94005e800060bc0060b80060b40060b000609c0060240060100060040062c3006208007a083d82094178090082f0419cf1009cf04e92f1009d244ea72518181100a7240018104ea72553a125539f254e94f14b02b51934812540792338791e4071511271203c691e34612d404d1c404d2c3e4930403d2f403d2d403d27403d25403d010a3d2e3e392c3e392030311c30314b08315106312332251c3225181825180625201e1d1f1c190f1415182e110c2e110f12110c12114ba20d09140d007a080094f40094f000a12800a12400a23000a22400a20c00a20400a14600a74000a73c00ab4f00ad5400140c00b1580094f40082f4004064002e30002e28002e1000140c007a0800b363007cf700609c005e94004e94005a8c004a8c006080005e80004e80005a70004070004a60004660004060003c6000386000346000326000325c003030001e28001828003224002024001e2400182400142400121000b20c00a20c00960c00300c00200c00180c00140c007c04006004005a0400580400080400a32c0094f40096b400407c004078003e78003c68003c6400404c003e4800403c003e3800961000ba0c00960c00780800a20400960400840400b976008f2e007f0a00428300427f00427b00b96c00b76800b15800ad5400ad5000ab5000a94800a74000b53c00a73c00a53c00a738009d34009b3000a32c00a128009d2800a124009f24009d2400952400932000991c00911c008f10009d040083000080fc0094f40082f40094f00092f00082f00078ec007ee80076e80074dc0088d4006ed40060bc0060b80096b40060b4005eb40060b0005cb000609c005e9c005c9c00589c005c98005898004e98005e94005a94004e94005890004c90005a8c004a8c005888006080005e80005a80004e80004a80005c7c00587c00487c00407c004a78004678004078003e78005a70004670004070003c7000446c004068003c68004664004064003c64003864003464004a60004660004060003c6000386000346000326000325c00305c005c4c005a4c00584c004c4c00484c00404c003e4c00384c005848003e4800264800384000583c003c3c00363c00263c003c38002438001e3800a230004030003830003030002e30002030002e28001e2800182800a224006024005e24005c24005a24005824003024002624002424002024001e24001824001424001820003e1c001e1c00101c003c18001c18000e18001e14001414001014000c14009610006010005e10005c10005a10005810001e10001810001210000a1000ba0c00b20c00300c001e0c00180c00140c007a0800780800620800a204009604008404007c04001204000a04000804006a00004200001a42001a3e001a3a 9)))))))))))))))))))
private lemma ok_G12_L0_R2 : ckA 10 256 0 3 7 94 Q_G12_L0_R2 T_G12_L0_R2 = true := by decide +kernel


def Q_G12_L1_R2 : ℕ := 0xa741874167417541a8319831a731873168316731583157319431843174318521a421942184217421642154212831273135213421a511851175116511a41194117411641154111831173135113411521142110841074108310731052104210511a8409840a74087406840674085407540a8309830a7308730683067305830573084307430a520852075206520a42084207420642054202830273035203420a510851075106510a4108410741064105410183017303510341082107210621052104210321008400740054008300730043005200420051004100732073304120413
def T_G12_L1_R2 : Tr := (.M 0 0 0 254 (.LM 14 0xe04000c04000a0400080400201c001e18002014001e10002a4000283c003054003050003863003800 1) (.M 0 0 1 247 (.LM 14 0x5a000052000040000054b6004aa6003a82005494004a88003a60003054004440002a4000201c000e04 0) (.M 0 0 2 254 (.LM 28 0x1a0c00180c00363400343000506c004e6800140c00482b005ea0005c9c005e900062bc0060b80066c70064c30068cc0068c800d20c00d1a6006ad300d19800cd9000c98400c36000b12c00970c008608006a08 3) (.M 0 0 3 247 (.LM 18 0x7e08007a08006e08007cfe0078f6006cde007cf00078ec0076e4006cd00068cc0066c40072bc0062bc005ea000506c003634001a0c 2) (.M 0 0 2 253 (.M 0 0 0 253 (.LM 289 0x3240194e41274c41194c41004e40004c40274441273441262241004e88004c44003440272889271e89102a65194e55264e452620451a5041272a4127283d004e54004e50004e44005040004c40002a40002010102a9d0f289d272a89272c55272c512724451a5041284441282a4127244127243d104411005088004e58005054004e4800444000443c004410282889275059284a55274a55275049221e4122283d221011005058004a54005050004450005048004420282a89264e65283459252855284a51274a51224a51283449264e45273245282a41262a411a2a41192a41224a21005068004e64003464003260005054004c54003454003254002c54004a50003050002c50002a5000443c00283c004a20001018002010001e10001010000c0400080400aa0400a95600a93c54c13d00c13c60b93d00c17060cb7100cb7000505060cb7165c57165c37160bb3d1226a11026a1284a89274a89282e59254455282e55282e51282e4d00bb3c00c57400c57000cb8800cb84004e68004e6400505c004e58004e4800cf9700d19c005ea0005c9c000c0400d5a00072bc0070b8002820001e18001e1000d7ab0076e40074e00072bc005e9000509000485c00445400425000444000423c002e2800d60c00140c00aa040008040078ec0078e800509c004e98005094004e94004a88004a84005068004e6400de0c00d20c00be0400ddbe00d1a600b57e007af30052a300529f00529b00529700ddb400dbb000d5a000d19c00d19800cf9800cd9000cb8800d98400cb8400c98400cb8000c57400c17400c57000c37000c17000bb7000b96c00b76800b55800c15000bb3c00b93c00a93c009f38009d34009b2400ad1c00931c009f14008f040078ec0078e80076e40074e00072bc0070b8005ea0005c9c00509c004e98005094004e94005e90005090005088004e88004a88004a84005068004e68004e64004c6400346400326000505c00485c004e58003458002e58004a54004454003454003254002e54002c54004450004250003050002e50002c50002a50002e4c004e48003448002648004c44003244002444004440003440003240002a4000264000244000224000423c00283c00243c00203c002e28004420002820001e18001018001e1000101000de0c00d60c00d20c00140c008a08007a0800be0400aa04000c04000804008200005200 16) (.M 0 0 0 251 (.LM 90 0x7260393a61392861007274007250393075393261395e51007264005e50393c652f4851007278004850393279393465245051007268005050395069393e692f3051283051282e51003e68003c64003464003a6000326000305000283c001e1000080400be0400bb7e00c57400cb8800505c00cf9700d19c005ea0005e9000d5a00072bc0072a000d7ab0076e4005e9000509000485c002e2800d60c00140c0078ec003a6000de0c00d20c00aa0400ddbe00d1a600a556007af300407f00407b00407700ddb400dbb000d19800cd9000d98400c98400c37000bb3c00b93c009f3800a534009d34009b28009520009f1400910000727c005068005e60005060002e50008a08007a08008000004000 24) (.LM 861 0x3a200874750870750832750870650856650822653a78213878211178213a66213866212b66211166211956213a0c21380c212b0c21110c213a08212b08211908213a78193878193a66193866192b66193a08192b08193a78113a66111956113a02113a3c050078e80078e00074cc0070cc0066ac007844006644007820007818002218007810006610005610003c04040cf13c3ce9063ce93c34e13a3ccd3834cd333cad063cad043cad337879040c793378453c3c45063c453c66213c0c213808211e78193c66192b3c19113c193808191e08191e78112b7011197011330c111e78051e76050078780066780078680066680066200066180070100076043c28793328793c1e69331e693378513c1e4533783d337621331e193834113b62053b580500785000783c00663c0076200066180066100034100062040058040f28f13c665133283d3b62213a3c212b3c21113c213376191e76191e10193376111e76111a58111e10113172052c72051e72053158053108052c0805006650006220003c20007618007610006210005810007204006204005804003c04040ced010ee5010ec5010eb1010e79334a513172211e7221334a213b0c21380c21310c2131721d2c721d1e721d39201d3b62193b58193b3e19383419310c112c0c111a0c1100669400724000722000721c00621c00581c006218005818003e18003418006210005810337695392a41395e21390c21390c1d310c1d2c0c1d3172192c72191f72191e72191a72193158192c1e191f1e191a1e193172112c72111e72111a721100769400669400725400665000663c00583c003e3c00343c005e20007218007210040ce53b62953b58953b28953328953128952c28953944553376513176512c765133763d2c763d1f763d2c623d1f623d1a623d2f4821395019393619311e1900629400589400728800765000763c00623c0048200050180036180f28ed3172952c7295394a89392a893b62513b58513b3c51392a4131283d2c283d1f283d1a283d1f1c3d1f62393950212f50212450213b3c21313c212f3c212b3c213934213128211e28211a2821240621281e191b1e19281019007294007254006250005850003e50003c5000345000724000623c00583c00503c00363c00623800502000100c0e28c53928953928553172512c72511f72511e72511a72513354451e5445391e4131723d2c723d28723d1f723d1b723d1a723d285e3d1b5e3d282e21282e19171019081a0d007288007250005444003c4400723c005e3c002e20001a20002e180f28e53942890712793a707506105d395e513356452a56451e56453324452f283d3936212f36212836212436211736210d36211b10190066ac007284007478007474007074005e50006648005644003c240036201254cd254cc53354ad315499395e853c76793a76793c72793b72793a76753b3c753a32753832753a70652f48512a56492b24452f483d24283d1e3e251b28210066a80062a8005e8400787800767800727800706800706400485000365000564800544800483c003e242154bd2144bd335ea9315ea9395e950f28912f4a892f28853c34793b34793934790f286d3c72693b72693872693872653934653950512f50512450511b50512b58492a5849242e3d28283d1f58252c2c25005ea8006294005e94005e84007268005464005858005050005848002e3c3864cd3874c93b72c53b72b1254cb11226b13158a92f50a92f48a92a58a10f28a10f26a12c54993148993950953148952f48952a4c912f48893978852f48853b727d3b587d3a70793b58793958793158792f58792a56793b587538567539506d242e6d06106d3c72693b72693362693b58693958693358693158693950693a70653a56653856652a56653950650420652c34592c2e592f4a51284a51282e51242e513b1e51391e512c2e4d282e4d2c34492a22492a56452b32451e3245192a413b783d39783d24443d17443d1a283d17283d1b103d2c34251f14252f4a21284a212414211b14211714213c08213b08213a08213908213808211744193c08193b08193a08193908193808193b78113978113b7805397805001a0c003634003434003e28003628003c24003424003c1000341000587c00507c00567800567400506c005868004e6800566400585c00505c005648000e040062b00060ac005ea0005c9c006290005e9000627c005e6c00201c0020100072c40070c00072bc0070b80072b00070ac0072a000589400727c00707800726c00706800445c00445400444000443c00283800343400441800100c0076e40074e00078cc0076c40066c40072bc0062bc0076b00066b00072a00058a0006290005e90005490005090004c90004a90004a88007868005868003668005664003c6400346400326000485c003254004a50003650003450003050002e50002a5000283c004828002e28004a20001a20001420001018007810007610007410007210007010001e10001010000c1000480c001a0c00140c00120c00100c007804007604007404007204000c040008040078ec0078e80078e40078e00058ac0058a80056a800549800549400788400587800587400567400785000783c00782000781800781000de0c00d20c00be0400aa0400ddbe00d1a600b57e00a556007af3005ab3005aaf005aab00ddb400dbb000d19800cd9000d98400c98400c37000b96c00b76800b55c00b93c009f3800a534009d34009b2800af20009520009f140091080078ec0078e80076e80078e40076e40078e00074e00072e00078cc0076cc0074cc0070cc0074c80070c80066c80076c40072c40066c40070c00072bc0066bc0062bc0070b80076b00072b00066b00062b0005eb00074ac0070ac0060ac0058ac0062a8005ea80058a80056a80072a0005ea00058a00054a0005c9c005898005498005e94005894005494005094004c94006290005e90005490005090004c90004a90004a8800488800788400728400548400488400448400767c00727c00627c00587c00507c007478007278007078006278005e78005878005678005478003e78007074005874005674003c7400726c005e6c00506c00486c007068005068004e68003c68003668005464005064003c64003a6400346400326000585c00505c00485c00445c00365c003458002e58004454003254007850007650007250004850004250003e50003c50003650003450003050002e50002a50002e4c005648005448003448002648005444003c44003244002444004440003240002a4000783c00763c00723c003e3c00363c00343c002e3c00283c00263c00223c00203c006238003e38002838001e38003634003434004828003e28003628002e28003c24003424002c24001424007820007620007420007220007020004820002e20002820002220001e20001a2000142000201c00121c007818007618007418007218007018002218001e18001018000e18007810007610007410007210007010001e10001010000c1000de0c00d20c00480c001a0c00140c00120c00100c008a08007a0800be0400aa04000e04000c04000804008400005a00 8))) (.M 0 0 2 251 (.M 0 0 0 253 (.LM 39 0xa04000804002014001e10002a4000283c003054003050003463005068005ea00062bc0066c70068cc00343000180c006cd000d60c00d20c00be0400d5ae00d1a600b57e006edb0052a300d5a000d19c00cf9400cb8800c56400b55800b33000ad1c009910008f04008808006e08008200005200 1) (.M 0 0 0 251 (.LM 55 0xc04000804001e18001e1000283c003050003463003e681f58690058682c4e6900589c2c629d00629c315e9d315c9d2c5069005068005ea0005e9c0062bc0062b80066c70068cc005c9c004e6800343000180c006cd000d60c00d20c00aa0400d5ae00d1a600a556006edb00407f00d5a000d19c00cf9400cb8800c56400a53400b330009b280095200099100091000062b00058a000587c008808006e08008000004000 1) (.L 54 0x31589d00629c00589c315e9d315c9d2c349d2c5069005068005ea0005e9c0062bc0062b80066c70068cc005c9c004e6800346400326000305000283c003430001e1000180c000804006cd000d60c00d20c00be0400aa0400d5ae00d1a600b57e00a556006edb005ab300d5a000d19c00cf9400cb8800c56400b55c00a53400b330009b2800af200095200099100091080062b00058a0008808006e08008400005a00 39 49))) (.M 0 0 1 251 (.M 0 0 3 254 (.LM 70 0x3240194e41194c41004e40004c40274441262241004e88004c44272089264e45272a41004e54004e4411249d272c55272c49004e58275059283459274a55273245263041004440004a88005068004e64004c60004a540052a300529f00529b005297005200005ea00084000091080072bc0095200076e4009b280078ec00a534007cf000400000ab4b007efb003a8200509c004e98004e94004c64003464003a60003260003458003054002c54002c48003244002444003040002a40002240002c2400201400120c007e0800aa04000a04 16) (.LM 83 0x3240194e41194c41004e40004c40273441262241004c44003440264e451a5041004e44005040272445284441272441005088004e48282089275049282a410050540050481226a1284a55282e55282e4d28344927324526304100505c002e2800140c00180c004440003430004a88005068004e64004c60004a540052a300529f00529b005297005200005ea00084000091080072bc0095200076e4009b280078ec00a534007cf000400000ab4b007efb003a8200509c004e98005094004e68004c64003464003a60003260003054002e54002e4c003448002648003244002444003040002a40002440002240002014007e0800aa04000a04 16)) (.M 0 0 1 254 (.M 0 0 3 253 (.L 38 0x2c4e692c3e69003e6800407f004000005a000058b600589c2c629d315c9d0062b83172b92c349d00587c0058680052000050a60062b0005ea00072c40072bc0072b80076e40078ec007cf0007efb005c9c005068004e6800346400326000305000283c003430001e1000180c007e08000804 26 44) (.M 0 0 3 254 (.M 0 0 0 253 (.LM 28 0xa118009f1800bb4000b93c00c57400c37000cb8800c98400cf9700cd9300d19c00d19800d3a300a34300bb7000b96c00b76800b558009f38009d34009b2400ad1c00931c008f0400d20c008c0800a204008200 70) (.M 0 0 0 251 (.L 45 0x62bd3100c53000bd304cc7895ebb3100c73000bb30638d315e8d315d8d3163a1195ea1195da11900c77800c57800bd4000bb4000a118009f1800b93c00991800b33300c57400c37000c56400cb8800c98400cf9700cd9300d19c00d19800d3a300a34300c78800bd7400c740009f38009d34009b2800952000910000d20c008c0800a204008000 76 98) (.LM 28 0xa118009f1800bb4000b93c00c57400c37000cb8800c98400cf9700cd9300d19c00d19800d3a300a34300bb7000b96c00b76800b55c009f38009d34009b2800af2000952000910800d20c008c0800a204008400 70))) (.M 0 0 0 253 (.L 45 0x54a119549f1900a94000a93c54c13d00c13c60b93d00c17060cb7100cb7065c57165c37160bb3d00cb8400c57000c37000bb3c00b93c009f1800a11800bb4000c57400cb8800cf9700d19c00d5a000d7ab00a34300cb8000c17400bb7000b96c00b76800b55800c150009f38009d34009b2400ad1c00931c008f0400d60c008c0800a204008200 70 84) (.M 0 0 0 251 (.LM 58 0x7260393a61392861007274007250393075393261395e51007264005e50393c652f4851007278004850393279393465245051007268005050395069393e692f3051283051282e5100505c005ea0005e900072bc0072a00076e40078ec003050007cf0003e68003c64003a60007efb00407f00407b004077005e9000509000727c005068003464005e6000506000326000485c003050002e5000283c002e28001e1000140c007e08000804004000 24) (.L 48 0x60b93d00c17000c13c60cb7160a93d00cb7000a93c65c57165c37160bb3d548d3d54a11900cb8400c57000c37000bb3c00b93c009f1800a11800bb4000c57400cb8800cf9700d19c00d5a000a94000d7ab00a34300cb8000c17400bb7000b96c00b76800b55c00c15000a94c00a748009f3800a534009d34009b2800af2000952000910800d60c008c0800a204008400 79 96))))) (.M 0 0 3 253 (.L 39 0x315c9d31589d0062b800589c3172b92c349d2c3e6900587c003e6800407f0062b00040000072c40072b80084000091080076e400af200078ec00b55c007cf000520000bf6b007efb004aa6005c9c004a84004e6800346400326000305000423c00283c003430001e1800180c007e0800be04000c04 39 49) (.M 0 0 3 254 (.LM 295 0x7218394819392c19392a1939121939081939481100729000725800725400722439289139285939285539105539282500725000722039305139162100726000722c004810393a61391051393a2d395021240c110072a0007274001620004818004810394ea106109104109139327539307539326139325139322d2450213932210b302100729c00726400502000302039469d393c65393621282a21182a210b2a2100728c00727800726c007258004850007224002a2000121839588d39347939327939347539307539346d3934653934613958592c465924505139345139182d3958252c46252c2c25283621393421240c21150c21242a19092a1900588c007268005858005050007230003620002c18002a182c4e8d2c2c8d393e79393e75394e69393e691d3c69394e651e3a65394e612c3e591f3459282c55242c552830511a3051282c51391e51241e51242c3d242a3d162a3d16283d15283d160c3d394e31393e311f3431394e2d1d302d15302d2c3e251f34252830211b30211a30211928211828211b1221390c21240c21150c21242a19162a19092a19162019152019151e19090219090e0500121c000e0400201c002018002a40002a3c00325800305400325000305000362400587c003e78003e74003c7400506c003e68003c64003a64003a6000585800505800407f00407b0040770062b0005ea00040000072c40072bc0072b00072a000729c00727c00726c0084000091080076e400af200078ec00400000b55c007cf0002a2400282400840000520000bf6b007efb004aa600b55c00af20009108007cf00078ec0076e40072c40072bc0072b00062b00072a0005ea000589c00509c004e98004c9400729000509000588c004e8c004a8400727c00587c007278003e78007274003e74003c7400726c00506c004e68003e68003c68003a68003668004e64003c64003a64003464005060004e60003a60003660003460003260004858004658003458003258004854003054002c54007250004850003250003050002c50002a50002c40002a4000723c00423c002c3c002a3c00283c004e30003430004e2c00322c00302c002a2c00182c004624003424002c24002a24002824007220004820002a2000282000162000122000201c00121c007218002018001e18001218001018007210001010000c1000180c00120c007e0800be04000e04000c04000804008400005200004000 6) (.LM 68 0x7260393a61392861007274007250393075393261395e51007264005e50393c652f4851007278004850393279393465245051007268005050395069393e692f3051283051282e51003050003e68003c64003a6000505c00407f00407b004077005ea0005e900040000072bc0072a00084000091080076e400af200078ec00b55c007cf000520000bf6b007efb004aa6005e90005090004a8400727c005068003464005e6000506000326000485c003050002e5000423c00283c002e28001e1800140c007e0800be04000c04 24)))))))))))
private lemma ok_G12_L1_R2 : ckA 11 512 1 4 8 112 Q_G12_L1_R2 T_G12_L1_R2 = true := by decide +kernel


def Q_G12_L2_R0 : ℕ := 0x98517951785196518651984179417841694168419541854196318631763195318531753165313941384146314531962186217621852175216521462145216321532118511631153116210851094108410631053106219850795096509840794078406940684095408540963086307630953085307530653039403840463045309620862076209520852075206520294028404620452093208320732063205320195018501630153016201520095008500940084006300530062005200842084305220523
def T_G12_L2_R0 : Tr := (.M 0 0 0 254 (.LM 19 0xe04000c04000a04000804001e1f001c1b001a1700181300263c00243800263400243000304c002e4800366000365c003a6f003c74003c00 1) (.M 0 0 0 247 (.LM 28 0xc20c00b80c00c38000c17800b96c00b76400bd5c00b35c00af4800a40400aa0400940400ab5000a94c00a54400a34000a73c00a13c009f30009524009320009114008b100099080089080084fc0072fe007200 3) (.M 0 0 1 247 (.LM 15 0x52000042000052a000509c004e98004c8c00428000407c003e6c00366000464c00304c00263c000e3e000e04 0) (.M 0 0 2 254 (.LM 27 0x160c00140c00222f00202b003c44003a4000527800507400120c004a27005ca4005aa0005c9400b80c00b96800b56000b15800ad340060b8005eb40075360064c30062bf0066c80066c4007408006608 3) (.M 0 0 2 251 (.LM 69 0xc04000804001c1b001813002438002430002e4800365c003a6f0042742158750058742c50750058a02c60a10060a0305ca1305aa12c5275009404009524009320009114008b100089080084f4006ef6006e00004200007000007ce30082f80097040060b4005ca0005aa0005274005074003a40001442009f2c00140c00a53f00af4800160c00222f00bd5c003c4400c17800527800c380005ca400c20c00b80c00b96c00b76400b35c00af3800a5380060b800773a0064c30066c80060b00058a400588400760800660800a404 1) (.M 0 0 1 253 (.L 67 0x345c910068b8006890005c90345ab92e52913450910068b4005a9000529000509000109200100c00140c00202b003a40005074005aa00068b43460b50060b43050b50060a03052a10060a43000a53458a13058a130720100160c00222f003c4400120c004a270072c00058a0005294005278007200005200007ee70084fc0060b0005ca40099080068c00068b80068b0005800005200009f30006ad00052a000509c004e98004c8800444800243800a33f000c3a00a544006cd4005cb4005aa0006c0800a404000c04 36 52) (.M 0 0 30 240 (.LM 11 0xa04000804001a1700181300263400243000304c002e4800366000365c003c6f 1) (.M 0 0 2 253 (.L 58 0x55a31d00ab4400ab1c55b34555951d00951c00940400a40400a51c008f18008d14008b0c0087040082f80070fa00b344007000003c0059af4559ad4555a51d1e520100a51c00520000af4800af4400529400129600b35c00b35800120c00b76700b96c00b80c00160c00222f003c44005278005ca40068b800c20c00c37c00bf7400b96800b56000bb5800b15800ad4400a31c008f00006ad000790200b35400ab4800ab28006cd4007808006c08 71 85) (.M 0 0 3 251 (.LM 89 0x384c1c504d1c4e4d00504c004e4c283a4d27284d004e50003a4c2750511d524d00505000524c282a5129464d282a4d00528c00505429268d28525529304d005260005254294c61293a5528385127364d005274005070003a70004e6c00386c004c6000366000464c00304c002634000a36000a0400a40400a54400a34000a13c009f2c0097040082f80070fa007000003c00152ca52934612934591e5201004c8c0052680052000052a300529f00529b005ca400af480068b800b35c006ad000529400b76700129600126a00b96c006cd40052a000509c005298005278005074004e70003460003458003a54002c54003850002a5000364c002a4c00284c00b80c00120c006c08005200 19) (.M 0 0 1 251 (.LM 68 0x384c1c504d1c4e4d00504c004e4c28464d27284d00508c004e5028268d27505128304d005060005050142aa1283261283255005064285265293a65284c6128385127364d00106600100c00140c00202b003a4000527400464c00160c00222f005ca4004c8c005070004e6c004c60003c44003c0000509f00509b0068b80052a0005200004200006ad000428000407c003a70003e6c00386c00366000304c002634000a36006cd400509c005098004e70003a64003260003254003850002a5000364c00284c006c08000a04 19) (.M 0 0 3 254 (.L 80 0x2e38a12e68712854710068b8005ca00068700054703448b92e48a12a56713440712b3a71006890005c900068800056743458912e52913438812b58752c3c75343a710058900052900058780068740052002c32912c00793450753442752c3a65293c010056a80040700058ac004280005874004274005800004200003c00007000007ce30082f8009704009f2c0060b0005ca400a53f00af480068c00068b80068b00068a000b35c006ad00054a0005090003c74003a7000386c00486400365c002e4800243000b76700106600083200b96c006cd4006884005278005074003a6400b80c00100c006c0800a404000804 40 46) (.L 44 0x305aa13058a10060b40058a03068b52c3aa10068b4005aa0005874005074003a4000580000144200140c007000007ce30082f800160c00222f009704003c44009f2c00527800a53f00af480060b0005ca400bd5c0068c00068b800c178006ad0003a7000386c00365c002e4800243000083200c380006cd400c20c006c0800a404000804 40 48))))))))))))
private lemma ok_G12_L2_R0 : ckA 10 1 2 5 9 98 Q_G12_L2_R0 T_G12_L2_R0 = true := by decide +kernel


def Q_G12_L2_R1 : ℕ := 0xa851985178518651a941a84198417941784169416841a541954185419631a53195318531753165313941384146314531a621962186217621a52185217521652129414621452163215321195118511631153116210951085109410841063105310621a950a85098507950785096508650a940a8409840794078406940684095408540a630963086307630a53095308530753065303940384046304530a620962086207620a520952085207520652029402840462045209320832073206320532043201950185016501940184015401630153016201520095008500940084006300530062005200842084305220523
def T_G12_L2_R1 : Tr := (.M 0 0 0 254 (.LM 19 0xe04000c04000a04000804001e1f001c1b001a1700181300303c002e38003034002e30003a6000385c00407400407000468300488c004800 1) (.M 0 0 1 247 (.LM 22 0x6a00006200005000006ad00068cc0066c80062c00060bc005eb80064b4005cb4005aa800509c004e98004c94004a80004074005460003a6000303c000e3e000e04 0) (.M 0 0 2 254 (.LM 29 0x160c00140c002a2f00282b00465400445000608c005e8800120c005827006ec0006cbc006eb00072dc0070d800e20c0076e70074e300e3c000e1b800ddb000d9a400d3840078ec0078e8009386007af0009208007a08 3) (.M 0 0 3 247 (.LM 17 0x8a08008808007c08008b0c00890c008708008500007cf00078ec0076e40080dc0072dc006ec000608c00465400165600160c 2) (.M 0 0 2 253 (.M 0 0 0 253 (.LM 316 0x4260215e612f5c61215c61005e60005c602f54612f44612e3261005ea8005c640044602f38a92f2ea9183a85215e752e5e652e30652260612f3a612f385d005e74005e70005e64006060005c60003a60003030183abd1738bd2f3aa92f3c752f3c712f3465226061305461303a612f34612f345d1854310060a8005e78006074005e6800546000545c0054303038a92f6079305a752f5a752f60692a2e612a385d2a2031006078005a74006070005470006068005440303aa92e5e853044792d3875305a712f5a712a5a713044692e5e652f4265303a612e3a61223a61213a612a5a41006088005e84004484004280006074005c74004474004274003c74005a70004070003c70003a7000545c00385c005a40002038003030002e30002030001c3000083200080400bc0400bd7400bb645dd16500d16468cb6500d19468db9500db9400607068db956dd5956dd39568cd651a36c11836c1305aa92f5aa9303e792d5475303e75303e71303e6d00cd6400d59800d59400dba800dba4005e88005e8400607c005e78005e6800dfb700e1bc006ec0006cbc006eb00060b00012b200127e00e5c00080dc007ed8003840002e38002e3000e40c00120c00bc040008040085000082fc00547400527000546000525c00ec0c00e20c00ce0400edd400ebd000e9cc00e5c000e3c000e1b800dfb800ddb000e7a400d9a400cf9800d59400d39400d19400cd9400cb9000c98c00c77c00cd6400cb6400bb6400b36000b15c00af5000bf4800a94800b34000a5380087080087040060bc005eb80060b4005eb4005aa8005aa4006088005e84009742008f3a0060bf0060bb0060b700edd400ebd000e9cc00e5c000e3c000e1bc00e1b800dfb800ddb000dba800e7a400dba400d9a400dba000d59800d19800cf9800d59400d39400d19400cd9400cb9000c98c00c77c00d17400bd7400cd6400cb6400bb6400b36000b15c00af5000bf4800a94800b34000a53800890c0087080087040085000082fc0080dc007ed8006ec00062c0006cbc0060bc005eb80060b4005eb4006eb00060b00060a8005ea8005aa8005aa4006088005e88005e84005c8400448400428000607c005e78004478003e78005a74005474004474004274003e74003c74005470005270004070003e70003c70003a70003e6c005e68004468003668005c64004264003464005460004460004260003a6000366000346000326000525c00385c00345c00305c005440003840002e38002038002e30002030001c3000ec0c00e40c00e20c00120c00960800880800ce0400bc04000804008e00006200 24) (.M 0 0 0 251 (.LM 94 0x8080404a81403881008094008070404095404281406e71008084006e70404c853758710080980058704042994044852c6071008088006070406089404e89374071304071303e71004e88004c84004484004a8000428000407000385c002e3000083200080400ce0400cd9e00d59800dba800607c00dfb700e1bc0080dc0080c0006ec0006eb00060b00012b200127e00e5c00080dc00e40c00120c00850000ec0c00e20c00bc0400edd400ebd000e9cc00e3c000e1b800ddb000e7a400d9a400d39400bd7400bb7000b96c00cd6400cb6400b36000b75c00b15c00af5400ab4c00b34000a734008708004a80009742008d36004e9b004e9700890c00809c00509c006088006e80006080003e70009608008808008c00005000 32) (.LM 775 0x4a40108295107e95104295107e851066851032854186413f86411986414176413f7641337641197641216641411c413f1c41331c41191c414118413318412118414186393f86394176393f7639337639411839331839418631417631216631414c310087040086fc0082ec007eec0076cc008664007664008640008638003238008630007630006630004c300c1d0d434d050e4d054344fd414ced3f44ed3b4ccd0e4ccd0c4ccd3b86990c1c993b8665434c650e4c65437641431c413f1841268639437639334c39194c393f1839261839268631337e31217e313b1c31008698007698008688007688007640007638007e304338993b3899432e893b2e893b8671432e653b865d3b84413b2e393f443100867000865c00765c00844000763800763000443017390d4376713b385d427241414c41334c41194c413b84392684392620393b8431268431226831262031007670007240004c400084380084300068300c1d093b5a713980412680413b5a41421c413f1c41391c41427239426839424e393f4439341c31221c310076b4008040007238006838004e380044380068303b84b5406e41401c41398039348039278039268039228039396839342e39272e39222e393480312680312280310084b40076b400767000765c00685c004e5c00445c006e400080380080300c1d014272b54268b54238b53b38b53938b53438b53b84713984713484713b845d34845d27845d34725d27725d22725d375841406039404639392e390072b40068b400847000845c00725c0058400060380046381739093980b53480b5427271426871424c7139385d34385d27385d22385d272c5d2772594060413760412c6041424c41394c41374c41334c412c4c41404441393841263841223841302e39232e393020390080b4007270006870004e70004c7000447000725c00685c00605c00465c0072580060401638e54038b53980713480712780712680712280713b646526646539805d34805d30805d27805d23805d22805d306e5d236e5d303e41303e391f2039008070006464004c6400805c006e5c003e40003e38173901417e950e207d406e713b66653266652666653b346537385d4046413746413046412c46411f46412320390076cc008298008294007e94006e700076680066640046401a64ed2d5ce53b64cd3964b9438499418499438099428099418495424c954142953f4295417e8537587132666933346537585d2c385d2338410076c80072c8008698008498008098007e88007e8400587000467000666800646800585c3b6ec9396ec9406eb51738b143449942449940449917388d4380894280893f80893f80854044854060713760712c60712360713368693268692c3e5d30385d006ec80072b4006eb4008088006484006070006868003e5c3f74ed3f82e94280e54280d12d5cd11a36d13968c93760c93758c93268c11738c11736c13464b93958b94060b53958b53758b5325cb142809d42689d417e994268994068993968993768993266992c3e994268953f669540608d2c3e8d0e208d4380894280893b72894268894068893b6889396889406089417e854166853f66853266854060850c308526687d375a71305a71303e712c3e71422e71402e71343e6d303e6d344469323269326665334265264265213a6142865d40865d2c545d1f545d22385d1f385d23205d375a41305a412c24412324411f24414318414218414118414018413f18411f54394318394218394118394018393f1839428631408631004648004c300044300068b400689c00609c00669800669400608c006888005e8800668400687c00607c0066680038580086ec0084e40076e40080dc0072dc0084d00076d00072d00070cc0080c0006ec00068c0006cbc0072b0006eb00064b00060b0005cb0005ab000729c006e8c008688006888004688006684004c8400448400428000587c00547c004274005a70004670004470004070003e70003a7000545c00385c005848003e48005a40002440005438002038008630008430008230008030007e30003030002e30002030001c300012b200127e00124a0008320080e4007ee00080dc007ed80080d0007ecc0080c000809c007e9800808c007e8800547c00547400546000120c0008040085000082fc005aa800ec0c00e20c00ce0400bc0400edd400ebd000e9cc00e3c000e1b800ddb000e7a400d9a400cf9800d39400cd9400cb9000c98c00c78000bd7400bb7000b96c00cd6400cb6400b36000b75c00b15c00af5400c14c00ab4c00b34000a73c0087080087040087000086fc0068cc0068c80066c80064b80064b400689800689400669400867000865c00864000863800863000974200913e0068cf0068cb00edd400ebd000e9cc00e3c000e1b800ddb000e7a400d9a400cf9800d39400cd9400cb9000c98c00c78000bd7400bb7000b96c00cd6400cb6400b36000b75c00b15c00af5400c14c00ab4c00b34000a73c00890c0087080087040085040087000085000086fc0082fc0080fc0086ec0084ec0082ec007eec0082e8007ee80076e80084e40080e40076e4007ee00080dc0076dc0072dc007ed80084d00080d00076d00072d0006ed0006ad00082cc007ecc0070cc0068cc0072c8006ec80068c80066c80080c0006ec00068c00064c0006cbc0068b80064b8006eb40068b40064b40060b4005cb40072b0006eb00064b00060b0005cb0005ab0005aa80058a800849c00809c00729c00689c00609c008298008098007e98007298006e98006898006698006498005898007e94006894006694004c9400808c006e8c00608c00588c007e88006088005e88004c88004688006484006084004c84004a8400448400428000687c00607c00587c00547c004c7c00467c005474004274008670008470008070005870004e70004c70004670004470004070003e70003a70003e6c006668006468004468003668006464004c64004264003464005460004260003a6000865c00845c00805c004e5c00465c00445c003e5c00385c00365c00325c007258004e58003858002e58005848004648003e48008640008440008240008040007e40005840003e40003840003240002e40002440008638008438008238008038007e38003238002e38002038008630008430008230008030007e30002e30002030001c3000ec0c00e20c00120c00960800880800ce0400bc04000804009000006a00 16))) (.M 0 0 2 251 (.M 0 0 34 15 (.LM 44 0x6888345e89344e89004e8800509c005000006a00006ad00068bc3472bd0072bc396ebd396cbd3444bd3460890062000072d80062c0006ebc006cbc006088005e88004450001452006ec000140c0072dc00e40c00e20c0076e700e5c000e3c000e1bc00dfb400dba800d5880078ec00958a007cf00072d00068c000689c009408007c08 34) (.LM 14 0xc04000a04000804001c1b001a17001813002e38003034002e30003a6000385c004074004070004483 1)) (.M 0 0 1 251 (.M 0 0 3 254 (.LM 74 0x4260215e61215c61005e60005c602f54612e3261005ea8005c642f30a92e5e652f3a61005e74005e641934bd2f3c752f3c69005e782f60793044792f5a752f42652e4061005460005aa8006088005e84005c80005a740060bf0060bb0060b70062c0006200009000009f2300a73c006ec000ab4c0080dc00af5400850000500000b75c00870800509c004e98004c94004484004a80004280004074003a6000303400bb6f00107a000a3600bd74008b0c0060bc005eb8005eb4005c84004478003c74003c6800426400346400406000326000100c008a0800bc04000a04 24) (.LM 88 0x4260215e61215c61005e60005c602f44612e3261005c640044602e5e65226061005e640060602f34653054612f34610060a8005e683030a92f6069303a610060740060681a36c1305a75303e75303e6d3044692f42652e406100607c00127e00120c00140c00282b005460004450005aa8006088005e84005c80005a740060bf0060bb0060b70062c0006200009000009f2300a73c006ec000ab4c0080dc00af5400850000500000b75c00870800509c004e98004c94004484004a80004280004074003a6000303400bb6f000a3600bd74008b0c0060bc005eb80060b4005e88005c84003e74003e6c004468003668004264003464004060003460003260008a0800bc04000a04 24)) (.M 0 0 1 254 (.M 0 0 3 253 (.L 39 0x345e89344e89004e8800509c005000006a00006ad00068bc3472bd396cbd0072d83980d93444bd00689c0068880062000060c60072d0006ec00080e40080dc0080d8008500008708006cbc006088005e8800448400428000407000385c004450002e30001452000832008b0c00140c008a08000804 34 52) (.M 0 0 3 254 (.M 0 0 81 51 (.L 33 0x6acf5900d55800cf5856d7a967cd5900d75800cd586ba35967a35966a3596bb54567b54566b54500cd6800ad4400c55b00d59c00d59800d58800dba800dfb700e1bc00d79c00cf6800b54400994600e3c000d7a800cf9800d76800e20c00980800b404 86 106) (.LM 24 0x9000008e00008c00009f23009d1f009b1b00a73c00a53800a73400ab4c00a94800af5400af5000b35f00cb6400d39400d9a400ddb300e1b800b34400994600e3c000e20c009808 0)) (.M 0 0 0 253 (.L 45 0x5db5455db34500bb6800bb645dd16500d16468cb6500d19468db9500db946dd5956dd39568cd6500dba400d59400d39400cd6400cb6400b34400b54400cd6800d59800dba800dfb700e1bc00cd9400cb9000c98c00c77c00b36000b15c00af5000bf4800a94800a538009946008f3a00e5c000dba000d19800d17400e40c00980800b404008e00 81 93) (.M 0 0 0 251 (.LM 58 0x8080404a81403881008094008070404095404281406e71008084006e70404c853758710080980058704042994044852c6071008088006070406089404e89374071304071303e7100607c006ec0006eb00080dc0080c0008500004070008708006eb00060b0004e88004c84004484004a8000428000407000385c002e30004e9b004e970012b200127e000832008b0c00809c00509c006088006e80006080003e7000120c008a08000804005000 32) (.L 48 0x68cb6500d19400d16468db9568bb6500db9400bb646dd5956dd39568cd655da3655db54500dba400d59400d39400cd6400cb6400b34400b54400cd6800d59800dba800bb6800dfb700e1bc00cd9400cb9000c98c00c78000bb7000b96c00b36000b75c00b15c00af5400c14c00ab4c00a73c00994600913e00e5c000dba000d19800d17400e40c00980800b404009000 89 104))))) (.M 0 0 3 253 (.L 45 0x396cbd3968bd0072d80068bc3980d93444bd344e89004e8800689c00509c0050000072d0009000009f2300a73c0080e40080d800c14c00850000620000c7800087080062c0006cbc0060bc005eb8005cb4005aa4005e8800448400428000407000525c00385c004450002e3800cd8f001452000c3a00cf98008b0c00140c008a0800ce04000c04 47 57) (.M 0 0 3 254 (.LM 318 0x8038405839403c39403a394022394018394058310080b00080780080740080444038b140387940387540207540384500807000804040407140264100808000804c005830404a81402071404a4d4060412c1c310080c0008094002640005838005830405ec10e20b10c20b140429540409540428140427140424d2c60414042411340410080bc0080840060400040404056bd404c85404641303a41203a41133a410080ac00809800808c008078005870008044003a400022384068ad40449940429940449540409540448d4044854044814068793456792c607140447140284d406845345645343c453046414044412c1c411d1c412c3a39113a390068ac008088006878006070008050004640003c38003a38345ead343cad404e99404e95405e89404e89254c89405e85264a85405e81344e79274479303c752c3c75304071224071303c71402e712c2e712c3c5d2c3a5d1e3a5d1e385d1d385d1e1c5d405e51404e51274451405e4d25404d1d404d344e45274445304041234041224041213841203841232241401c412c1c411d1c412c3a391e3a39113a391e30391d30391d2e39003038003a60003a5c004278004074004270004070004e98004e94004c94004e88004c84004a84004a80004644004e9b004e9700689c00509c00608c0068780060780050000072d0006ec0009000009f2300a73c0080e40080dc0080d00080c00080bc00809c00808c00500000c14c008500003a4400384400900000620000c7800087080062c00068bc0060bc005eb8005cb4005eac005aa4004e88004688004c84004484004a80004680004480004280005878005678003c74004270004070003c70003a7000805c00525c00385c008038003038002e3800cd8f0010ae00107a001046000c3a00cf9800c78000c14c00a73c008b0c0087080085000080e40080dc0080d00072d00080c0006ec00062c00068bc0060bc005eb8005cb40080b00060b00068ac005eac005aa400809c00689c00509c008098004e98008094004e94004c9400808c00608c005e88004e88004c88004a88004688005e84004c84004a84004484006080005e80004a80004680004480004280005878005678004478004278005874004074003c74008070005870004270004070003c70003a70003c60003a6000805c00525c003c5c003a5c00385c005e50004450005e4c00424c00404c003a4c00284c005644004444003c44003a44003844008040005840003a40003840002640002240008038003038002e38002238002038008030002030001c3000100c008a0800ce04000c04009000006200005000 14) (.LM 73 0x8080404a81403881008094008070404095404281406e71008084006e70404c853758710080980058704042994044852c6071008088006070406089404e89374071304071303e71004070004e88004c84004a80004e9b004e9700509c00607c005000006ec0006eb0009000009f2300a73c0080dc0080c000c14c00850000620000c7800087080062c00060bc005eb8005cb4006eb00060b0005aa400448400428000407000525c00385c002e3800cd8f0012b200127e000c3a00cf98008b0c00809c006088006e80006080003e7000120c008a0800ce04000c04 32)))))))))))
private lemma ok_G12_L2_R1 : ckA 11 1 2 5 9 119 Q_G12_L2_R1 T_G12_L2_R1 = true := by decide +kernel


def Q_G12_L2_R2 : ℕ := 0xb851985178518651b941a941b84198417941784169416841a541954185419631b531a53195318531753165313941384146314531b621962186217621b521a52185217521652129414621452163215321195118511631153116210951085109410841063105310621b950a950b85098507950785096508650b940a940b8409840794078406940684095408540b630963086307630b53095308530753065303940384046304530b620962086207620b520952085207520652029402840462045209320832073206320532043201950185016501940184015401630153016201520095008500940084006300530062005200842084305220523
def T_G12_L2_R2 : Tr := (.M 0 0 0 254 (.LM 18 0xe04000c04000a04000804001e1f001c1b001a1700181300303c002e38003034002e30003a6000385c004074004070004883004800 1) (.M 0 0 1 247 (.LM 15 0x6a000062000050000064d6005ac6004aa20064b4005aa8004a80004074005460003a6000303c000e3e000e04 0) (.M 0 0 2 254 (.LM 29 0x160c00140c002a2f00282b00465400445000608c005e8800120c005827006ec0006cbc006eb00072dc0070d800ea0c00e9d60076e70074e300e9c800e5c000e1b400db900078ec0078e8009792007af3009608007a08 3) (.M 0 0 3 247 (.LM 19 0x8e08008a08007e08008d1e008916007cfe008d1000890c008704007cf00078ec0076e40082dc0072dc006ec000608c00465400165600160c 2) (.M 0 0 2 253 (.M 0 0 0 253 (.LM 313 0x4260215e612f5c61215c61005e60005c602f54612f44612e3261005ea8005c640044602f38a92f2ea9183a85215e752e5e652e30652260612f3a612f385d005e74005e70005e64006060005c60003a60003030183abd1738bd2f3aa92f3c752f3c712f3465226061305461303a612f34612f345d1854310060a8005e78006074005e6800546000545c0054303038a92f6079305a752f5a752f60692a2e612a385d2a2031006078005a74006070005470006068005440303aa92e5e853044792d3875305a712f5a712a5a713044692e5e652f4265303a612e3a61223a61213a612a5a41006088005e84004484004280006074005c74004474004274003c74005a70004070003c70003a7000545c00385c005a40002038003030002e30002030001c3000083200080400c20400c18600c16c60d96d00d96c6cd16d00d9a06ce3a100e3a00060706ce3a171dda171dba16cd36d1a36c11836c1305aa92f5aa9303e792d5475303e75303e71303e6d00d36c00dda400dda000e3b800e3b400e7c700e9cc005e88005e8400607c005e78005e6800edd0006ec0006cbc006eb00060b000efdb0012b200127e0082dc0080d8003840002e38002e3000ee0c00120c00c20400080400870400850000547400527000546000525c00f60c00ea0c00d60400f5ee00e9d600cdae00f5e400f3e000edd000e9c800e7c800e5c000f1b400e1b400dda000dba000d9a000d3a000d19c00cf9800cd8800d36c00d16c00c16c00b76800b56400b35800c55000ad5000b74800a94000890c0089080060bc005eb80060b4005eb4005aa8005aa4006088005e84009b4a009342008b130062c30062bf0062bb0062b700f5e400f3e000edd000e9cc00e9c800e7c800e5c000e3b800f1b400e3b400e1b400e3b000dda400d9a400dda000dba000d9a000d3a000d19c00cf9800cd8800d98000d36c00d16c00c16c00b76800b56400b35800c55000ad5000b74800a94000890c0089080087040085000082dc0080d8006ec0006cbc0060bc005eb80060b4005eb4006eb00060b00060a8005ea8005aa8005aa4006088005e88005e84005c8400448400428000607c005e78004478003e78005a74005474004474004274003e74003c74005470005270004070003e70003c70003a70003e6c005e68004468003668005c64004264003464005460004460004260003a6000366000346000326000525c00385c00345c00305c005440003840002e38002038002e30002030001c3000f60c00ee0c00ea0c00120c009a08008a0800d60400c204000804009200006200 24) (.M 0 0 0 251 (.LM 93 0x8280414a81413881008294008270414095414281416e71008284006e70414c853758710082980058704142994144852c6071008288006070416089414e89374071304071303e71004e88004c84004484004a8000428000407000385c002e3000083200080400d60400d3ae00dda400e3b800e7c700e9cc00607c00edd00082dc0082c0006ec0006eb00060b000efdb0012b200127e0082dc00ee0c00120c00870400f60c00ea0c00c20400f5ee00e9d600bd8600f5e400f3e000e9c800e5c000f1b400e1b400dba000d36c00d16c00b76800bd6400b56400b35c00af5400b74800ab3c00890c004a80009b4a00913e008b1300509f00509b00509700829c006088006e80006080003e70009a08008a08009000005000 32) (.LM 763 0x4a40108495108095104295108085106685103285428841408841198841427641407641337641197641216641421c41401c41331c41191c41421841331841211841428839408839427639407639337639421839331839428831427631216631424c310089080089000084ec0080ec0076cc008864007664008840008838003238008830007630006630004c300c1d11444d090e4d09444501424ced4044ed3b4ccd0e4ccd0c4ccd3b88990c1c993b8865444c650e4c65447641441c41401841268839447639334c39194c394018392618392688313380312180313b1c310088980076980088880076880076400076380080304438993b3899442e893b2e893b8871442e653b885d3b86413b2e3940443100887000885c00765c0086400076380076300044301739114476713b385d437241424c41334c41194c413b86392686392620393b8631268631226831262031007670007240004c400086380086300068300c1d0d3b5a713982412682413b5a41431c41401c41391c41437239436839434e39404439341c31221c310076b4008240007238006838004e380044380068303b86b5416e41411c41398239348239278239268239228239396839342e39272e39222e393482312682312282310086b40076b400767000765c00685c004e5c00445c006e400082380082300c1d054372b54368b54338b53b38b53938b53438b53b86713986713486713b865d34865d27865d34725d27725d22725d375841416039414639392e390072b40068b400867000865c00725c00584000603800463817390d3982b53482b5437271436871434c7139385d34385d27385d22385d272c5d2772594160413760412c6041434c41394c41374c41334c412c4c41414441393841263841223841302e39232e393020390082b4007270006870004e70004c7000447000725c00685c00605c00465c0072580060401638e54138b53982713482712782712682712282713b646526646539825d34825d30825d27825d23825d22825d306e5d236e5d303e41303e391f2039008270006464004c6400825c006e5c003e40003e381739054280950e207d416e713b66653266652666653b346537385d4146413746413046412c46411f46412320390076cc008498008494008094006e700076680066640046401a64ed2d5ce53b64cd3964b9448699428699448299438299428695434c9542429540429542808537587132666933346537585d2c385d2338410076c80072c800889800869800829800808800808400587000467000666800646800585c3b6ec9396ec9416eb51738b144449943449941449917388d4482894382894082894082854144854160713760712c60712360713368693268692c3e5d30385d006ec80072b4006eb4008288006484006070006868003e5c4074ed4084e94382e54382d12d5cd11a36d13968c93760c93758c93268c11738c11736c13464b93958b94160b53958b53758b5325cb143829d43689d4280994368994168993968993768993266992c3e9943689540669541608d2c3e8d0e208d4482894382893b72894368894168893b68893968894160894280854266854066853266854160850c308526687d375a71305a71303e712c3e71432e71412e71343e6d303e6d344469323269326665334265264265213a6143885d41885d2c545d1f545d22385d1f385d23205d375a41305a412c24412324411f24414418414318414218414118414018411f5439441839431839421839411839401839438831418831004648004c300044300068b400689c00609c00669800669400608c006888005e8800668400687c00607c0066680038580088ec0086e40076e40082dc0072dc0086d00076d00072d00070cc0082c0006ec00068c0006cbc0072b0006eb00064b00060b0005cb0005ab000729c006e8c008888006888004688006684004c8400448400428000587c00547c004274005a70004670004470004070003e70003a7000545c00385c005848003e48005a40002440005438002038008830008630008430008230008030003030002e30002030001c300012b200127e00124a0008320082e40080e00082dc0080d80082d00080cc0082c000829c00809800828c00808800547c00547400546000120c000804008704008500005aa800f60c00ea0c00d60400c20400f5ee00e9d600cdae00bd8600f5e400f3e000e9c800e5c000f1b400e1b400dba000d19c00cf9800cd8c00d16c00b76800bd6400b56400b35c00c75400af5400b74800ab4400890c0089080089040089000068cc0068c80066c80064b80064b400689800689400669400887000885c008840008838008830009b4a009546008b13006ad3006acf006acb00f5e400f3e000e9c800e5c000f1b400e1b400dba000d19c00cf9800cd8c00d16c00b76800bd6400b56400b35c00c75400af5400b74800ab4400890c0089080087080089040087040089000085000083000088ec0086ec0084ec0080ec0084e80080e80076e80086e40082e40076e40080e00082dc0076dc0072dc0080d80086d00082d00076d00072d0006ed00084cc0080cc0070cc0068cc0072c8006ec80068c80066c80082c0006ec00068c00064c0006cbc0068b80064b8006eb40068b40064b40060b4005cb40072b0006eb00064b00060b0005cb0005ab0005aa80058a800869c00829c00729c00689c00609c008498008298008098007298006e98006898006698006498005898008094006894006694004c9400828c006e8c00608c00588c008088006088005e88004c88004688006484006084004c84004a8400448400428000687c00607c00587c00547c004c7c00467c005474004274008870008670008270005870004e70004c70004670004470004070003e70003a70003e6c006668006468004468003668006464004c64004264003464005460004260003a6000885c00865c00825c004e5c00465c00445c003e5c00385c00365c00325c007258004e58003858002e58005848004648003e48008840008640008440008240008040005840003e40003840003240002e40002440008838008638008438008238008038003238002e38002038008830008630008430008230008030002e30002030001c3000f60c00ea0c00120c009a08008a0800d60400c204000804009400006a00 16))) (.M 0 0 2 251 (.M 0 0 0 253 (.LM 42 0xa04000804001a17001813003034002e30003a6000385c004074004070004483006088006ec00044500014520072dc00140c0076e70078ec00ee0c00ea0c00d60400edde00e9d600cdae00edd000e9cc00e7c400e3b800dd9400cd8800c55000a940007cf0009996009342007efb0062c3009808007e08009200006200 1) (.M 0 0 0 251 (.LM 58 0xc04000804001c1b001813002e38002e3000385c004070004483004e88276889006888345e890068bc3472bd0072bc396ebd396cbd3460890060880072d8006ec0006ebc006cbc005e880044500014520072dc00140c0076e70078ec00ee0c00ea0c00c20400edde00e9d600bd8600edd000e9cc00e7c400e3b800dd9400bd6400b35c00af5400ab3c007cf000999600913e007efb00509f0072d00068c000689c009808007e08009000005000 1) (.L 56 0x3968bd0072bc0068bc396ebd396cbd3444bd3460890060880072d8006ec0006ebc006cbc005e8800448400428000407000385c004450002e300014520008320072dc00140c0008040076e70078ec00ee0c00ea0c00d60400c20400edde00e9d600cdae00bd8600edd000e9cc00e7c400e3b800dd9400cd8c00bd6400b35c00c75400af5400ab44007cf0009996009546007efb006ad30072d00068c0009808007e08009400006a00 47 57))) (.M 0 0 1 251 (.M 0 0 3 254 (.LM 72 0x4260215e61215c61005e60005c602f54612e3261005ea8005c642f30a92e5e652f3a61005e74005e641934bd2f3c752f3c69005e782f60793044792f5a752f42652e4061005460005aa8006088005e84005c80005a740062c30062bf0062bb0062b7006200006ec000940000a32b00ab440082dc00af5400870400b35c00890c005000004aa200bd64008d10004484004a80004280004074003a6000303400c37b008f1b00107a000a360060bc005eb8005eb4005c84004478003c74003c6800426400346400406000326000100c008e0800c204000a04 24) (.LM 86 0x4260215e61215c61005e60005c602f44612e3261005c640044602e5e65226061005e640060602f34653054612f34610060a8005e683030a92f6069303a610060740060681a36c1305a75303e75303e6d3044692f42652e406100607c00127e00120c00140c00282b005460004450005aa8006088005e84005c80005a740062c30062bf0062bb0062b7006200006ec000940000a32b00ab440082dc00af5400870400b35c00890c005000004aa200bd64008d10004484004a80004280004074003a6000303400c37b008f1b000a360060bc005eb80060b4005e88005c84003e74003e6c004468003668004264003464004060003460003260008e0800c204000a04 24)) (.M 0 0 1 254 (.M 0 0 3 253 (.L 40 0x345e89344e89004e8800509f005000006a000068d60068bc3472bd396cbd0072d83982d93444bd00689c0068880062000060c60072d0006ec00082e40082dc0082d800870400890c008d10006cbc006088005e8800448400428000407000385c004450002e30008f1b00145200083200140c008e08000804 34 52) (.M 0 0 3 254 (.M 0 0 0 253 (.LM 30 0xb94c00b74c00d37000d16c00dda400dba000e3b800e1b400e7c700e5c300e9cc00e9c800d3a000d19c00cf9800cd8800b76800b56400b35800c55000ad5000a94000ebd300bb73009d4e00934200ea0c009c0800ba04009200 83) (.M 0 0 0 251 (.L 47 0x6ed56100dd6000d56058dfb96ad36100df6000d3606fa7616aa76169a7616fb94d6ab94d69b94d00dfa800dda800d57000d37000b94c00b74c00d16c00b14c00cb6300dda400dba000dd9400e3b800e1b400e7c700e5c300e9cc00e9c800b76800b56400b35c00af5400ab3c00ebd300bb73009d4e00913e00dfb800d5a400df7000ea0c009c0800ba04009000 88 110) (.LM 30 0xb94c00b74c00d37000d16c00dda400dba000e3b800e1b400e7c700e5c300e9cc00e9c800d3a000d19c00cf9800cd8c00b76800b56400b35c00c75400af5400ab4400ebd300bb73009d4e00954600ea0c009c0800ba04009400 83))) (.M 0 0 0 253 (.L 47 0x60b94d60b74d00c17000c16c60d96d00d96c6cd16d00d9a06ce3a100e3a071dda171dba16cd36d00e3b400dda000dba000d36c00d16c00b74c00b94c00d37000dda400e3b800e7c700e9cc00edd000d3a000d19c00cf9800cd8800b76800b56400b35800c55000ad5000a94000efdb00bb73009d4e00934200e3b000d9a400d98000ee0c009c0800ba04009200 83 96) (.M 0 0 0 251 (.LM 59 0x8280414a81413881008294008270414095414281416e71008284006e70414c853758710082980058704142994144852c6071008288006070416089414e89374071304071303e7100607c006ec0006eb00082dc0082c000870400890c004070008d10006eb00060b0004e88004c84004484004a8000428000407000385c002e30008f1b00509f00509b0050970012b200127e00083200829c006088006e80006080003e7000120c008e08000804005000 32) (.L 50 0x6cd16d00d9a000d96c6ce3a16cc16d00e3a000c16c71dda171dba16cd36d60a76d60b94d00e3b400dda000dba000d36c00d16c00b74c00b94c00d37000dda400e3b800e7c700e9cc00c17000edd000d3a000d19c00cf9800cd8c00c17c00bf7800b76800bd6400b56400b35c00c75400af5400ab4400efdb00bb73009d4e00954600e3b000d9a400d98000ee0c009c0800ba04009400 91 108))))) (.M 0 0 3 253 (.L 42 0x396cbd3968bd0072d80068bc3982d93444bd344e8900689c004e8800509f0072d00050000082e40082d800940000a32b00ab4400870400c75400890c006200005ac600cd8c008d10006cbc005aa4005e8800448400428000407000525c00385c004450002e3800d79b008f1b001452000c3a00140c008e0800d604000c04 47 57) (.M 0 0 3 254 (.LM 317 0x8238415839413c39413a394122394118394158310082b00082780082740082444138b141387941387541207541384500827000824041407141264100828000824c005830414a81412071414a4d4160412c1c310082c0008294002640005838005830415ec10e20b10c20b141429541409541428141427141424d2c60414142411340410082bc0082840060400040404156bd414c85414641303a41203a41133a410082ac00829800828c008278005870008244003a400022384168ad41449941429941449541409541448d4144854144814168793456792c607141447141284d416845345645343c453046414144412c1c411d1c412c3a39113a390068ac008288006878006070008250004640003c38003a38345ead343cad414e99414e95415e89414e89254c89415e85264a85415e81344e79274479303c752c3c75304071224071303c71412e712c2e712c3c5d2c3a5d1e3a5d1e385d1d385d1e1c5d415e51414e51274451415e4d25404d1d404d344e45274445304041234041224041213841203841232241411c412c1c411d1c412c3a391e3a39113a391e30391d30391d2e39003038003a60003a5c00427800407400427000407000464400689c004e98004e94004c9400608c004e88004c84004a84004a8000687800607800509f00509b0050970072d0006ec00050000082e40082dc0082d00082c00082bc00829c00828c00940000a32b00ab4400870400500000c75400890c003a44003844009400006200005ac600cd8c008d100068bc0060bc005eb8005cb4005eac005aa4004e88004688004c84004484004a80004680004480004280005878005678003c74004270004070003c70003a7000825c00525c00385c008238003038002e3800d79b008f1b0010ae00107a001046000c3a00cd8c00c75400ab44008d1000890c0087040082e40082dc0082d00072d00082c0006ec00068bc0060bc005eb8005cb40082b00060b00068ac005eac005aa400829c00689c008298004e98008294004e94004c9400828c00608c005e88004e88004c88004a88004688005e84004c84004a84004484006080005e80004a80004680004480004280005878005678004478004278005874004074003c74008270005870004270004070003c70003a70003c60003a6000825c00525c003c5c003a5c00385c005e50004450005e4c00424c00404c003a4c00284c005644004444003c44003a44003844008240005840003a40003840002640002240008238003038002e38002238002038008230002030001c3000100c008e0800d604000c04009400006200005000 14) (.LM 70 0x8280414a81413881008294008270414095414281416e71008284006e70414c853758710082980058704142994144852c6071008288006070416089414e89374071304071303e71004070004e88004c84004a8000607c00509f00509b005097006ec0006eb00050000082dc0082c000940000a32b00ab4400870400c75400890c006200005ac600cd8c008d10006eb00060b0005aa400448400428000407000525c00385c002e3800d79b008f1b0012b200127e000c3a00829c006088006e80006080003e7000120c008e0800d604000c04 32)))))))))))
private lemma ok_G12_L2_R2 : ckA 12 1025 2 5 9 124 Q_G12_L2_R2 T_G12_L2_R2 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e hc he34 hen hem full x y x' y' hxy hxy'
  subst hc
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 3, a + 3 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 3 - 1, a + 3 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 3, e}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  rcases he34 with rfl | rfl
  · rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha2
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (C := 3) (E := 6) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G11_L0_R2
    · rcases (show 1 + 3 + 3 = n - 3 ∨ 1 + 3 + 3 ≤ n - 4 by omega) with hr | hr
      · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 4) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G11_L1_R1
      · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 4) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G11_L1_R2
    · rcases (show a + 3 + 3 = n - 2 ∨ a + 3 + 3 = n - 3 ∨ a + 3 + 3 ≤ n - 4 by omega) with hr | hr | hr
      · have Y := lay_of (n := n) (Z := 9) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 5) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G11_L2_R0
      · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 5) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G11_L2_R1
      · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 5) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G11_L2_R2
  · rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha2
    · rcases (show 0 + 3 + 4 = n - 3 ∨ 0 + 3 + 4 ≤ n - 4 by omega) with hr | hr
      · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (C := 3) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G12_L0_R1
      · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (C := 3) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G12_L0_R2
    · rcases (show 1 + 3 + 4 = n - 2 ∨ 1 + 3 + 4 = n - 3 ∨ 1 + 3 + 4 ≤ n - 4 by omega) with hr | hr | hr
      · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 4) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G12_L1_R0
      · have Y := lay_of (n := n) (Z := 10) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 4) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G12_L1_R1
      · have Y := lay_of (n := n) (Z := 11) (f := 512) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (C := 4) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (rfl) ok_G12_L1_R2
    · rcases (show a + 3 + 4 = n - 2 ∨ a + 3 + 4 = n - 3 ∨ a + 3 + 4 ≤ n - 4 by omega) with hr | hr | hr
      · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 5) (E := 9) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G12_L2_R0
      · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 5) (E := 9) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G12_L2_R1
      · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, a + 8, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd] <;> omega) rfl (by simp <;> omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (C := 5) (E := 9) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ (by simp) ok_G12_L2_R2
