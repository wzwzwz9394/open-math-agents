import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Layout L2_R1 late-early branch (2 <= a, c = a + 2, c + 4 < e, e = n - 3, b x' (2 * e + 1) = b x' (2 * e), b x (2 * a + 3) != b x (2 * a + 2)).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4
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
private theorem cert_pm_L2_R1_3_c3_02 : ckA 11 65 2 9 0 65 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 [(2, 247), (3, 5)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 42 0x60ac005eac006ac00068bc0074d40072d00078e80076e4007cf3007aef007ef8007ef40080fc00800c00120c001e27002a3c003854003e7000600400407c007004006c04006404006ee20066da0066d60062ca005cbe004283006ecc0062b80066b4005cb4005aa8004484004eae004caa004688004e08004608004c00 43) (.LM 45 0xc0400080400181b00141300203000202800244000284b003050183c511e3651003c6c1e3e6d003e6c00365000283800103a00100c00120c001e27002a3c003c60003854000e04001a1f003e78003e7000223400407c0024440064040062ca0042830062b8005cb4005aa0004484002e480048a200305f004688003260004608004800003200 1)) (.LM 37 0xa0400080400161700141300222c00202800244400244000264b00284c00283800103a00100c00120c001e27002a3c003854003850003e70000e04001a1f00407c002234006c040066da0042830066b00058a4004484003444004aa600386b004688003a70004608004a00003a00 1)) (.LM 17 0xe04000c04000a04000804001a1f00181b00161700141300223400203000222c002028002444002440002a4b002c54002c00 1)) = true := by decide +kernel
private theorem cert_pm_L2_R1_3_c0_12 : ckA 11 65 2 9 0 59 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 [(2, 247), (0, 6)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 3 1 (.M 0 0x0 3 2 (.L 50 0x2a447d00547c00447c2a4c7d2a4a7d22387d224071005494004c7c004a7c003e70004070004c80005498005aa8005eb70060bc0064c000640c00100c001a2300223400264400448000284c004004002a50005604004e040046040050ae00489e00489a00428e00428a003c7e002c57005090004278004874003c74003a6c002e5800347200326e00548800305c003408003008003200 31 42) (.LM 32 0x4070003e70004c80004a7c006898006694004004006cd0006acc005604004e040046040070db006ed70050ae00489e00489a00428e003c7e0072e00072dc005090004278004874003c74003a6c00347200326e0074e400740c003408003200 28)) (.LM 32 0x4070003e70004c80004a7c005498005294004004005aa80058a4005604004e04004604005eb7005cb30050ae00489e00489a00428e003c7e0060bc0060b8005090004278004874003c74003a6c00347200326e0062c000620c003408003200 28)) (.LM 17 0xe04000c04000a0400080400181f00161b001417001213001e30001c2c001e28001c2400203c002038002243002444002400 1)) = true := by decide +kernel
private theorem cert_pm_L2_R1_32_c1_01 : ckA 11 65 2 9 0 16 0xa52165215421532115210521a520952065205420532015300530083304220423 [(2, 247), (0, 251), (1, 3)] [] [] (.LM 15 0x612000a10000604000c14001e04001c3e001c34001a3000182c000e1800142e00101f001220001400001200 4) = true := by decide +kernel
private theorem cert_pm_L2_R1_320_c3_2 : ckA 11 65 2 9 0 44 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 [(2, 247), (0, 251), (1, 254), (3, 4)] [] [] (.M 0 0x0 3 1 (.LM 29 0x2440122641121841121c31002640002030001820000a22000a0c000c0c00121b001a2400243800223400264800264400284c001c30002a53001632002c5400162800141c00081e002e58001e38002e08000804001e00 16) (.L 33 0x23447500467400447423367522367523406d22406d00468000448000406c003e6c003a6c00427c004474004a88004884004e94004c9000529f00509b003c7e0054a40054a0003c7000386800326e00306a0056a800468800560c003208004004003000 29 35)) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R0_pos3 : ckA 11 64 2 9 8 27 0xa94098407940694095409530a52095206520842054208320532043201830153014301320083005300430042003200832083304220423 [] [(4, 0, 15), (0, 9, 15)] [] (.LM 51 0x100008160108020100160000020000142d000a2d0b0c15002005101a05080e050a2601102201050801010801002628002a4c001620001618000e0400161f002c54001c2c002e5800203800203400305f00326000244000220000264b00346400284c00224000223c001e30001a2800162800182000101c001418000c14000a1000100c003408001a04000c04000804002800002600000800 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R0_pos1 : ckA 12 130 3 10 8 28 0xba50a9508a507a50a650a640b630a63076309530653094306430543029402640254016401430094006400540053004300942094305320533 [] [(4, 0, 18), (0, 9, 18)] [] (.LM 54 0x14000a12010a10010014240010000a0025080201001400001200000200000a290a0c15002205111c05080e05092c01112401050801010801001420001418000e04002c0000182b00181f002e58001e3000305c00223c002238002400003263003464002644002440002034001c2c00284f001036000c2e003668002a50002444002c2400101c000c14000a1000100c003608001c04000c04000804002a00000800 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R0_pos2 : ckA 12 129 3 10 8 34 0xb541a5416541643126410641ba50a9508a507a50a650a540b630a6307630a530953065309430643054302940264025402430154015301430094005400942094305320533 [] [(6, 0, 18), (0, 9, 18)] [] (.LM 60 0x2418060e4912101d122e19002e48002420002e18172249172845122021101a211218210c1621170019120019173801002430002c4800162000385c002e58001c2c003800003a73003c7400305c002844002038002034003263002046003e7800346400264000223c002034001e30001a2800407f00284f000a3200082a000822004280003668002e50002a5000244400244000182c001a2000101c000e18000a0c003608004204000804002a00002400000c00 6) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R0_pos0 : ckA 13 261 4 11 8 27 0xcb60ba609b608b60b760b750c740b7408740a6407640a540754065403a503750365027502540165015400a5006500a520a5306420643 [] [(6, 0, 21), (0, 8, 21)] [] (.LM 45 0x1200092001091001002024001220100025090021090e01001000000e0000201d101a1d082a01102201070c0100121c002a00001627002c54001c2c002e5800203800203400220000305f00326000244000223c001e30001a2800264b000a3200082a00081e00346400284c002240002a20001a1c000e18000a0c003408000804002800000c00 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R1_pos3 : ckA 11 1 2 9 8 13 0xa431943174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R1_pos1 : ckA 12 129 2 10 8 13 0xb431a43174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R1_pos2 : ckA 12 65 2 10 8 13 0xb431a43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R1_pos0 : ckA 13 321 2 11 8 13 0xc431b43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R2_pos3 : ckA 11 1 2 9 8 41 0xa4319431543173216321532115310531a9409840794069409540a8309830793078306830a530953085308430a520952085207520652084207420642054208320432018301430083004300832083304220423 [] [(36, 3, 0), (3, 37, 0)] [] (.L 80 0x1c1c290038380038281c14391c16291c102900382c0038201c1e2d1c2a2100383c002a201c163d1c182d154021004054003830202c551c20310040580038402004591c18411c1a31003834002c080236592032551c2235164209003854004208004487004688003a70001420003608003c77004c8c003e7800366800406400346000326000305c002e5000284c002234002030001a30001e2c00182c001c28001628002624001a2400142000121c001018004e9b00224300223f00223b000a1e00081a00509c00407c004258003658003254002c54003844002444004020000a0c004008005004000804004200002400 10 28) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R2_pos1 : ckA 12 129 2 10 8 108 0x7a91ba31b931a9318a3189316a316931a5319531b431a4319431743164315431b521a5216521b4219421842164215421b321a321832173216321532143211a41194115411a311531143115210a41094105410a31053104310521ba90ba40b940a9408a406a40b540a54095406540b930a9308a3089306a306930b530a5309530b430a43094305430b520a520952085206520b420a4209420842064205420b320a320932083206320532043201a40194015401a301930153014301520142013200a4009400930053004300520042003200932093304220423 [] [(79, 3, 0), (3, 80, 0)] [(0, 12, 15, 0, 4, 15), (79, 0, 15, 81, 0, 15)] (.R 1343 0xd38000d35c00bb3c00d2dc009edc0084b8007ab800bcb4006eac00bc98009e98009c9800bc94009e94009c94007694007294006e9400d28400708400bc80009e80009c80006c80005680006c7c00567c009e6c00826c005c6c005a6c00bc6800886800786800766800825c00705400445000444c004c48004a4400863c00823c00283c00263c00863400823400823000c20c00c00c00ae0c00980c0070080018005707a56907812d9f79269f79259f79209f791a9f795d9d3d37353d0d1f0d058b05047f050d1f050c1f050484fd4504e16942dd4f40dd4504b94204b93d04b94f34b53734ad4f34994e34994f22993b4095394095374095373e954f34954e34954f32954e32954f2295374091373e914486893c86893886890534894e6e85436e85416e85386e856944853940853b6e81396e81366e814f34814e34812b3481366e7d37407d2b347d2b327d2e82714f346d41346d2e346d2d346d446a693c6a693b6a695e5a694f5a694e5a69415a692e5a695e5869387c5d413a5d374059436e55386e55396e51254c5140225122225122204d262249254c454044452b444143823d413a3d383a3d143a3d133a3d43003d41003d201e35416e2d4112211a6a1561d60d60d60d57d60d4cd60d254c0d26220d385c09215c092b7a05151e054582010c1e0100bf4400d54000bb38008b040084fc00d2dc00bcb0007aac00d288008888008688006e84006e80008274008270009e68009c68007668006e68006a68005a68005868005668009e64009c64005664007c5c006e54006e50004c50004c4400444400444000563c00403c003a3c002a3c005634006e2c008224007e1000d60c005c08001e0069d19d6bc18569d1812cab793887792e83792d83792c83796bc15d5e974d69074d5e97496807495fad456a07415eab3d5bab3d5aab3d57ab3d4cab3d06ab3d5d9d3d5c9d3d19353d26073d25073d19073d5eb9395db9395da93919353919073955ad316b97316897315597316bc12d68c12d5ebf2d68af2d60af2d55af2d53a52d53992d52992d4f9d192e051560af1151ad11618b11588b115eab0d058b0d2e05095eb9054587053987051735054505054200fd4404f52e04f50004f5416ee5006ee5457ae14f60dd6940dd3772c14268b90268b93d64b54e00b54100b55572b14100b15eb8ad5c82ad1a54ad1954ad0d1ead3d04ad43009d41009d396e99384e994f22994e0099430099410099384e95394c95374c954f34954e0095410095384e91374c91264e896906894400894300894100890268853c4e85384e85344e852e4e85254c85244c853940853740853b6e81396e81386e81366e813d6481325a813b4c81394c81374c81324c812d4c810f4c810d4c81244a816934816834810d1e814f14814e00814300814100812b0081386e7d364a7d37407d68347d43007d41007d2b007d386e7537407541347541007567d0714100712e4e6d2d346d3b6e694f5a694e5a69415a692e5a692c5a69374c692d4c692b44693530694f06694e06692b44652a3465223465003a5d3e345d203a591f3a59384e552742553728550f2855396e51386e51394c51374c510f4c511d46513740512640512540512340514022512222514f145143005141005140005122204d2622494044452238452634452534452234455e06454f06454e06452b44412238412234411c22411a2241002241001e412b543d2b443d15423d2b3a3d2a3a3d213a3d203a3d153a3d143a3d133a3d003a3d2a343d22343d222e3d202e3d1d2e3d1a2e3d222c3d1d2c3d381a3d43043d41043d2b043d387a35261e354304354104352b043541003137142d374c293740292640294f12294f06254106251c1221410621003a1d1d2c1d58b6190b1019387a154304154104154100113f001122001167d00d66d00d60d00d6ba00d53a00d52a00d599e0d559e0d4e9e0d439e0d419e0d254c0d2b440d06100d5fae096198095798094186092e82092b8209448a05387a052b44052b3a051f3a05003a052234051d2c051a12051a10051710050910052206054e8c014586014486013c8601028601458201378201028201396e013d6401325a012c5a010c5a01045a01214e01394c01324c01204c010f4c011f4a011d46011746011f40011d40011740011440011340011138013d040100ad100084fc0088f40088f00088ec0088e40088e00088dc00841000160c00880800840800880000840000971300930b002a2f00c33000b13000af3000ad3000a53000af2c00ad2c00a52400af1000ad10004254004c48004c44004244004c3c00423c00422c004c0c00ae0800c15c00bf5c00bf5800c14800bf4400c13000bf2c0087000086f00086e4005a98005484005a6c005a68005468005a5800162000122000b61800b418001c1800100c00c00800be08008608001004005a00002023001c1b00d78000c78000c57c008b0c00890c00b9040087040086f00086e40086e00086dc0082dc0082b80082b4006eb40082b0006eac006ea800869c00829c008698008298006e98008294008088008084006e84006e80006e54008050003844002e44002e4000863c002e3c002e38008634008230006e2c002e20008614008210008608008208006808008600008200008000006e0000950f009107008f0300cb8c00c98800cf8000cd7c00c36800b76800d15c00c15c00b15c00bf5800af3000ad3000ab3000ad2c00ab2c00a928009d20009b1c009d1800ad10009cdc0082dc0072dc0084d00068cc007ac80066c40064c4009cb40072b0009eac0082ac0056a8005aa4009c98007698007298006498009c94007294007888007088004e84004484004c80004280004a7c00427c00407c00d07000ce7000cc70005c7000567000447000bc6c004e6c00386c00bc68004c68004468003a68003668004a64004464003464006a60003c6000445c003a5c004a58004458003a58003a54003a50002e4400b61800b41800ae1800aa1800b60c00440c00320c00ae0800560800b604009c00005600004400004200004000003e00003a00003800002e0000cf9700cd9300b36e00b36a00a95e00a95a0074e7005ec60050ae0050aa0050a6003a8a003a86003a82003a7e002c72002c6e002c6a002c6600d19c00d19800d18000d57800bd7400bd7000bb7000b56400c15c00bf5800bd5400b75400b55400b15400af5400ad5400bb5000b95000b35000ab5000b93c00b93800a93800b93400c33000c13000b13000a73000a53000c12c009520009d1800911800c11000bd0c00b9040076e800bce00078d8005eb00058a4004c94004c90004a90006c80004a80004680004678004674004274004074003e74003c7400d07000bc6c00bc68007c68005868005268004a68004868004068003e68003a6800346000465c00445c00405c00345c00305c007a58006e58005058004458003a58002e5800bc4400384400344400863c00703c00343c002e3c002c3c00bc0c00b80c004c0c001e08008a04007a0400c17f00c17b00c17700c173008b32007f1a004c97004c93004c8f001246000e3e00d5a400d3a000d39c00d19c00d59800d19800cf9800cb8c00c98800d78400d78000d38000d18000cf8000c78000c38000cd7c00c57c00d57800bf7800bd7400bd7000bb7000d36c00d16800c36800c16800b76800b56400d36000c36000b76000c15c00bf5c00b15c00bf5800bd5400b75400b55400b15400af5400ad5400bb5000b95000b35000ab5000d34c00bd4c00b74c00b14c00d14800c14800bd4800b54800a74800ad4400d74000bd4000a74000a54000bb3c00b93c00b73c00b53c00b33c00af3c00ab3c00a73c00a53c00a13c00b93800a938009f3800d73000d13000c33000c13000b13000af3000ad3000ab3000a73000a530009f3000c12c00bf2c00bd2c00af2c00ad2c00ab2c00a72c00a52c00992c00a92800a524009d20009520009b1c00b918009d1800911800c31400c11400b11400991400c31000c11000bf1000b11000af1000ad1000a310008b1000bd0c00ab0c009f0c008b0c00890c008b0800b904009f04008b040087040087000083000084fc0082fc008af40088f40088f00086f0007af00088ec007aec0078ec0076e800aae40088e40086e40082e400bce0008ae00088e00086e0007ce0007ae00078e00072e000d4dc009edc009cdc0088dc0086dc0082dc0076dc0072dc0070dc0078d8006ed80088d40078d40076d40084d00068cc0066c40064c4009ec00072c0006ec0009eb80084b80082b8007ab80070b80068b8009eb4009cb40082b4006eb40064b4005cb40082b0005eb0005ab0009eac0082ac007aac0070ac006eac005cac006ea80056a8005aa40058a400869c00829c00789c00709c00689c005c9c009c98008698008298007698007298007098006e98006498005a98004e98009c94008294007094006e94006c94004e94004c94007090006e90004e90004c90004a90008088007888007088005688004e88004c88008084007284006e84005484004e84004c84004a8400488400448400d28000d080006c80005680004c80004a8000488000468000428000d07c00ce7c00cc7c00567c004a7c00487c00427c00407c004678005674005474004674004274004074003e74003c7400d07000ce7000cc70005c70005670004e7000447000bc6c005a6c004e6c00426c00386c00d26800d06800bc68007c68006a68005868005268004c68004a68004868004468004068003e68003a68003668004a64004864004464003e64003464006a60003c60003460007c5c00465c00445c00405c003a5c00345c00305c007a58006e58004a58004858004458003a58002e58006e54004454004254003a54008050004a50004650004450004050003a50002a5000444c00404c003a4c004c4800364800bc44004a44003844003444002e44002844002444003840003440002e4000264000224000863c00703c00343c002e3c002c3c002a3c00283c00263c00203c002e38002038008634007a34007034001e34001c34008230005a30001e30001c30006e2c00442c00422c004028002828001628003824003424001424003820003420002e20001620001220002c1c00101c00b61800b41800b01800ae1800aa18009e18001c18001618001018008a14008614007a14007214007014006a14001c14001a14000e14000c14008410008210005a10000c10000a1000d60c00d40c00d20c00d00c00ce0c00cc0c00c20c00c00c00bc0c00b80c00a00c009e0c004a0c00380c00360c00340c00320c00280c00220c00160c00140c00120c00100c000c0c00c20800c00800be0800b00800ae08009808008a08008808008608008408008208007a08007808007608007208007008006c08006808001e08001a08000a0800c20400b60400b004008a04008804007a04007004003404002e04002c04001e04001204001004000e04000c04000a04000604009c00008c00008600008200008000007e00007a00007800007200007000006e00006400005c00005a00005800005600004e00004c00004a00004800004600004400004200004000003e00003a00003800002e00000400 0 12 15 0 4 15 (.R 779 0xd36c00b09400b09000b42c00b40c00ae0c00d00000ce0000cc0000b40000b000009e0069076d618895588895584895443e9558069558049558009558b6915b709144727d5a0c2d5b560d5b0c0d5a0c0d580c0d570c0d25880958b6014f8c014f44016738016638014f38015b28015b0c015a0c01580c01680601670601660601610601060601009f180088e400b6e000b6ac008894009e8800ce7000cc70009e7000b650008650001618000c0c00b600009e0000060000036d46b93d00073d443ee54428e54404e55b0ce15b02e15b0cad5b02ad444895610695440095446e915b02914f82894f068944707d678271668271675c71665c714f0671438251438051447051434c514022515b025106822d41442d06002d2b7019381c192b1c19410a19380a19000a192b02194172153872152b380d22380d06380d393e093928091488052b70052470051470051410055fac016088015788010572010170016844010b44010344013942016838010338015b020100703800701800701400700400b93c00cf0400cd040087000088e00072e00088dc00ceb800ccb800869800889400889000709000d08800828800728400887c00727c00707c00487c00d070003e6800885000825000725000804400703800563800b42c00822c00442c00282000721400b40c004a0c00440c00380c003e0800280800700400560400ac0000a2000088000002004c07a12e079d2e079969b16d69a76d68b36968a56968076569ab6169a76169075569074d6807495c073d144505670705660705434301114301443ee1013ee14442dd6756b96656b966d4ad6770ad6670ad6706ad6606ad434299434099447095443e95610295443e91383e91383491414e89414289680689448685398685414e85443e8541008540008543428139867d44787d44767d44707d43427d38347d6806716706716606711f7069398651447851447051432a513820392b20395a062d41062d22062d06062d41002d1406211c1019394c155b9e0d5a9e0d599e0d579e0d539e0d529e0d4c9e0d229e0d069e0d2e820d25820d1c820d2e420d25280d1f78091478091f76092572091f4805383e05252c05242c052b06053800052b00055f88015788015688015188014442010b4201032801011001005c8400cee000cce00088e000d4ac00829c00888400868400808400787c00767c00707c007068004a58004858008654007850007040005640003820003818004c1400aa0c009e0c00820c00560c00420c00280c00720800420000100069075569074d68074906293d21830d038705218301054ce54444e1673ee1663ee1443edd6abcad5e70ad0370ad41429d058a99383291444e85434e853c6c7d3c4a7d384a7d3b407d38327d068271060071385669385665256e59246e59434e554444513c4451381e412b1e412b703d1c8221410c2126041555bc0d53bc0d52bc0d4fbc0d43bc0d38bc0d2ebc0d25bc0d21bc0d14bc0d1f6c09394c09144c0960ae01618a01608a01588a014c8a01018a01218201068201062801080e016104014c040100d57800bd0c00cce00078d80070ac00889c00869c008a98007894007094009e8800888800788800888400828400768000ce7c00cc7c00887c00787c006e5800703c005638008218005618003818002818004c1400bc0c005c0c00420c006c08004c08004a0800c20000c00000be0000b00000ae00009800008a00000e0000040038d19d1fd19d38d1991fd19938cf9900058500058100057d6aa179149f791445796a077900056100055d0005310005155e450d6840e16740e15e06e14440dd3c40d95e36b90336b95e44ad3840ad0640ad44449d43449d43429d4570994344994540994322994504993c4095384095024095383e955e2295380095384091383e913800914486893c86895e4e894f4e894f42894434893c34895e06893c00895e4e854f4e85414c854344854440854140854478813b78814570813c7081414c8143348145048168407d44407d3c407d38407d43327d38007d0682714f4e715e066d4478694344693c4069434465383465375a594344553c70513c40514322514344455e06453800412b0041382e3d381a3d38003d2b1a39380a393840352b4035200a35411c19410a19380a19200a19140a19000a1941861526701520701514701538401521bc0d1bbc0d5ea00d43440d2682092070091470093640091440093828050586013c4001024001070a0100bd4c00bd4800bd4000bce0008ae000bcb800d4ac00bc9c009e9c008298008294006e9000868800bc8400d08000ce8000888000788000708000bc6c00706800705c005a5800bc50009e5000705000bc44008238004034008614008214007014004014004008007000002000000a0038d19d20d19d2e9f79279f79219f791b9f79149f79119f792e83795e9f4d5e9f495e9f415e9f05455ce15e42e15e40e10240d94f4eb95e9ead6a6ead3840ad4f429d434099414099414095413e95373e914370895e4c85438281447a813c7a813c4c81384c81024c816842813b6e7d396e7d4f82714f426d38446938226938446538225d38005d2d7a59373e593c4c51384c51024c514f22514300514100514000513800515e4a45384445384441380041412039207a35410819207a154370153844154108151c820d38440d207a09384405380005108201057a013844013d4001102e01082e01012e0110260100bd3c00d0e000cee000d4dc008ab8007ab400bc9800789800709800bc9400708800d08400bc84009e8400bc80008280007a8000827c006e7c009e70008270005c70009e44008240004414008210004c08004008002e00002800002600000c0037d3a938d3a121d3a138d39d269d79259d79219d79209d79119d7969af6169c15d5ebb3d6942e14584b93d5cb50d1ead4f429d3c42993842990242993840995e3499396e955e4c95384295383e955e3495384291383e913c42893842893c70854f6e854f4c854e4c854f40854e40855e56814156813d56814f4c814e4c813842815e34813b6e7d396e7d366e7d41567d3b4a7d394a7d374a7d38427d4f36714136712e36715e5c6d4f5c6d415c6d5e5a6d4f246d4476693c7669382a514f4c494f22494f4c454e4c454f4a454e4a45412e41411e4141863d2b403d382a3d411a3941183941863522081541001122001157c00d4cc00d217009205609382a05141e05178201144401134401131e01060801050801000800 79 0 15 81 0 15 (.LM 34 0xc00060b40160ae0160980100b40000ae000098005ad0014cd0015ac2014cc20157be01614a014c060100d16800d13000c29400980c00c20000be0068d36969b76969076968076968073161b0954cae0d60ce015fcc0161b0015fa2015848015a160100a200 0))) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R2_pos2 : ckA 12 65 2 10 8 106 0x8a91b931a9318a3189316a316931a5319531b431a4319431843164315431b521a52195218521652194218421742164215421a321932183217321632153211a41194115411a31153115210a41094105410a31093105310521ba40b940a9408a406a40b540a54095406540ba30b930a9308a3089306a306930b530a5309530b430a43094305430b520a520952085206520b420a42094208420742064205420b320a320932083206320532043201a4019401a3019301530143015201420132009400930053004300520042003200932093304220423 [] [(77, 3, 0), (3, 78, 0)] [(0, 11, 15, 0, 4, 15)] (.R 1483 0xc2ec00acdc00a4dc00bab80082b4007ab400bab000baac00baa000ba9400989400969400ba90009890009690007690007290006e9000ba8800828000708000ba7c006c7c00547c00ba78006c78005478006c7400666400ba6000ac6000a86000a46000a260008a6000866000786000766000ba5c00ac5c00605c005c5c00565c00ba54007e54009c50005a5000704c004248004a4400484000464000243800303000c00c00be0c0070080016003bc5852eb9752e9b752c9b752b9b75289b75259b75249b75229b751f9b751e9b75189b75179b75159b753799591f99591899591799593799491f994918994918974514d3393731311897155faafd4404e14140dd4c3edd4128dd4d30b94d2eb94404b54104b53d04b54d30b14d30ad4d2ead4d3ea14d30954c30954b30954d20954c20953b3e91393e91373e91373c914d30914c30914b30914d2e914c2e914b2e914d20914c2091373e8d373a8d4d30894d2a894384853c8485388485053085426e813f6e81386e81414a813b3e814104813b6e7d396e7d366e7d56307d52307d4d307d4c307d2a307d366e79373e794d30792a30794d2e792a2e79366e75373e75337e693330655f6a61546a61436a613d6a613c6a613b6a615e58615d58615558614d58614c58614b58614158613358613d54610c2a6156305d30305d2e305d2b305d3f3655373e512d0451426e4d386e4d212049252045454a41244a41234a413230410c1e410c2a3d123639186a31186a1560d20d5fd20d385a09205a09135a09131c05447e010b1c0100bd3800aafc0088fc00c4ec00b8b800aab000aaa8007aa8008294008684008484006e8000c27c006e7c00ba78007e6c007e6800ac6000aa6000a46000a260009a60009860009660009460007660006e60006a60006460006260006060005c60005860005660005460009a5c00985c00965c00545c009a5400d250006e4c004a48007640006e40004a40004240003638002638002a3000d20c005a08003008001c003b878931a9853c87853b878533878532878569bf8117cd7d3b957d35957d3c877d3b877d30877d15c37517b7753087752c7f752b7f752855752e7f7117cf6d3c875d3b875d1707592c055518055561bd513505515ea9455ea9391481395da73515813517313525073524073517073517313125073124073117073117312d17072d3b05291805291801151001153705112d051162bf0d61bd0d5dbd0d5fab0d5da90d57a90d60890d3b05053705052d05052c05052001054e9f014d9f011583011483015db6fd5cb6fd5c84fd4484fd1530fd5504fd4404fd5e04f55504f55404f54304f54104f52d04f50004f54168f14166f14164ed6202ed447ae15474dd5272dd4c5edd4158dd3c7ad13b64cd3772bd5c58b95c56b93f56b93f00b94166b50266b51458b55c84b15e7eb1427eb14162b13d62b13362b12e56b15c4ab14b00b14200b13f00b15c84ad427ead4200ad3f00ad5db6a95b7ea91852a91752a95504a94404a93d04a9420099396e95384c954d20954c20954b00954100953f0095384c91394a91374a914d30914c30914b00913f0091374a8d36488d4d20894300854200850266813c4c81384c81334c812d4c81244a813b3e81373e81323e814128813b6e7d396e7d386e7d366e7d3d627d32587d31587d30587d3b4a7d394a7d374a7d324a7d314a7d2c4a7d23487d41287d56147d52147d4d147d4c147d61027d5f027d41007d3f007d2a007d386e79364879373e794d30794128796102796002795f02795d02794200793f00792a0079373e75386e6d25446d373e6d3f306d582a6d572a6d3f006d3f0069334c653b6e614d58614c58614b58613f58613358613258613158613058612e58612b5861025861454a61374a61324a61314a612c4a612348612a4261223661352c610c1c616106615f06615606615206615106614d06614c06614b066130485d2e485d2b485d2a425d29305d21305d41285d0036554128554d20554d1055387a512036511f36511e365154045169025102664d384c4d334c4d2d4c4d26404d1f404d37244d0e244d386e49374a490e4a491b4449373e49253e49223e492120492520451b20453b6e41325841374a41324a412c4a412236414534412134412530412430412330412230412130411f30411b3041222a411b2a41221e411b1e416106415f06415606415106414d06414c06414b0641222a3d1b2a3d1340392036391336391236390036391b2a39182a391b2839151c315612295212294d12294c12295606255206254d06254c06254d062100361d1b281d387a1521001161ce0d5fce0d699c0d569a0d529a0d519a0d4c9a0d4b9a0d244a0d5eaa0958aa095594095494095486093f84092d7e092c7e092a7e0969be05438805387a051f36051e36050036052130051b28051812051810051510050910052106054b8a014484014384013c8401028401447e01027e013d62013158012e58012b58010b5801045801204c01314a011f4a01184a010e4a012e48011e48011b44011544011e3e011b3e01183e01153e01123e011034013d040100a90c0086f40086f00094ec0086ec0086e00094d40082d00086cc0086c80086c000826000825000860800820800860000820000930f008f0700c12800ab2800a92800ab2400a92400a11c00ab0c00a90c009f0000aaf400a8f400aaf000a8f000aaec00a8ec00a8e800a8c800a8c400a85000404c004a44004a40004040004a38004038004a0c00aa0800a80800bf5400bd5400bd5000bf4000bd3c00bd3800bf2c00bd2c00bf2800bd0c00bf0400befc00bcfc00bef400bcf40084f00084e400b89400589400528000586000526000585000122000b41800100c00be0800bc08008408001004005800001e23001a1b00d37c00c57c00c37800c37400b90800890800870800b6fc0084fc0084f00084e40084e00084dc007edc007ecc007eb8007eb40084b0007eb0006eb00084ac007eac006ea4008498007e94006e94007e90006e80006e7c006e4c003440002a40002a3c002a38002a34002a20008408007e0800660800c40400c204008400007e0000910b008cff00c98800c78400cd7c00c16400b56000b36000b55c00bf5400bd5000bb4c00ab2800a92800a92400a32000971800a31400971400a90c00aaf400a8f400a8f000a8ec007edc0074dc0072dc00a8d40082cc0082c8007ac80066c80082c4007ac40066c40078c00064c00062c00096b0007ea80054a4009aa00058a00054a000b894009694007694007294006494006294009690007290007884007084004c80004280004a7c00407c004878004078003e78004674003e74003c74008a68007868006668004268004c6400346400c26000bc6000ba60008a60004a6000426000366000ce5c00ba5c00b65c00485c00425c00305c006a5800385800c25400b05400ae54003654003650003e4c00364c003648002e40002a4000b41800aa1800aa1400420c002e0c00aa0800a80800540800280800b404009600005400004200004000003e00003c00003600003400003000002a0000cd9300cb8f00ad6a00ad6600ad6200ad5e00a35600a35200a34e0074e7005cc2004eaa004ea6004ea200368600368200367e00367a00367600286a00286600286200285e00cf9800cf9400cf8400cf7c00bf7400bb7000cf6c00bb6c00b96c00bf5400bd5000bb4c00a94800bd4400b74400ad4400a54400b72c00a32c00c12800bf2800911800a314009714008d1400bf0c00b90800b6fc00bef000beec0076e80078d80060b800b8ac0060ac005cac0060a00056a0006090005c90004a90004a8c00488c004888006c7c00607c00487c00447c004470004a6c00446c00406c003e6c003c6c00386c00bc6000ba60006060005c60005660005060004860004660004460003e60003c6000366000ba5c00b65c003058004454003e54003054002e54002c5400a850007a50007050006e50004e50003650002a50003440003040003038002a38002838004a0c008804007a0400bf7b00bf7700bf7300bf6f00892a007d16004a93004a8f004a8b001242000e3a00d19c00cf9800cf9400c98800cf8400c78400c58400d38000d37c00cf7c00cd7c00c57c00c17c00c37800c37400bf7400bd7400bb7000cf6c00bb6c00b96c00c16800c16400bf6400c36000bd6000b56000b36000c35c00b55c00b35c00b15c00b15800af5800bf5400bd5400b15400bd5000bb5000af5000bb4c00ad4800a94800bd4400b74400ad4400a94400a54400bf4000bd3c00d33800a938009f3800ad3400a73400a53400a334009f3400ad3000a530009b3000b72c00a32c009b2c00c12800bf2800ab2800a92800ab2400a92400a32000a11c00971800911800a314009714008d1400c11000bf1000951000c30c00c10c00bf0c00bd0c00bb0c00af0c00ab0c00a90c00890c00b90800890800870800bf04008904009f00009d00009b0000830000b6fc0088fc0084fc00bef400bcf400aaf400a8f40094f40088f40086f40082f400c2f000bef000aef000aaf000a8f00086f00084f00082f0007af000c2ec00beec00aeec00aaec00a8ec0094ec0086ec0082ec007aec0078ec00a8e80076e800a4e40084e400a8e00088e00086e00084e0007ae00078e000a8dc00a4dc0098dc0088dc0084dc0082dc007edc0076dc0074dc0072dc0070dc0078d8006ed800bed400a8d40094d40086d4007ad40078d40076d40082d0007ad00078d000c2cc0086cc0082cc007ecc0078cc0076cc00c2c800a8c80086c80082c80076c80066c800a8c40082c40066c400bac00064c00062c00098bc0072bc006ebc00b8b8009ab8007eb80060b80082b4007eb4007ab40070b40066b4009ab00098b00096b00084b00082b0007eb0006eb00066b00064b00062b00060b0005cb0005ab0009aac0084ac007eac0060ac005cac0058ac007ea8007aa80070a80066a8006ea40054a4009aa00060a00058a00056a00054a0008498007898007098006698005a98009694008a94007e94007694007294007094006e94006494006294005894004c94009690007e90007090006e90006c90006090005c90005690004c90004a90006e8c006c8c004a8c00488c004a88004888007884007084005484004c84007680006e80006480005280004c80004a80004880004280006c7c00607c00547c00507c004a7c00487c00467c00447c00407c005478004878004678004078003e78004674003e74003c7400447000b06c00ae6c004a6c00446c00406c003e6c003c6c00386c008a68007868006668004268004c6400346400c26000c06000be6000bc6000ba60008a60006a60006060005c60005660005060004a60004860004660004460004260003e60003c6000366000346000326000ce5c00cc5c00c05c00be5c00ba5c00b65c00485c00465c00425c003c5c00305c006a5800385800305800c25400ba5400b05400ae54004454003e54003654003054002e54002c5400d25000a850007a50007050006e50004650003650002e50002a50006e4c00424c00404c003e4c00364c004448004248004048003e4800364800264800c244004a4400264400c24000c04000be40004840004640004440003e40003640003440003040002e40002a4000244000224000363c002a3c00203c003038002a38002838002638002438002a34006a30002030001e30001c3000582c001c2c003e28003024001424003020002a2000122000281c00101c00b41800aa1800aa14007a14007014006a14001814000e14000c14005810000a1000d20c00d00c00ce0c00c20c00c00c00be0c009c0c009a0c00480c00300c002e0c00200c00140c00120c00100c00c00800be0800bc0800b20800b00800aa0800a808009408008808008608008408008208008008007e08007a08007808007608007208007008006e08006c08006a0800680800660800280800d20400c40400c20400c00400be0400ba0400b404008804008604007a04007604007004003004002e04002a04002804002004001c04001204001004000e04000c04000a04000604000404009600008a00008400007e00007c00007a00007800007000006200005c00005a00005800005600005400004c00004a00004800004400004200004000003e00003c00003600003400003000002a00000400 0 11 15 0 4 15 (.L 756 0x60b45d5a3c5d00b47800c05c1731815aae795786794370795a04795a02796094614a4a616020614a20614a046160b25d5aae5d60865d57865d433c5d60045d5a045d59045d4abe416094414a4a4159be095ab00959b0091e72091e7009593c09183c09173c095826095f20095a0c091e86051e70051e040500700800700400af0c0086e000949400b47800b278008678007278007078003c6000b45c00b25c00b04c00be4000b008003c08002e08002608000c08007004183d811eaf6917af691eaf6517af6513af6157410d573d0d433ce1013ce14abe95438481433c8157248160be793984795f8279577879437879417879577679437679437079424079383079592e794128795f04794104796002792570611e706160026160be5d59be5d5f825d5f785d57785d43785d41785d5f765d57765d43765d41765d3c3c5d3b3c5d023c5d41285d60025d1e465117465157244d02244d58224d57224d57784957004958c24557c2455836456120455720455faa4157784157764161664161644160024160be0959be0906aa091384095f82090182091e78091278091e76094272095f4a09583e095f300941be051870051e4605184605174605104605383c0523280538000557a80154860154420143400101100100bf0400aef000aeec0086e000c2cc00be9400a88400ae8000868000848000b07c00be7800787800767800707800b06c00be6000706000be5c00465000844c00784800c24400c24000aa4000784000764000644000aa1800720800400000100010a9851e3f7d17317d17217d1fad6120a95d00435d063f55207f095f3f055f3105573cf11040ed573ced4342e1613ecd6130cd1040c95faa955f88954a88955f3e955f30955f04955504954a049557a885548685577085547085327681434c81424c815faa7d58aa7d61787d61647d5f607d614a7d5f307d58307d3848793b3e793c3a795f3079382e793c6c7558306d582a6d5faa6158aa616178616162613854615f206138545d583055236e51424c4d3c4249572049570049614a451b4a455faa415f8841337841446e41326641614a41544a41444a41614841554841443e413c34415530413330415504414a04414404411e6c09394a09018801207e01577001547001080e0100c2f000aee000a8e00088dc0078d800c2c800c2c40070a800869800849800c29400aa9400a89400949400889400c29000aa9000709000a88400868400788400a880008680007e8000768000648000ac7c00aa7c00887c00827c00767c00667c00607c00ae78008678007878004a6c00786800b06000aa60006660006e5000ae4000a840009440007840006640003e18006c08004a08002008008800000e0010ad5d38a95d20a95d1ea95d1fa55925bd5524bd5510055510a3511fa949100529000511613ef16130f1543ee14440dd4404dd3c3ed96130cd613ec96130c96158c56130c5614ab16130b1383ea94342994242994240995f7e95557e95447095613e95543e95443e955530955420955504954a0495440495557e91614a915e4a91613e91383e91613c91383c915530913800914384853c84855430854330853c30853c0085576e81546e813f4a81424281543e81443e81433e813f3e813b3e81323e815f787d55787d54787d43787d3b787d33787d30787d44707d3c707d33647d3f4a7d58307d55307d5f047d55047d44047d41047d433e793c3e79383e79573679422e79380079366e7537467525706d57206d3c30693c006958bc6155bc615478614378613378615f60613c3e615e04615504614a046142425d38305d37585142424d3c70493c3e49337841024a415444413c3e411f0a191f7015257e091f7009383e09373e09363e09133e095e30091030093824053c3e01023e01070a010088e000aedc00a8dc00bec000c29400bc94007e9400c29000bc90007e90006e8c00a88800848400888000c27c00a87c00867c00787c00707c00647c00c27800a878006c7400ae6c00706c00c26000bc6000826000706000585000ae4800704800ae4000ac4000a84000a240007014003e08003008002008007000000a0032a98531a9852ca98525a98524a9851fa9851ea98518a98530bb7d25a97924a97918a9791ea95d17a95d12a95d10a95d37315d109959177751373151109745108b45445ae1443edd023edd573cdd543cdd023ed95430c95430c55430b1383ea93f3e955430953f3e913f3c91543091542e91373c8d373a8d543089542a89427085445a81443e814404815f7a7d557a7d547a7d447a7d437a7d417a7d3c7a7d327a7d3c4a7d384a7d024a7d56407d52407d54307d3b6e79396e79573079543079572e79542e79542879364675373c7557306d572a6d38286d5e7a61557a614a7a61417a61416e61024a613842613d3e61023e6138206138425d572e55542e555428552c7a51373c513c4a49384a49542049380049024a41384241333441543041550a411f7a153842151018151f7a09373e09203e09384205380005057a013842013d3e01082a01012a010082dc00bac00088b400a8b0007ab0007894007094006c8c00708400ac8000a48000a87c00887c007e7c007a7c00a878007e78006e7800666800ae6000a86000ae5c00a85c00865c00785c00765c00a850007050009840009640008a40002030004214004a08003e08002a0000240025977d18a37925977924977918ad6118ad5d17ad5d1ea95d18a95d17a95d2cbb5125bb5124bb5122bb511fbb511ebb5118bb5117bb5115bb51149d51188b454140dd5d5cc15d56c15d50c15d30c15d2ec15d2eb94482b53d5ab15d30b15d2ead3c4095384095024095383e955d30955d4a913840915d3c91383c915d3091363c8d363a8d5d30895d2a893c40853840854482813c7081566e81526e815d547d55547d44547d3f547d3d547d33547d38407d5d307d56307d52307d3b6e79396e79366e793f54793b4879394879374879384079363c7538406d3332696176615576615476614376613c76613376616006615f066154305d43305d3c305d3b305d385a513840513826494c4a414b4a414c48414b48412348412248414530413b30416006415f06411030312108152100112070091370091f5409382605121c05157e01124201050801000800 23 96)) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_R2_pos0 : ckA 13 321 2 11 8 110 0x8ba1ca41ca31ba319b319a316b316a31b531a531c431b431a43184315431c5216521c421a4219421842174215421b3219321832173216321532143211b411a4115411b311531143115210ba10b410a4105410b31053104310521cba0cb40ca40ba409b407b406b40c540b540a5406540ca30ba309b309a307b306b306a30c530b530a530c430b430a4305430c520b520a52095206520c420b420a420942064205420c320b320a32093206320532043201b401a4015401b301a30153014301520142013200b400a400a30053004300520042003200a320a3304220423 [] [(83, 3, 0), (3, 84, 0)] [(0, 12, 15, 0, 4, 15), (0, 85, 15, 0, 82, 15), (0, 85, 15, 0, 84, 15)] (.R 1349 0xd78800a6e000a4e00088b8007eb8008eac00c09800a69800a49800a29800c09400a69400a49400a294007a9400749400709400d68400888400728400c08000a68000a48000a280006e80005680006e7c00567c00a46c00866c005c6c00c068009268008c68007c68007a6800865c00725400445000444c004c48004a44004844008a3c00863c00283c00263c00722c00c60c00c40c00b60c009e0c0072080018006b078926a78125a78120a7811aa78138354d3835491aa32562b70d5c04e54f04e54704e55340e15240e15c04b94f04b94704b94404b93f04b962b6ad4788ad5c04ad4704ad5334995234995134995322995222993d40953a4095384095383e95533495523495513495533295523295513295532295522295384091383e91468a893e8a89398a89053489517085457085437085397085444c856b44853d40854404853d70813a70813770815334815234815134812b348137707d38407d2b347d2b327d2e867152346d43346d2e346d466c693f6c693e6c693d6c69605a695b5a69535a69525a69515a69435a692e5a693f566939805d433a5d3840594570553970553a70514222512b22512222510d1e5122204d262249494c45254c45244c454244452b44452b444145863d433a3d393a3d143a3d133a3d45003d43003d201e3539702d1a6c1563da0d62da0d5bda0d4fda0d395c09215c092b7e05151e05478601114c010c1e0100c35400b70c008f0c00b6b400d6ac00b6ac0088ac007eac00889800d68800a888008c88008a8800708400708000867400867000b66800a66800a46800a268007a68007068006c68005a6800566800a66400a46400a26400566400805c007054007050004c50007a44007044004c4400444400444000563c00403c003a3c002a3c00563400702c004c2800da0c005c08005608003408001e006bd5a56dc58d6bd5893e8d89398b812e87812d87816dc56d2d056d1a056d61b55560b14d19354d26074d25074d19074d19354926074925074919074960bf451935451907456d9d3d6dc53962b7392101251a012511012538051d2e051d62b71955b519638f19628f195c8f194f8f1960b1152e051121011160bf0d478b0d17350d5b050d47050d5b04fd4604fd2e04fd0004fd4f7ee5477ee55c0ae55362e15260e13876c53874c1446ab9026ab93f66b55100b54300b560bead5f86ad1a54ad1954ad0d1ead6b06ad5406ad6204ad5c04ad5b04ad4704ad4404ad3f04ad4400ad51009d45009d43009d3a7099394e99403499532299522299510099450099440099430099394e953a4c95384c95533495523495510095450095430095394e91384c91264e89254e896b0689540689460089450089430089026a85494e853e4e85394e85354e852e4e85254c85244c853d40853840852d4085442c853d70813a70813970813770813f6681335a812c5a813d4c813a4c81384c81334c812d4c810f4c810d4c81244a816a34810d1e815314815214816202815100814500814300812b008139707d374a7d38407d6a347d45007d43007d2b007d3970753840754334754300754300712e4e6d3d7069535a69525a69515a69435a692e5a69025a69494c69384c692d4c692b44693630696906695306695206695106692b44652a3465223465003a5d40345d213a59203a591f3a59394e552742552042553828550f28553a70513970513a4c51384c510f4c510d4c511d46513840512640512340514222512b22512222510d1e5145005143005142005122204d2622493d7045384c454244452b44454938452238452634452534452434452234452034451f34456206456006455706455406455306455206455106452b44412238412234411c22411a2241002241001e412b543d2b443d15423d2b3a3d2a3a3d213a3d203a3d153a3d143a3d133a3d003a3d2a343d22343d222e3d202e3d1d2e3d1a2e3d222c3d1d2c3d391a3d45043d43043d2b043d397e35261e352b0435394e2d27422d38142d397029384c293840292640295312295212292234251f3425620625530625520625003a1d1d2c1d397e150a021522001169d40d62d40d5cbc0d6da80d57a60d52a60d51a60d43a60d254c0d2b440d61b609639e095b9e09438a092e86092d86092b8609468e05397e052b44052b3a05203a051f3a05003a052234051d2c051a12051a10051710050a1005091005220605519201478a01468a013e8a01028a014786010286014884013f6601335a010c5a01045a01214e01334c01204c011a4c010f4c011f4a011d46011746011f40011d40011a40011740011440011340011138013f040100b518009d18008cfc008cf8008cf4008ce8008ce4008ce0008858008c08008808008c00008800009d1b009913002a2f00c73c00b93c00b73c00b73800b53800ad3000b71800b51800b6fc00b6f4004254004c48004c44004244004c3c00423c00422c004c0c00b60800c57000c56c00c36c00c36800c55800c35400c34400c53c00c50c008b0800c4fc008af8008ae8005a98005a84005484005a68005468005a5800142000122000bc18001c1800c40800c208008a08001004005a00002023001c1b00db8800cb8800c984008f14008d1400bf0c008b0c008af8008ae8008ae4008ae00086e00086b80070b80086b40070b40084ac0070a80070a4008a9c00869c008a98008698007098008a94008694008488008484007084007080007054008450003844002e44002e40008a3c002e3c002e3800702c002e20008a08008608006a08008a00008600008400009b1700970f00950b00cf9400cd9000d38800c56c00b96c00c36800b76800c16000b73c00b53800af3400a32c00a12800af2400a32400b51800b6fc00a2e00086e00076e00074e00088d4006ad0007ecc0068c80066c800a2b400a8ac0088ac0086ac0084ac0056a8005aa400a29c00a298007a9800749800669800a294007494007c88007288009284004e84004484004c80004480004280004a7c00427c00407c00c070009270007c70005c70004470004e6c00386c00c068009268004c68004468004268003a68004a64004464003464006c60003c6000445c003a5c004a58004458003a58004054003a54003a50002e4400bc1800b61400bc0c00440c00320c00b60800560800bc0400a200005600004400004200004000003e00003a00003800003400002e0000d39f00d19b00bb7a00af6e00af6a00af6600af620078ef0078eb005eca0050ae0050aa0050a6003a8a003a86003a82003a7e002c72002c6e002c6a002c6600d5a400d5a000d58800c17c00c56c00c36800c16000bf5c00bb5c00bf4400af4400bf4000c73c00c53c00b93c00c538009b2c00af2400a32400972400c51800c11400bf0c00c4f8007af000c0e4007cdc005eb00058a4004c94004c90004a90006e80005880004a80004680004678004674004274004074003e74003c7400c07000c068008068005268004a68004868004068003e68003a6800346000465c00445c00405c00345c00305c007e58007058005058004458003a58002e5800c044009044003844003444008a3c00723c00343c002e3c002c3c00c00c004c0c001e08008e04007e0400c58700c58300c57f008f3e008326004c97004c93004c8f001246000e3e00d7a800d7a400d5a400d5a000cf9400cd9000db8c00db8800d78800d58800d38800cb8800c78800c98400c17c00d97000c77000c57000bd7000c56c00c36c00b96c00c36800b76800c16400c16000bf5c00bb5c00b35c00c55800b55400db5000c15000b35000b14c00af4c00a74800bf4400af4400a74400db3c00c73c00c53c00b93c00b73c00c53800c33800b73800b538009f3800af3400ad3000a32c009b2c00a12800af2400a32400972400d72000c71c00c51c00b91c009f1c00c71800c51800c31800b91800b71800b51800ab18009f18009d18008f1800c11400b114009114008f14008d14008f1000bf0c00a70c00a50c008f0c008b0c009108008b0800870800910000c4fc00b6fc009efc008efc008cfc00c4f8008cf8008af8007ef800b6f4008cf4007ef4007cf4007af0008ce8008ae800c0e400b8e4009ee4008ee4008ce4008ae40080e4007ee4007ce40074e400a6e000a4e000a2e0008ee0008ce0008ae00086e0007ae00076e00074e00072e0007cdc0070dc008cd8007ed8007cd8007ad80088d4006ad00068c80066c800a6c40076c40070c400a4c00074c00070c000a6b800a4b80088b80086b8007eb80072b80070b8006ab800a6b400a4b400a2b40086b40070b40066b4005cb40070b0005eb0005ab000a8ac0088ac0086ac0084ac007eac0072ac005cac0070a80056a8005aa40058a400a29c00929c008a9c00869c00809c007c9c00729c006a9c005c9c00a298009298008a98008698007a98007498007298007098006698005a98004e9800a294008a94008694007294007094006e94005894004e94004c94007290007090004e90004c90004a90008488007c88007288005c88005688004e88004c88004a88009284008484007a84007084005a84005484004e84004c84004a8400488400448400d480006e80005880005680005280004c80004a8000488000468000448000428000d47c00d27c00567c004a7c00487c00427c00407c004678005674005474004674004274004074003e74003c7400c070009270007c70005c70004e70004470004e6c00386c00d46800d26800c068009268008068006c68005268004c68004a68004868004468004268004068003e68003a68003868003668004a64004864004464003e64003464006c60003c6000346000805c00465c00445c00405c003a5c00345c00305c007e58007058004a58004858004458003a58002e58007054004454004254004054003a54008450005650004650004450004050003a50002a5000444c00404c003a4c004c4800364800c64400c44400c044009044004a44004844004044003e44003844003444002e44002a44002844002444003840003440002e40002640002240008a3c00723c00343c002e3c002c3c002a3c00283c00263c00203c002e38002038007e34007234002834001e34001c34005a30001e3000702c00422c00d82800402800282800162800c62400c424003e24003424002824002224001424003420002e20001420001220002c1c00101c00bc18001c1800b81400b614008e14007e14007a14007414007214006e14006c14001c14001a14001414000e14000c14005a10000a1000da0c00d80c00d60c00d40c00d20c00c60c00c40c00c00c00a80c00a60c004a0c00380c00340c00320c00280c00220c00160c00140c00120c00c60800c40800c20800b80800b608009e08008e08008c08008a08008808008608007e08007c08007a08007408007208007008006e08006a08001e08001a08000a0800c60400c40400bc0400b804008e04008c04007e04007204003404002e04002c04002204001e04001204001004000e04000c04000a0400060400a200009200008a00008600008400008200007e00007c00007200006600005c00005a00005600004e00004c00004a00004800004600004400004200004000003e00003a00003800003400002e00000400 0 12 15 0 4 15 (.R 998 0xaa0055c201614a0100c29400c20061b695619c9561b601619c0100b694009c9400b600009c005bc4954ec4955b22954e22955bc4454ec4455b12455bc4255b1425272a0d5bc4014ec401624a0162280162220100c4940058940070b0004e5400c45000c44400b62800c4240ad96d3840b1383eb1629e952c407d274455629e514f7251629e455b0629629e254f28254f22255b06254f06254fb60d4f280d4f220d629e0100d82800282400280c00140c00282b00405000528000d96c009ee40070a4009e94005880004454009e50009e4400b60c002a0c009e001457896cb96d4f22e53840b162d2ad385aa54fc6954f22952c5a812d42812222554fc6514f22514fc6455242452242454f04454fc6255bb80d27420d21340d272a0d21220d15220d113e094fc601634a01114201005ab0005aa4005ab300d970005cb400d2ac005c9c00c694005a8400426800c65000c644007244004244003e44002a4400c62400b80c00c600005c006c157169d6ad63b8952d5c85114a7d21226963b8515c725163b845229045219045159045258a453956452b40452240452140451540455c3e455c28454f04455c72295c282963b8255c3e251f22255c14255c140d114a0963b8015c48012e420100b8e40070b800d6ac00b894009e94008a9400b890005c8400b87c00b850005650009044005644004044003e4400b828004a0800b8001141891185215cbce55c56e53842b95cbcad6b90ad4884ad5c28ad638c95628c95618c955c8c955b8c954f8c954e8c955c4895454095463e95453e956304956204956104955c04955b04954f04955cbc915e72912e44855cbc7d46747d45407d11407d5cbc512b86512b8a45208a454844455cbc29258c095cbc015e280100d720009108008ce800bce400bcac008aac0086ac008c94009088005c88008a8000bc7c00bc50008a50008a4400bc2800bc0020d3890003796b4321118515484309463ee94628e94604e95e0ce55c0ae54f04e55e02e55444ad4344ad4540ad5e0cad5e02ad4648954e00954600954670915e02912e8689484289540689454c815c8c7d46727d5c047d5e027d638c51628c515c8c514f8c51458651458451467251454c514222516304516204515c04514f04515e02515b8c454e8c45467045463e454628455e02292b7219391c192b1c19390a192b0219397415393e1522860d1f74091474091f72091472093a3e09393e093a28091f8c05148c052b72052472051f72051472050a720514140561b4015b8c014e8c010172015e020100723800721800721400720800720400c10c008b08008ce40074e4008ce0008a98008c94008c9000729000868800908400d28000b87c008c7c00747c00727c004a7c00487c003e68009054009e50008c50008650007450008444007238005638007414003e14003e0800280800720400560400140400b40000aa00009c00008c0000020025b585608b0d14450d454309114309463ee5013ee54642e16972ad454299454099467295454295463e95453e95630295463e91393e91393491434e894342892e4289488a85468a85434e85463e854800854300854200854542816934813a8a7d467c7d467a7d46727d45427d39347d5c0a7d5c047d6972691f7269488a552742554800553a8a51467c51467251452a516204514f0451467c45467a456302453920392b20395c0a295b0a291f7a151f6e153a4c151f7c09147c091f7a092574091f4805114805393e05252c05242c050a0a053900052b0005618c015b8c015a8c01558c014e8c01464201154201011001005c84004e8400c11400d2e4008ce400c0ac00869c00b494008c84008a84008484007c7c007a7c00727c007268004a58004858008a54007c50007c44007a44007240005640006e14004c1400141400740800900000420000100025b78525b76911b351218715604f156045156043152187091142f5054ce94644e5693ee5463ee16072ad4572ad6244ad43429d058e99393291627c89604e89464e85454e853e6e7d3e4a7d394a7d054a7d3d407d39327d395669395665257059247059454e55627c514644513e44515c0a51638e45628e455c8e454f8e45477045474c454740454638453e38455c04455b04454f0445470445460445391e412b1e412b723d3740150a4015141a152604151f6e093a4c09144c09638e01628e015c8e014f8e01018e01218601484e01080e016304014f0401008ee0007cdc0072ac00c09c00909c008c9c008a9c008e9800c49400b694007c9400729400c088009088008c88007c88008c84008684007a84008e80007a8000d27c008c7c007c7c008c70007c7000705800b244009e44007c4400723c005638002834005618004c14004a14004014006e08004c08004a0800220800c60000c20000b80000b600009e00008e00000e0000040039d5a520d5a51fd5a500058d00058900058527a38122a38121a38100057100056d11c16511af6521934511053d00053d00051d6a40e56940e55c0ae54f04e54742e14640e14704e13e40dd605cad3940ad0640ad48809d48449d46449d45449d60429d45429d4772994544994740994522994704996286955b86954544953e4095394095054095024095393e95452295390095394091393e9139009162b689488a89468a893e8a89514e895142894634893e34893e0089524e85514e85434c854544854740854640854340853d4085627c81467c813d7c814772813e7281434c814534816204814704816a407d46407d3e407d39407d45327d39007d605c71524e714634713e34713e0071467c694544693e4069454465393465385a594544553e72513e4051452251024c454544453e40453900412b0041392e3d391a3d39003d2b1a39390a393940352b4035144035200a35140a35390a19200a192672152072151472150a72153940152686092072091472093940093840093740091440091134093928053e4001024001070a0100c0e4008ee400c0b800c09c00a49c00a29c00809c00869800869400709000b688008a8800c084009284008e8400d48000d280008c80007c8000728000726800725c005a5800725000c04400ae44004034007228007214004014004008003408002208007200002000000a0039d5a520d5a52ea78127a78121a78111a7816cb7716cc56d11a35d11935d21a3255c5ce54f5ce5475ce56042e56040e54740e10240e10240dd5c8eb94f8eb9534eb93940ad404c9d53429d52429d51429d454099434099434095453e95433e95383e914572895b3489475c85604c85474085470485458681627e81477e81467e813e7e813e4c81394c81024c816a428145867d3d707d3a707d5286715b7e69024c693944693f406902406939226939446539225d39005d2d7e59383e593e4c51394c51024c514500514300514200513900512b0051457245024c45604a45394445394441390041207e35394c29391229394425207e153944151c860d207e09384009214009394405390005108601057e013944013f4001102e01082e01012e0111280110260100d98800d4e400d2e4008eb8007eb400c098008098007c9800729800c09400c48800728800d48400c08400a68400a48400a28400c080008e80008680007e8000867c00707c00a470008670005c7000a64400a44400a244009244008640004414004c08004008002e000028000026005b07b139d7a921d7a939d7a56c078925a38526a38125a38121a38120a38111a3816b42e54788b93f5cb55c8ead0d1ead53429d52429d4042993e42993942990242993940996034993a7095604c95394295393e95603495394291393e9162d6893e42893942896206894788854072853e7285537085527085534c85524c85514c855340855240855140856056814756814356813f5681534c81524c81514c813942816034813d707d3a707d37707d43567d3d4a7d3a4a7d384a7d39427d5236714336712e3671525c6d435c6d52246d5b7a69467a693e7a69392a51630251620251524c49522249534c45524c45514c45534a45524a45514a45244a454934453d3445630645620645432e41431e41438a3d2b403d392a3d3916296306256206252208152200115cc40d5bc40d4fc40d217209205609392a05141e05178601144401134401131e01050801000800 0 85 15 0 82 15 (.R 0 0x0 0 85 15 0 84 15 (.LM 31 0xc00c60a80d60860d434e0d60000d60a801034e0100c15000860c004e0c00060060575160380d43380d27380d03380100a8ac00380c00a8005444ad1ca40d54220103220100a88800a47000220054008952007111a40100a80000a400 3)))) = true := by decide +kernel
private theorem cert_L2_R1_pm2130_BASE : ckA 11 65 2 9 8 101 0xa8319831793178316931683195318531a4319431843164315431a5216521a42184217421542193217321632153214321194118411541193115311431152109810941084105410931053104310521a980a940a840984079406940a540954085406540a83098307930783069306830a53095308530a430943084305430a5209520852075206520a42094208420742064205420a320932083207320632053204320194018401540183015301430152014201320094008400830053004300520042003200832083304220423 [] [] [(0, 12, 15, 0, 4, 15), (0, 80, 15, 0, 79, 15), (3, 80, 0, 3, 79, 0)] (.R 1241 0xb33c0082b40078b40088a8007490007090006c9000c880008280006e80006a7c00547c006a78005478009e68009c68008068005a68008664007664007464008058006e5000424c00424800484400464400843c00803c00263c00243c006e2c006e08001800599d3d5ba9015504dd4c04dd4404dd5504b54c04b54404b54104b53c04b55ba8a94482a9595aa95504a94404a93a3e91383e91363e91363c91363e8d363c8d4384853b84853784850532854e6c81426c81406c81376c81414a816442813a3e814104813a6c7d386c7d356c7d2a327d356c79363e792a32792a30792d806d4f32694e32694032692d32695b68654368653c68653b68653a68655958655458654f58654e58654058652d58655956653c5465377a59403859363e55426c51376c51386c4d3f224d2a224d21224d0d1e4d212049244a45234a453f42452a42452a424142803d40383d37383d13383d12383d42003d40003d1f1e35376c2d196815375a09205a092a7805141e05448001114a010c1e0100b54000b33800b30000a90000890000b2b400b2b000a8b000b2ac00c8a800b0a800a8a80082a80078a800829400c884008684008484006c80006c7c00807000806c00a864007464006c64006864005864005664005464005460007a58006c50006c4c004a4c007444006c44004a4400424400424000543c003e3c00383c00283c005434006c2c004a28005a08005408003208001e0013078d64c78934996d3b876d2d81652c81652b81652b4b652c05511905515aa7414ba741599d3d59b13959a5395aa93163973163b72d63a92d5ba92d3605112d05115ba90d50a70d5c890d5b890d55890d4c890d2d050520010559b1015985014485011633015405014405015404f14304f12d04f10004f14c78dd4478dd550add4f5ed93670bd4166b50266b55984b14280b13c62b1594ab14e00b14200b14000b15984ad4280ad4200ad4000ad59b0a95880a91952a91852a90d1ea96406a95b04a95504a95404a94404a94104a93c04a94100a94e0099420099400099386c952b5895374c953d32954e0095420095410095400095374c91594a91584a91384a91364a91420091400091374c8d364a8d254c85244c856406854300854200854000850266813b4c81374c81334c812d4c81244a81234a813a3e81363e812c3e81412a813a6c7d386c7d376c7d356c7d3c627d31587d2b587d3a4a7d384a7d364a7d314a7d2c4a7d0f4a7d0d4a7d23487d63327d0d1e7d5b027d4e007d42007d40007d2a007d376c79354879363e796332795800794200794000792a0079376c71363e7140327140007140006d2d4c693a6c654f58654e58654058652d58652b5865025865364a652c4a652a4265342e656206655b06652a42612932612132610038593d32592038551f38551e3855374c512640513626510f2651386c4d376c4d384a4d364a4d0f4a4d0d4a4d1c444d363e4d253e4d223e4d3f224d2a224d21224d0d1e4d42004d40004d3f004d2120493a6c45364a453f42452a42452136452532452432452332452132451f32451e32455b06455906455806452a42412136412132411b2241192241002241001e412a523d2a423d14403d2a383d29383d20383d1f383d14383d13383d12383d00383d29323d21323d212c3d1f2c3d1c2c3d192c3d212a3d1c2a3d371a3d42043d40043d2a043d377835251e352a0435374c2d26402d36142d376c29364a29363e29253e2921122921322500381d1c2a1d3778150a021521001162c60d5bc60d55ae0d2a420d5aa8095c98095498094084092d80092c80092a80094388053778052a42052a38051f38051e38050038052132051c2a051912051910051610050a10050910052106054e8c014484014384013b8401028401448001028001457e013c62013158012b58010c5801045801204c01314a011f4a010f4a011e48011c44011644011e3e011c3e01163e01133e01123e011136013c040100a70c00970c0086f00086ec0086e80086e00086dc0086d80098d000825400860800820800860000820000970f00930700282f00b93000ab3000a93000a92c00a72c00a32400a90c00a70c00a8f000a8e8004050004a44004044004a3c00403c00402c00a80800b75000b55000b54c00b74400b54000b73000b53000b52c00b7000084fc00b6f00084ec0084e000b29400b09400589400588000528000586400526400585400142000122000ae18001c1800b60800b408008408001004005800002023001c1b00bd6c00bb6800b30800890800870800b1000085000084ec0084e00084dc0084d80080d80080b4006cb40084b00080b0006cb00084ac0080ac007ea8006ca4006ca0008498008098008494008094006c94008490008090007e84007e80006c80006c7c006c50007e4c003644002c44002c4000843c002c3c002c38006c2c002c20008408008008006608008400008000007e0000950b009103008eff00c17800bf7400c56c00c75000b75000ab5000b54c00a94c00a93000a72c00a528009d20009b1c009d1800a70c00a8f0009cd80080d80070d80082cc0066c80078c40064c00062c0009cb4009cb0009ea8009ca80082a80080a8007ea80054a40058a0009c9800b294009c94007494007094006294007090007684006e84004c80004280004a7c00407c004878004078003e7800b26c00766c005a6c00426c004c6800366800b264004a6400426400386400426000326000685c003a5c00425800385800485400425400385400385000384c002c4400ae1800ae0c00420c00a80800540800ae04009c00005400004200004000003e00003c00003800003600002c0000c58300c37f00ad5e00a55200a54e0072e3005cc2004eaa004ea6004ea200388600388200387e00387a002a6e002a6a002a66002a6200c78800c78400c76c00c76800b56000b36000b75000b54c00b34800b14800ad4800b13800a53800b13400b93000b73000ab3000b72c009520009d1800911800b70c00b30800b10000b6ec0074e40076d400b2ac005cac0056a000b290004a90004a8c00488c00b07c006a7c00567c00487c00447c004474004470004070003e70003c70003a7000b26c00b264007a64005664005064004864004664003e64003c6400386400325c004458004258003e58003258002e58007854006c54004e54004254003854002c5400b24400b044008a4400364400324400843c006e3c00323c002c3c002a3c00b40c00b20c00b00c001e0800880400780400b76b00b76700b763008932007d1a004a93004a8f004a8b001246000e3e00c98c00c98800c78800c78400c17800bf7400c76c00c56c00bd6c00b96c00c76800bb6800b56000b36000b95400af5400b75000b55000ab5000b54c00a94c00b34800b14800ad4800b74400a74000b33c00b13800a538009f3800c73000b93000b73000b53000ab3000a93000b72c00b52c00a92c00a72c00a12c00992c00a52800a324009d20009520009b1c009d1800911800c91400c71400b91000b71000ab1000991000b90c00b70c00b50c00ab0c00a90c00a70c00a10c00990c00970c00890c00b308008b0800890800870800890400b100009f00009d00008b00008900008500008afc0084fc0080fc008af400b6f000a8f00098f00088f00086f000b6ec0086ec0084ec0078ec00a8e80086e80078e80076e80074e40086e00084e000aadc0098dc0088dc0086dc0084dc007adc0078dc0076dc0070dc009ed8009cd80088d80086d80084d80080d80074d80070d8006ed80076d4006cd400b6d00098d00086d00078d00076d00074d00082cc0066c80064c00062c0009ebc0070bc006cbc009eb4009cb40082b40080b40078b4006eb4006cb40066b4009eb0009cb00084b00080b0006cb00062b0005ab00084ac0080ac006cac005cac0058ac009ea8009ca80082a80080a8007ea80078a8006ea8005aa8006ca40054a40058a00056a0009c98008498008098007a98007698006e98006698005a9800b094009c94008494008094007494007094006e94006c94006294005894005694004c9400b090008490008090006e90006c90006a90005690004c90004a90006e8c006c8c004c8c004a8c00488c007e84007684006e84005a84005484004c84004a84004884007e80007480006c80005880005280004c80004a8000488000468000428000c67c006a7c00567c00547c00507c004a7c00487c00467c00447c00407c00c67800c478005478004878004678004078003e78004474005470005270004470004070003e70003c70003a7000b26c00766c005a6c004c6c00426c004c6800366800c66400c46400b66400b264007a64006864005664005064004a64004864004664004264003e64003c64003864003664003464004660004260003c6000326000685c003a5c00325c007a58004458004258003e58003858003258002e58007854006c54004854004654004254003854002c54006c5000425000405000385000c64c007e4c00544c00444c00424c003e4c00384c00284c004248003e4800384800c64400b84400b64400b24400b044008a44004844004644003e44003c44003644003244002c44002644003640003240002c4000244000224000843c006e3c00323c002c3c002a3c00283c00263c00243c00203c002c38002038007834006e34002634001e34001c34005830001e30006c2c00402c004228003e28002628001628003224001424003220002c20001420001220002a1c00101c00ae18001c1800aa14008814007814007414007014006e14006a14006814001c14001a14001414000e14000c14005810000a1000c80c00c60c00c40c00b80c00b60c00b40c00b20c00b00c00320c00260c00220c00160c00140c00120c00b80800b60800b40800aa0800a808009808008808008608008408008208008008007808007608007408007008006e08006c08006a08006608001e08001a08000a0800b80400b60400ae0400aa04008804008604007804006e04003204002c04002a04002204001e04001204001004000e04000c04000a0400060400b000009c00008c00008400008000007e00007c00007800007600006e00006200005a00005800005600005400004c00004a00004800004600004400004200004000003e00003c00003800003600002c00000400 0 12 15 0 4 15 (.R 994 0xa00c00a00050c60d50b40d50b4015a480100c74000b49000b40c00b40050a78d03a76963b54d5aa8915a96915aa80d5a960d5aa8015a960100c76800c74000a89000969000a80c00a60c00a00c00960c00a80000960063996903975103974d63974103974163992d03992d54b6914bb6915422914b229154b6454bb6454cc60d54b60d4bb60d4b980d54b6014bb6015b48015b26015b220100b69000569000c730006cac00b64c00b64400b60c00980c0ab139632731632331363ead363cad5b98912b3e795b984d4c6e4d5b98455b980d4c260d4c220d5b980100b02800260c00140c00262b00c64c003e4c00507c0098dc006ca000989000567c00984c00984400980013556d6327314c22dd363ead5bc4a93658a14cb8914c22912b587d2c407d4cb84d4c224d4cb8456340454f40454c04454cb80d54aa0d113c094cb8015c48011140010058ac0058a00058af005ab000c4a800b89000588000c64c00b84c00b844006e44004044003c4400b80c00aa0c00b800005a0013558d63c8a962c8a95caa912c5a811148795caa4d556e4d5caa45208a452484453754452a3e45203e45553c455526454c04455caa0d55140d1148095caa015546012d400100aadc006cb400c8a800aa9000989000849000aa8c005a8000aa7800aa4c00544c008a44005444003e44003c4400aa2800480800aa00113f6d117f1555aedd5554dd3640b555aea9648aa9457ea95526a95c86915b86915a86915586915486914c86914b8691554691423e91433c91423c915c04915b04915a04915504915404914c049155ae8d576e8d2d428155ae79437079423e79113e7955ae4d2a804d2a84451f844545424555ae2924860955ae0157260100c914008afc0086e000aedc00aea80084a80080a8008690008a84005a8400c68000847c00ae7800ae4c00844c00844400ae2800ae001fc56d00035d644115117f094540fd433ce14326e14304e1570cdd550add4c04dd5702dd4042a9423ea9570ca95702a94346914b0091430091436c8d57028d5980854f80854e80852d80854f4c85454085638a81458081424a7d558679436e795504795702794f4c6d5c864d5b864d55864d4c864d42804d427e4d436e4d424a4d3f224d5c044d5b044d55044d4c044d57024d5486454b8645436c45433c454326455702292a6e19371c192a1c19370a192a0219377015373c151e70091370091e6e09136e09383c09373c093826091e86051386052a6e05236e051e6e05136e050a6e051314055aa6015486014b8601016e01570201006e38006e18006e14006e08006e04008b000084fc0086dc0070dc0086d8009e9800849400869000868c006e8c00b284009e84009c84008084009e80008a8000c47c00aa78008678007078006e78004878004678003c6400984c00864c00804c00704c009e44007e44006e38005438007014003c14003c08002608006e0400540400140400a60000a00000960000860000020024a76926b33d20b33d11b33d454d011343014240fd1140fd433cdd013cdd4340d9626ea94f80995940994f4099424095423e95436e91424091433c91423c915c0291433c8d373c8d37328d4f8085594c854e4c85404c855940854f40854e40854040852d40854584814384814f80814f6c81594c814e4c81404c81433c814e00814500814000813f008142407d62327d388479437679437479436e79424079373279550a79550479626e651e6e6538844d43764d436e4d42284d5b044d4c044d4376454374455c02453720392a2039550a291e74151e6a15384a151e76091376091e74092470091e4605114605373c05242a05232a050a0a053700052a00055a86015486015386015086014b8601434001011001005a80004c8000c4dc0086dc009ed800b298009c9800809800a69000b280008680008480007e80007678007478006e78006e6400485400465400845000764c00b244007644007444006e40005440006a14004a14001414007008008a0000400000100024a96920816511816524a94d36333d2081091141012080fd1140e9054ae14342dd623cdd4f40d94f3cd9433cd9636ea9426ea95b42a95980994e409940409905889537308d5b7685434c81424c814f4a813b6a793b48793748790548793a3e79373079375465375461246c55236c55424c515b764d43424d3b424d550a4d5c88455b88455588454c8845446c45444a454f4845443e454336453b36455c04455b04455504455404454c0445440445430445371e412a1e412a6e3d353e150a3e15131a152504151e6a09384a09134a095c88015b88015588014c8801018801208001454c01080e015c04014c040100c6dc0088d80076d4006ea8008a98008698008498009e9400889400b69000a890009e90007690006e90008a84008684007684009e80009c8000868000808000748000887c00747c00c478009e7800867800767800866c00766c009e64006c54009844007644006e3c005438002634005418004a14004814003e14006a08004a0800480800220800b80000b40000aa0000a800009800008800000e0000040037c7891fc7891ec78900057100056d0005690005550005511eb33d19b33d204b3d114b3d110531000531000511633edd623edd550add4c04dd4440d9433ed94404d93b3ed5373ea9063ea9457a994542994342994242994240994f8095446e95424295443e954222954404955b80915480914f80914242913b3e91373e91053e91023e91373c91422291370091373e8d373c8d37008d5ba8854584854384853b84854332853b32853b0085594a814e4a81404a814242814f3e814e3e81443e81433e81403e813a3e814f807d5b767d43767d3a767d446e7d3b6e7d4e4a7d404a7d42327d5b047d44047d4f8079404879633e79433e793b3e79373e7942307937007943326d3b326d3b006d4376654242653b3e654242613732613658554242513b6e4d3b3e4d42224d404a45024a454242453b3e453700412a0041372c3d371a3d37003d2a1a39370a39373e352a3e35133e351f0a35130a35370a191f0a19256e151f6e15136e150a6e15373e152580091f6e09136e09373e09363e09353e09133e091132093726053b3e01023e01070a010088dc007a9800b294009c94008094008090006c8c00b68400a88400848400b28000888000c67c00c47c00867c00767c006e7c00b27800b264006e64006e58005854006e4c003e34006e28006e14003e14003e08003208002208006e00002000000a0037c7891fc78924b16925b16520b1651eb16511b165193f65113765555add4c5add445add443ed9023ed9023ed55588b54c88b5373ea93d4a99593e954e3e95423e95403e95403e91423c91403c91363c8d426e855b3285543285445a81584a81583e81443e8144048159807d42807d5b787d44787d43787d3b787d584a7d3b4a7d374a7d024a7d63407d5980794280793a6c79386c7958487959806d4f806d4e806d595a6d5b7865547865024a653742653c3e65023e653722653742613722593700592c7855363c553b4a4d374a4d024a4d42004d40004d3f004d37004d2a004d426e45584a45024a453742454f36454036453742413700411f7835374a293712293742251f78153742151f7809363e09203e093742053700051080010578013742013c3e01102c01082c01012c0111260110240100c6dc00c4dc0088b40078b000b094007a94007694006e9400b090006e8400c68000b07c009c7c00887c00807c00787c00b078008078006c78009e6c009c6c00806c005a6c008040004214004a08003e08002c0000260000240037c98d20c98d37c98925b33d24b33d6440dd4482b53c5ab15588a90d1ea93d40953b4095374095024095583e95373e95386c91374091583e91373c9137408d373c8d3b40853740854482813d6e813b6e8159547d58547d4f547d4e547d44547d40547d3c547d37407d3a6c79386c79356c795954795854794f54794054793a48793848793648793740794f346d4e346d40346d2d346d4f5a694e5a69405a695474654374653b746537284d5c024d5b024d2348453a3245402c41401e4140843d2a3e3d37283d371629210815210011206e091f5409372805131e05168001134201124201121e01050801000800 0 80 15 0 79 15 (.R 0 0x0 3 80 0 3 79 0 (.L 29 0x4e4229009c840042284eb2854e36854eb26d21062921800d00b28400b26c009c2800800c599e85599e6d4e06294eb20d40b20d40000d032201009e84009e6c00b20c0022004f00854f006d599e0d119e01009e0c009e00 10 78)))) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R0_pos3 : ckA 11 64 2 9 9 25 0xa94098407940694095409430a520952065209420542093205320432019301530143013200930043003200832083304220423 [] [(4, 0, 15), (0, 7, 15)] [] (.LM 37 0xa00001c150e16150014150a12150e1e010a1e01050801001e2800263c00121400284c001824002a50001c30001c2c002c57002e58002038001e0000224300305c002444001e38001e34001a28001424001620001418001614001014000a10000c0c003008000a04002400000800 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R0_pos1 : ckA 12 130 3 10 9 28 0xba50a9508a507a50a650a540b630a6307630a5306530a430643054302a4026402540164014300a4006400540053004300942094305320533 [] [(4, 0, 18), (0, 9, 18)] [] (.LM 55 0x14000a12010a10010014240010000a0025080201001400001200000200000a290a0c15002205111c05080e05092c01112401050801010801001420001418000e04002c0000182b00181f002e58001e3000305c00223c002238002400003263003464002644002c40002440002034001c2c00284f001036000c2e003668002a50002444002c2400101c000c14000a1000100c003608001c04000c04000804002a00000800 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R0_pos2 : ckA 12 129 3 10 9 26 0xba50a9508a507a50a650a540b630a6307630a5306530a430643054302a40264025402430154014300a4005400942094305320533 [] [(6, 0, 18), (0, 8, 18)] [] (.LM 38 0xe00001e1d0f181d00161d0b141d0f20010b2001070c0100202c00284000141c002a50001a28002c54001e34001e30002000002e5b00305c00223c002038001c2c001824002447000a2e00082600081e00326000264800203c00162800181c000e18000a0c003208000804002600000c00 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R0_pos0 : ckA 13 261 4 11 9 27 0xcb60ba609b608b60b760b650c740b7408740b6407640b540754065403b503750365027502540165015400b5006500a520a5306420643 [] [(6, 0, 21), (0, 8, 21)] [] (.LM 46 0x1200092001091001002024001220100025090021090e01001000000e0000201d101a1d082a01102201070c0100121c002a00001627002c54001c2c002e5800203800203400220000305f003260002440002a3c00223c001e30001a2800264b000a3200082a00081e00346400284c002240002a20001a1c000e18000a0c003408000804002800000c00 0) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R1_pos3 : ckA 11 1 2 9 9 13 0xa431943174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R1_pos1 : ckA 12 129 2 10 9 13 0xb431a43174315431642154217321632153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a0100142000101c001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R1_pos2 : ckA 12 65 2 10 9 13 0xb431a43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R1_pos0 : ckA 13 321 2 11 9 13 0xc431b43184315431742154218321732153211521052104220423 [] [(5, 0, 15), (0, 6, 15)] [] (.L 29 0xa0c010014180014000a00190a0801001400000c00000800000a290a10150a1211060a01040a01001420000e22001210000e1000080c00162b00162700040e00182c001424001014000c14000a10001804000a00000400 0 10) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R2_pos3 : ckA 11 1 2 9 9 29 0x73216321a94098407940694095409430a52095208520752065209420842074206420542093205320432019301430093004300832083304220423 [] [(27, 3, 0), (3, 28, 0)] [] (.LM 64 0x2c3016223116163116202d002c44002c40161845161641161a31002c34002c2c162435160c2d002c48002c18161a49161c35162a19002c38002a18162639161e39161e2d1516191514190a12190b1019002a28002c54002c3c001218002e5800162400162000305f003260002638002434001c34002230001a3000202c00182c002a28001e2800162000141c00101800264b002647002643000a1e00081a003464002c4c00284c001e38002a2c001e2c001424000a0c003408000804002800 12) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R2_pos1 : ckA 12 129 2 10 9 118 0x7a91ba31b931a9318a3189316a31b531a531b431a4319431743164315431b521a5216521b42194218421742164215421a321832173216321532143211a41194115411a311531143115210a910a41094105410a31053104310521ba905a90ba40b940a9408a407a406a406940b540a540954085406540ba30b930a9308a307a306a306930b530a530953085306530b430a4309430843054302a90b520a520952085206520b420a4209420842064205420b320a320932083206320532043201a40194015401a301930153014301520142013200a4009400a300930053004300520042003200932093304220423 [] [(90, 3, 0), (3, 91, 0)] [(0, 13, 15, 0, 4, 15), (90, 0, 15, 92, 0, 15)] (.R 2336 0xd16800b50800e8fc00e6fc008cf8009ce400d2d400d2cc0098cc008ccc008eb80084b80080b800d2b40072b400d2b000d2a000b4a000b2a00070a000d29c00b49c00b29c00909c007e9c00b498008298007c9800729800d28c00b48c00ae8c009e8c00968c008c8c007e8c00668c00e88800e68800d28800b48800b288009888009088005c8800d28400b48400b284007a84005c8400d280007a80006a7800b47400b27400ae7400967400667400d27000bc7000a27000d26c00bc6c00a26c00d26800bc6800a268009660009858009058004658007a54004654004c48004a48007e40007c40002a40002840007e38007c38007e34007c34004234004034003c34006614005a1400d80c00d60c00c40c007e08007208005a08004608003a08001a003f47cd2247cd35d1a533b5a52db5a52cb5a528b5a527b5a522b5a521b5a520b5a51cb5a51bb5a51ab5a51a37a51cb3791bb3791ab37968b3694239691cb3451bb3451ab3456bc52d6c9f2d639f2d579f2d059f2d04932d183d2d0475255a7d097444fd0e20fd0d20fd6c04fd6304fd5704fd4f04fd5a5af9465af95a42f90e20f90d20f96c02f94998e94f04e54e04e56964d55a38cd4f04cd4c04cd4604cd7346b94738b94238b94036b96304b94d96b56964b5465cb5055cb53900b56962b15a38a15938a13800a148449d3f449d3f429d5a389d59389d5a369d59369d3f44994142993e42993f40993e40995a38995a34993900993f44953e42953f40953e409573e88d4f9a8d4e9a8d46448d3f448d69388d5a388d4b388d33388d05388d33268d6c048d63048d57048d4f048d46048d4f008d487e89467e894c74894c4e893a4e897446895a38895938892e38894c0489460489427c85417c85407c853d7c854552855b46853f44855a38855938852e38855a36855936852e36850d1c853900853d7c813f44813e42815a38815a34810d1c814b5a793e5a79355a792d48793f44793e42790d1c795a38755938754b38753338753326756c04756304755704756966715a66715966714b66716964714b5a714f047169646d5a646d59646d5e386d5e38694b3c61487e592e26592326594c0459427c55417c55407c553d7c55264e553f2c552e24552324550e20553f2c513e2a512e464d33384d264e49254e492e46493536493236493f5a413e5a413e42413f3c413e3c41153c41143c413f2c412120392020391e2039458c35418c353f8c353e8c352e8c353350352e50354b1431427c2d417c2d407c2d264e2d3f182d333829264e253536253236252724252e8c151c76153304152304151c04153f8c112e8c112e50112350116cea0d6bea0d62ea0d33380d398c092d74093f66092266091666092d38092338091d38091338092e8c053e42053f2c051620054f9601387201124e010d200100720000e96c00d16400c72c00c52c00af2c009f2c009924008ce400d0d4007ccc00d2c800b4c800aec800d2c400e8b800e6b8008cb800b4b400b2b40096b40074b400b4b000b2b00096b0008aa400989c00749c005a9000e88c00e68c00d88c00b68c009e8c009c8c009a8c007e88007488007c84007284009678005a7800967400bc7000b47000b270007670006670005c7000bc6c00b46c00b26c006a6c00646c005c6c00bc6800b46800b26800545c007e58007c54004e5400464c004e48004648004644005a40004240004040003c40002c40008c34005034007e30007c2c004e2c009628004e24005c14009210008c1000501000ea0c00160c006608005c0800580800380800260800200012e7b175d7b14105b13e05b16edbad1acfa532bfa531bfa53f9ba53397a53297a53197a52d5da52c5da50403a53597a11ae59d75d7893d7d811a07796ac3713d6d6d74076d12076d69bf6966bf6965bf6962bf6906bf6905bf6968b36967b3691a37691a076915076912076969cf6568cf6568bd651a37651a076512076562bd616ed95d71ad5d41055d3e055d32055d71d7596bc5595ab3451c01451b01451a014504753d3e053d2d053d1c053d6bc53961c5395cc3396c9f396b9f39639f39579f3969bf353397356ccf2d69cf2d68cf2d689b2d4f9b2d40652d18372d6c052d63052d62052d57052d4f052d4c01252205194b83094b7d095a6b094b6b094b7d05007d054b65054b7b014b69016c66fd5766fd4f66fd630afd6084f95b6cf95a6af95b5af95a5af9595af94b5af9025af9597cf54b7cf54f98e92d04e94900e92174e52074e51774e54670e54604e53e84d93d84d93e82d56864d54b64d54b00d54b64d14b00d14c72cd4664cd3564cd3e5acd6c04cd5704cd4f04cd4c04cd4604cd689ac94d96c95f82c94082c9417cc9407cc93d7cc94670c95f38c95a38c95900c94d00c94b00c95f82c54164c55f38c54b00c569ceb96796b9465ab9425ab9405ab9355ab91b38b97406b97306b96c04b96304b94f04b94604b96c02b9597cb54d7cb54b7cb5427cb5417cb5407cb53f7cb55a38b55900b54d00b54b00b53a00b5597cb14b7cb13f7cb13e5ab17438b15a38b17416b15900b14b00b13f7cad3e5aad458ca54670a5384ea15a26a15900a14d00a14b00a138649d3f509d48369d5a269d59009d4c009d4b009d3a009d3f5099414e993e44995a26994b00993f5095414e953d4c953e44952d44912d389146448d42448d40448d3f448d3e448d33448d02448d42388d40368d74068d73068d5b068d46048d6c028d4f008d4e008d4d008d4b008d3e008d02008d427c89407c893f7c893f50893a5089335089025089264e89254e89244e894242894042893542897426895a26897418895a18895900894d00894c00893a00892e0089427c85417c85407c853f7c853d7c85467085386485356485316485306485424e85414e853e4e85384e85354e85324e85294e85254c853e44853a2e857426855a26850e20857416855a16856c02855900854b00853a00852e00853f7c81404c813d4c813e44813a2e817426815a26810e20816c02814b00813f7c792548793e44794b38792d38790e20794b007973e8756ee8753326754b00755a5a71595a714b5a71335a71315a712e5a712c5a712b5a71025a713350710250712e4671243c713136713b32715126712626715f06715e06715b06715a06715906715a646d59646d4b646d35646d31646d514e6d354e6d324e6d2e466d32386d23386d69066d5e066d5b066d5a066d59066d514c69003c612a3c5d213c5d203c5d417c59407c593f7c593d7c593f50593350590250594144594044593e44593d4459354459324459314459304459284459274459264459254459214459412a59402a593d2a59352a59312a59302a592e26592326595a18594d00594b0059427c55417c55407c553f7c553d7c55386455356455316455306455424e55414e553e4e55384e55354e55324e553e44552742552e24552324550e20555a16554b00553f7c513e4451355a4d315a4d2c5a4d2b5a4d51504d33504d02504d264e4d2e464d51444d28444d26444d23444d21444d20444d513a4d283a4d233a4d35384d32384d31384d2d384d2c384d2b384d28384d27384d26384d23384d22384d21384d20384d35244d31244d73064d71064d5b064d5a064d59064d356449316449354e49324e492e4649233a492338492736492726491d26491c2649002649233a452338451d26451c26451644412d3c41223c41213c41203c41163c41153c41143c41003c412d38412130412030411e30411c30411e2e413f1c413f8c39458c353f8c354670352800353f7c313f5031335031284431214431152c312e14312314317406316606315a06315806314b0031427c2d417c2d407c2d3f7c2d35642d424e2d414e2d3e4e2d354e2d324e2d27422d3e182d74062d5a062d355a293350292e46292844292144293538292d3829283829233829223829213829152c292226293512296e06295c06295b06295a06294b0629356425354e25324e252338252736251c14250402252338211d14211c1421230621203c1d003c1d1e2e1d0c10190a1019091019458c153f8c154b04152e04150b02150a02153f8c114670114b001149001128001123001175b60d5cb60d04b60d5fb40d5eb40d59b40d58b40d4bb40d355a0d2c5a0d33500d2e460d28440d21440d32380d2d380d28380d152c0d27260d22260d0b180d06100d05020d04020d6ad6096ac4096cae0962ae094b9a093396093296092e96092d96092c96093374092874090d74093f8c052e46052e3c052c3c052b3c05213c05203c05003c052338051e2e051c14051c10051810050b10050a10050910055a060523060559a2014f9a014e9a014f96013e9601029601509401417c010d74010474010272013e5a01385a01355a01345a01315a012c5a010d5a01045a013a50013950012d50012250011c5001414e01354e01344e012c4e01214e011b4e01104e01204c011a4c011e48011848013e44012c44012144012044011e44011c44011b44011a4401184401164401154401134401104401133a0100c33800ad38009924009d1400af04009d00009cfc00aef8009cf40098e8009ce400e83000b030007c30002c30002c28001814001810002c0c00180c009c08009808001804009c0000980000180000ad3b00a933002c3300d95c00c75c00c55c00c55800bb5000c538004e58004458004e4c00444c004e40004440004430004428004e0c00440c00c40800d78800d77400d72c00649c00e888006488005a88006470005a7000645c006458005a5800644c005a4c005a2800dc2000182000162000142000122000cc1800ca18001e1800640c005a0c00100c00d608009a08001004006400005a00002223001e1b00ebac00dbac00d134009f34009d3400cf2c009b2c009afc009af80096f80096d40096d0009acc0096cc007ccc00d0c8009ac80096c8007cc80096c4007cb4009aa00096a00074a000969c007c9c009698007c8800745c007c58003a4c00304400304000303c007c30003020009610009a08009608007408007208003a0800da04009a00009600009400007c0000740000ab3700a72f00a52b00dfb400e3ac00e3a800d99400cd9400d78800d58400c58400bd6000c55c00bd5400b34c00b14800bd4400b34400c33800b2f80096f80084f80082f80084f40098e80092e80098e4008ce00074e00072e00070dc0084d400b2cc00b2c80082c80096b800b6b400b4b400b2b40096b4008cb40074b40072b40066b4005cb400b6b000b4b000b2b00096b00064b0005cb0005ab00062ac005aac00b2a00074a00072a00070a0005aa000b29c00829c00589c00908c008c8c00848c00808c007e8c007c8c00a288008c88005888005088004688004e84004684004484004c8000468000448000428000e87400e67400e27400dc7400d87400a274007e74007c7400667400467400d27000a270005070004670003c70003a7000d26c00a26c004e6c00466c00446c00386c00e46800d26800ce6800a268004c68004468003868003668007664003e64003c60004e5c003c5c004258003c58003c5400423000cc1800ca1800be1800c41400be1400cc0c00460c00360c00340c00c408005c08004608003a0800cc0400b200005c00005a00005800004600004400004200004000003c00003a0000380000360000340000300000e3bf00c99a00c99600bd8a00bd8600870b008707006ade0054ba0054b60054b20054ae003c8e003c8a003c86003c82002e76002e72002e6e002e6a00e7c400e5c400e7b800e7b000d5a400d3a000e59c00d39c00d19c00d78800d58400d37c00cd7c00cb7c00c57c00c17c00d17800cf7800c97800c57800bf7800cf6800cf6400bd6400cf6000d95c00d75c00c75c00d75800ab4c00bd4400b34400a74400d73800d33400d13400cf2c00890c008b0000d2fc008afc008af400d2d40084d400d0c80082c80080c80070c8006ac80068c80084b40082b40080b4007cb40070b4006ab40068b40064b40062b40060a8005ea800849c00829c00709c006a9c00689c00529c004e98004e94004c94004e90008488008288008088007c88007a88006a88006488006288006088004e88004c88004a8800487c004a78004878004478004278004078003e7800d270006a70006470006270005a70005870005670004e70004c70004870004470004270004070003c7000d26c00d26800ce6800386400486000446000426000406000386000366000326000825c00545c003c5c00305c00d24c003a4c00384c00d248008240007e40007c40003840003040002e4000d42800d40c00d20c00ce0c009e04008c0400d7ab00d7a700d7a300d79f009f5e009346004e9b004e97004e9300144e000e4200e9cc00e9c800e7c800e9c400e7c400e5c400e9c000e3c000e9b800e7b800dfb400ddb400ebb000e7b000ddb000ebac00e3ac00ddac00dbac00d9ac00e3a800d7a800d5a400d3a000e59c00d99c00d39c00d19c00e79800dd9800d99800db9400d99400d79400cd9400d98c00cd8c00d78800d58800d58400c58400d38000d37c00cd7c00cb7c00c57c00c17c00d17800cf7800c97800c57800c17800bf7800d77400d37000c37000eb6c00d36c00c16c00b96c00d16800cf6800cd6800cb6800c56800bf6800bd6800b96800b76800cf6400bd6400b76400b56400c56000bd6000b56000e35c00d95c00d75c00c75c00c55c00d75800c55800af5800bd5400bb5000b34c00ab4c00b14800cf4400bd4400b34400a74400d93c00d73c00c73c00af3c00d93800d73800d53800c73800c53800c33800b93800af3800ad38009f3800d33400d13400bf3400a134009f34009d34009f3000cf2c00b52c00a12c009f2c009b2c00a12800992400972400a120009d14008d14008d1000890c00c10800b70800b50800970800d90400bf0400af04009704008d0400850400e700009f00009d00009700008b0000830000d8fc00d2fc00c6fc00b4fc00aefc009efc009cfc009afc0096fc0090fc008cfc008afc0084fc0082fc0080fc00d8f800c0f800b6f800b4f800b2f800aef8009ef8009af80096f8008cf80084f80082f80080f8007ef800e8f400e6f400c0f400b6f400b2f4009ef4009cf40096f4008af40084f40080f4007cf4007cf0007af0009ee80098e80092e8009ce40098e4008ce4008ae40074e40074e00072e00070dc00b6d80084d8007cd8007ad800d0d400b4d40096d40084d40082d40080d4007cd40096d00080d000b4cc00b2cc009acc0098cc0096cc008ccc007ecc007ccc0074cc0072cc006acc00b4c800b2c8009ac80096c80082c80080c8007ec8007cc8007ac80070c8006ac80068c80066c80096c40080c4007ec4007cc4007ac40066c40064c4007ec0007cc00066c00064c00062c00060bc0096b80090b8008eb8008cb80084b80080b8007eb8006ab80066b800b6b400b4b400b2b40096b40084b40082b40080b4007cb40074b40072b40070b4006ab40068b40066b40064b40062b4005cb400e8b000b6b000b4b000b2b00096b0007ab00064b00062b0005cb0005ab00078ac0062ac005aac0058ac0060a8005ea8008aa40070a400b2a000a2a0009aa00096a00090a0007ea00074a00072a00070a00066a0005ca0005aa000b29c00a29c00969c00849c00829c007e9c007c9c00709c006a9c00689c00649c00589c00529c00509c00a298009698008098007e98007c98007a98006298005098004e98007e94007c94007a94006094005694005094004e94004c94005a90004e90004a9000908c008c8c00848c00808c007e8c007c8c00668c005c8c00508c00e88800a288008488008288008088007c88007a88006a88006488006288006088005c88005a88005888005088004e88004c88004a8800488800468800e88400e68400e484009084008084007a84006284006084005c84005a84005884004e84004c84004a8400468400448400e88000e48000e280006080005a80005680004c80004a8000468000448000428000487c005c78005a78005878005678005478004a78004878004478004278004078003e7800e87400e67400e27400dc7400d87400a274007e74007c7400667400507400467400e87000d27000a270008e70008470007c70007670006a70006470006270005a70005870005670005070004e70004c70004870004670004470004270004070003c70003a7000d26c00a26c00906c00806c007a6c00626c004e6c00466c00446c00426c00386c00e46800d26800ce6800a268004c68004468004068003868003668007664003e64003864004860004460004260004060003c6000386000366000326000825c004e5c004c5c004a5c003c5c00305c008258008058007c58007a58006a58006458006258006058005c58005a58004e58004c58004a58004658004458004258003c58008054007a54006254006054005c54005a54005854004c54004654004454004254003c54002c54004450004050003c50002c50002a5000e84c00e64c00e24c00d24c00844c006a4c00644c00624c005a4c00584c00564c004e4c004c4c00444c00424c00404c003a4c00384c002c4c002a4c00e64800d84800d248009048007a48006248005848004c48004a48004248004048003a48003848003648002a48002648003a44003844003044002844002644008240007e40007c40003840003040002e40002c40002a4000284000224000303c00283c008c38008238007e38007c38002a38002038001e38008c34008a34008234007e34007c34007434007034006634006434006234006034005c34005a34002834002034001c3400e83000b030007c30005c30005a30004630004430004230002c30002a3000e82c00802c00582c004c2c00422c002a2c00182c00dc2800d428008428006a28005a28004428004228003a28003828002c28002a28002628001828008024005824004c24004224003824003624002a2400242400162400142400dc20003a20003820003020001820001620001420001220002e1c00201c00101c00cc1800ca1800be1800b418008e18001e1800181800141800121800101800c61400c41400be1400b414009e14008c14008a14008414008214008014007e14007c14007a14007614001c14001814001614001414000e14000c1400d21000b61000b410009e10009610008c10007e10007410007210007010006a10005c10005a10001a10001810001610001210000c10000a1000ea0c00e80c00e60c00e20c00dc0c00da0c00d80c00d60c00d40c00d20c00ce0c00b60c00b40c00840c00800c007a0c006a0c00640c005a0c00580c004e0c00440c00420c003a0c00380c00360c00340c002c0c002a0c00260c00240c00180c00160c00140c00120c00100c000c0c000a0c00080c00d80800d60800d40800c60800c40800ae08009e08009c08009a08009808009608008c08008a08008208008008007e08007c08007a08007408007208001c08001a08000a0800e60400dc0400da0400d80400d60400d20400cc0400c604009e04008c04008204008004007e04007c04003804003004002e04002404002004001404001204001004000e04000c04000a0400080400060400b20000a200009a00009600009400009200008200007e00007c00007400007200006a00006800006600006400006200005c00005a00005800005000004e00004c00004a00004800004600004400004200004000003c00003a00003800003600003400003000000400 0 13 15 0 4 15 (.R 2057 0xe79800dccc00d89800ae8c00cc8400ae7400d85400cc5400d848005a4800ca28004c24004c2000121800ca0c00e60000e20000d80000ca0000b4000015a9733b997303990015890015716c41056c2b056c40f96c2af96e3acd6e14cd6c40b56c2ab56e14b56cc69957d88d573a8d6e14856614856606856602856600856cc681637e8157d8756cc655637e556e14556614556606555704556602556600556cc6492d9049632a49650629264e25262a25267a212616212602210b0221096a19096419095819351419350a190a0a190908193506190902193584150a8415096a11094e11092a11650c0d154c097380052680052180051580050b8005098005092a056cc6015aa201634a017346017146015a4601733a01713a015a3a010a2a01650c0173060171060166060106060100b54400c6fc00c69800ae9800c69400e68c00e28c00d88c00b48c00c68000e67400e27400dc7400d87400cc7400b47400c654009048004c2c00dc2800d42800cc2800ca2800c428008428006a28006628005a28004228002a28008024006a24006424005824004e24002a24007a20001620006418005818001418008414006a1000cc0c000c0c004c0800800400c60000b4000006003397b92697ad51cf690007696ee72d6be32d63ccfd635cfd6c46fd6346fd630afd6e18cd6e06cd63ccb96346b9632ab96e18b56e06b56c9c996b9c99639c99579c99634a99630a996c04996b049963049957049963cc95667e956ce68d6ccc8d63cc8d73968d71968d73508d71508d633a8d5a068d63008d6e18856e068563cc81630a816ee6756ce6756ecc756ccc7563cc75739675719675667e757350757150756646756e14755a06756e007563cc556e1855630a556e0655485c494846496eda316ecc31664631264e2d6eda2965da2962d6296ecc296ab62966b42965b42962b4295cb4295bb42942b42935b42962b0293596293396292d9629219629159629665c29425c29355c29335c292d5c29215c29155c296646294b46294246296d18296b18295818292318290618296e06296d062962062966022935b4254096253296252c96252796251596255a14254b1425267e213d58213d42213d2a210b2a21267c190c46193210192c10190a0a190a02190ab415426a153f6015206015156015264e15301c154216152716152604150a0215351611350a116eda0d6ecc0d66460d233a0d063a0d6d180d269c090ab4050a5c05405605404005402a056eda0163cc01034601033a01662a016d180100b50800609400568000cf6800c56800c56000e72c00e32c00dd2c00ccfc007ec0007cc000ccb80090b80090b40080ac0078ac00e6a000e2a0009c9800e28c00cc8c00908c00cc8400cc8000cc5400564c00603800da3000d63000b030006630004630004230002a3000842c006a2c004e2c00c42800b82800b62800b428009628005c28007e20007a20006420005820004220002a20007c18006a18006a1400ca0c00c40c006a0c00660c00460c003a0c002a0c00b404005604004c04004204004004002a0400160400cc002807cd2807c5730399000399030b89620b69670769620b61715d2d73072d71072d6e072d6b012d570505630afd5704fd6602fd5704f96e10cd3f40c13e40c10e20c14844b9482cb96602b948a0b5407ead407cad3c7cad407aad3c7aad3f62ad3e62ad1362ad0162ad3f58ad3e38ad712ca14e4a994e2a994e24994e00994e7a954e40954e249566029548448d482c8d73068d71068d66028d48a0896602856c9e81639e814e80814e7e814e7a814e72814e24816c04816304816602817306757106756e06752b62713126712b267148a0594e80554e7e554e7a55306255660255317e4d2b584d257e492d5849304041303c41300e41301a39300a393040356606315806313306312306312106311506316d02316b023166023142062d35062d27062d5c18295b18295a18294b18292e1829620a292c24253f06213d06213306213206212c06212106211506213f02213202212c022126022121022115022130401d200a1d20021d0c5c191d10193e0a19350a19320a192e0a192c0a19260a19230a190c0a190c08192c02192c82153580153280152e8015268015238015208015267a153f4015304015351c155a06155806154206153506150c06150a06152c02153506110c061142b60d3db60d66b40d65b40d62b40d5bb40d58b40d42b40d35b40d06b40d05b40d04b40d35960d33960d32960d28960d27960d23960d1d960d15960d04960d05800d40420d3d420d402c0d3d2c0d332c0d282c0d422a0d402a0d3d2a0d352a0d322a0d272a0d042a0d05160d04160d66020d05020d4140093f40093e40092b9e05209e05737e055a7e05327e05317e052e7e052c7e05267e05257e05237e05217e05207e05157e050c7e050b7e05037e050c5c05154c050c0a050b0a055a06056ac2016b9c01629c01569c01017e01032c0166020100629800581400b708009d00009cfc00b6f4009cf4007ec4007cc400e2b800a0b40090b40082b40082b0007eb0007ab0009eac007aac007e9400a08800c680009e8000728000608000607800e25800a05800ae54009c54006254006054004c5400584c009c48005848006a3800403400b83000b63000b430009630005c30003a20005818003a1800b414008214008014007c14007a14004014001814001614001414004e10002a1000181000161000121000b40c00960c007e0c005a0c00580c00420c002c0c002a0c000a0c004008002a08007e04005c0400460400c20000b80000ac00009c00000200165dc5155db11203b142276d3d256d717f2d735d2d715d2d5b7d096c03054e43014e41016c40fd4e40fd0140fd4e26fd4e24fd6c02fd4e00fd6c02f94e42f54e40f55b2af5402ad50e20d53f42c53e42c53f40c53e40c53f42c13e42c13f40c13e40c16ce6b971e4b9717eb9509ab5487eb5417eb5502cb55000b5417eb1417cb13d7cb13f64b11364b11264b10664b13f5ab13d7cad4f7aad3f5aad3e58ad4f40ad732ca17326a17126a13f4095509a89502c895000893062854e8a81398a814f80814580814f7e81457e81457a813062813142810d4281392e81630a816304814f04813904816c0281304a79302e79302879312671304a5d204a5d30205d509a59509659717e597126595000593164553064556c4e55634e555b4e55574e554b4e55264e554e46554e4255314255304255630a556c0455630455570455570055304a51252051327e4d2c5a4d2b5a4d4e424d31424d4e244d327e495b42494e42492e42492342494e40492540490140496c0249258241208241207e41304a41353c41252841208a35208235207e352162352004355c06315b06315a06314b06312e0631264e2d352a2d272a2d052a2d042a2d2d2629264e25352a25322a25272a25042a253524253224253f00211d0021304a1d25281d5a7e19327e19267e191d7e191d4619208a15207e154164154064153d64152c64153e5a15154e154142154042153e42153d42152c42151542150b42155a2c15412c153e2c150c2c150a2c15151c15150415154e11094e111542110b42110942110c2c11270a11210a11160a115cd20d5bd20d5ad20d4bd20d3fd20d35d20d33d20d32d20d2ed20d2dd20d2cd20d28d20d27d20d21d20d16d20d15d20d04d20d2c5a0d052c0d2d260d208a09268009208009158009207e09154e09150009154e05414a05404a053e4a052b4a05204a053f40051240052528053f00052e00052300056a9c01629c01619c015c9c01569c01154e014e4201011001002a2c002a24002a2f00425400422c004224005884004a50005848004a4000582400401400a12c009f00008b0000e2fc00b6f8009ef4008af40080c8007ec8007ac800e6b800e4b800e2b8009ab4007eb4007cb000e6a000b69c009c8c009a8800b684009c84006284006084009c80008a80007e80006080004a80006a78004a7800605c004a5c00e658009a5800b654006a54006454004e54004a5000e64c00e24c00b64c005a4c00404c00b648006a48006448005a48004248004048008240006a40006a38002a38008234007e18005c18004618006414005a14004e14004214002c1400d20c00800800a000001000165dcd165dc51341c52cb7a521b7a56ad36d27d36d15d36d3ec16d3dc16d3e396d3d376d12276d737f2d735d2d50512d0d3d056c2d05572d056c05055705056c03054f43014e43014b43014543010543010143014f05017140fd630afd4f42f54e42f54542f50542f5692cd5402cd56926d50e20d5692ccd6926cd054ec9014ec9692cc9402cc93f2cc93d2cc93f2ac9062ac9052ac96926c93f2cc53e2cc51754c13f2cc13e2cc173e8b972e8b971e8b9737eb9727eb9482cb9402cb94d66b53f66b51366b51266b50566b54164b13e64b13d64b14b42b10542b10142b15b38b14062ad3d62ad305ea9692ca17326a16926a16c9e9d639e9d579e9d059e9d692c9d5b269d69249d6c049d63049d57049d417c95407c953d7c95482c8d402c8d4e268d660c8d4d5089484289059e854e8a854e72853164853064854b4e85324485322a856926855b26854f7c81454c813f4c81134c81124c81054c814e42814542814f3881358279252879660c75204c715b26713126712626712026715bd26d69066d25825d25205d737e593164593064594d50594842594042597326594e7255692c55352c55322c55272c555b2655257c515bd24d4e8a4d737e4d717e4d4e7e4d457e4d337e4d267e4d217e4d207e4d31644d45424d69064d4e044d6c9e49639e49579e494e7e49337e49267e49217e49207e494f4e494f42493526493226496c04496304495704494f04494e0449358241257c41414041413c41411c41416439414239154239207c35416435414235352a2d272a2d262a2d6a0629237c191d7c193e1e193f0a192e0a19260a19230a19150a19337e152e7e15277e15267e15237e15217e15167e15157e150c7e150b7e152d64151664154142153f42153e4215412c152704150c0215279e11219e116ad20d69b60d137e09416409154e09414209404209412c090cda05279e05219e05414005404005505001412c01080e01003c5000547800545c0064c40064c00062c00064b00062ac005ea8007284006284006084004c84007254006a54006454006254006054004e54004c540062340042340064140064c70064c30064bf00d37000d36c00d32c00e70000e6fc00e4fc00e2fc009cfc00c0f8009ef800c0f4009acc0066c800e8b800d2b80066b400a0a0009aa00096a00066a0009e9c00969c009698008a98007e98008294007c94006488009e84009c84009084008a84008284008084007e8400728400e280008280008080008278007c74009e70007e7000825c00d258008258007e58006a58006458006258006058005c58004e5800d254008254008054007e54007254005c5400d24c007e4c006a4c00644c00624c00d248007e48004a40007c3c006438004238007e34007c3400643400dc3000da3000802c007e14006414005c14005814004214002c1400d210002a10006408004e08002408006600000e0020e5c516b5a515b5a513b5a512b5a504b5a5167fa5157fa5047fa51227a53e39813d378169b5713de96d2ce96d21e96d1cc16d1bc16d69b56d69b52d697f2d695d2d577f055765050265056c0305737f01737b0171e6fd4082fd7342fd7242fd7142fd6c42fd0142fd0d28fd660cfd630afd5704fd6c02fd4f5af94f44f96040f96c2cf9572cf94f2cf9052cf90d28f95704f94f04f96c02f96040f54f04f52070e56944d55a2cd55a26d5059ecd4d46cd6944cd4d26cd4d00cd4b00cd6944c93f2cc90d28c95704c93f2cc53f2cc1747eb9697eb94242b94042b93344b54d38b56c2cb5572cb54b2cb53f2cb5332cb5052cb50542b13f2ab15090a15046a14d46a14d2ca14b2ca14d26a14f7e9d4f429d4b2c9d4f009d4542993f42990242993f40994b2c993f2c993f24996c02996b02996b00993f00993f42954140953f40953e40951040953f2c953f24953f0095509a8d4e9a8d422a8d402a8d3566893266894f42894d2c89352c89322c894d2689458c854282854082854f7e85487e85457e85427e85417e85407e853f2a853f26856c04854f04854e04853904856c02853f00853f9681408281417e81417c817242813f42816038816034813f26813f0081417e79417c793f42793e7e754d46714f44714f26713f267141645d414c5d6c9e59579e59059e594d96593f96592e9659417e594b66593566593266593166593066596950595a50592750592650592550594f2a59412a59402a596926594d26593f26592e26596c04595704594d00593f00592e00593f96552e96554282554082554f7e55427e55417e55407e553970556924553f24552e24553904553f00552e0055327c51254051202051697e4d4d7e4d35664d32664d31664d3f5c4d4d464d71444d69444d4f444d4f2c4d4f044d697e493f5c49207c41414c41262e413e283d328c39218c39217e39157e39210439417e353f42353e42353f08356ed6316dd631332c3142822d40822d427e2d417e2d407e2d356629332c293326293f5c19328c15218c151666153f44152e08152c04152104151604150c02153f00152e0015169e113f96114f721115701135660d32660d27500d332c0d282c0d33260d328c09417e09217e09167e09157e09327c09267c09217c09207c09157c093f42093e42093d42092c42091542091242092700091200090cd605414c05404c05314c05214c05124c053e4005322e05272e05262e053f2a056bc4016c9e016b9e01639e01579e01019e01165001083001013001332c01070a016c04015704014f0401008afc0084fc0082fc0080fc007e74007e50007e40007e38007e0800d36800e8fc00e4fc00e2fc00d2fc009efc0096fc00e8f400e6f4009ee4009ecc008cc80096b8007eb8009eb400e8b000d2a00090a000d29c008098008094007a94009a8c00848c00808c007c8c00e28800d288009e8800668800e88400e68400e48400e28400d284009e84009684008c84007e84009680007c80007080007c78007c7400c070007e7000c06c00c06800645c004e5c004c5c00b458009e5800965800665800505800b454009654007e54007054007e50007c5000645000b44c00664c005c4c00b448005c48007c3c00643800423400d630007e2c004614004414009610007e10005c10004e10004210002c10007c08004e08004208002c08002a0800260800d80000d60000d40000c60000c40000ae00009e00007e00003000002c00002a00000a000004003de9cd21e9cd21e9c922e9c521e9c522e1c522e9c10005b10005ad0005a92db3a52cb3a528b3a527b3a522b3a521b3a513b3a512b3a5212da5152da51227a500058d00058920d3811cd3811bd3811ad3811cbd811bbd811abd811ca3791ba3791aa3793eb36d3db36d2cb36d27b36d21b36d12b36d69d169152d6912276912276500055d00053d73e8fd72e8fd71e8fd72e6fd71e6fd6966fd7446fd7346fd6c46fd6946fd6346fd5a46fd5746fd4f46fd4b46fd0546fd0346fd7444fd7344fd5a44fd7442fd5a42fd692cfd5a2cfd5944f96c04f95704f94f04f97442f55b42f55942f57440f54f9ce5204ce1152ce16936d54f98cd6938cd467cc94666c90d66c96936c96946b96346b94b46b90546b93f44b93344b91226b9660cb94f9cb54e72b55944b56938b56c04b55704b54f04b57442b15942b16938b1484ea16944a16938a104509d69389d408299417c99407c993d7c99385099408295414c954040953d40956c968d69968d63968d5a968d57968d42968d40968d3e968d4d7e8d69668d5a508d6c068d6c048d57048d4f98895a5089595089694689334689693889692c89332c894f0489467c854f5c855a4e85594e853f4e85024e85394c856946854b4685464685744485694485464085693885692a854b2a85467c81417c81407c813d7c81407a81414c813e4c816946814b4681744481694481693881461a813e20796c96756396755a96755796753e96755a50756c06756c04755704753f46713f267132205d27205d26205d4f98596966595a50593850596946595a46594b46593346592846590446594c44593d42594d26593f26594f04593f4e55024e556946555b46555a46554b46553f24556c02553900553f22513f20513e20513220514d7e4d69664d5a504d59504d69464d3f464d33464d5a444d59444d2e444d5a3a4d593a4d333a4d5a244d59244d5a4e49594e495a4c49254c493f46495a3a49593a49333a493f46453f2045327c41277c41267c413e1c3d327c39217c39157c39338c35215c356b06313f4e2d3f122d6b06293f46253f46213f062114201d2e8e19239615338c15238c15225c15230015238c11287011215c114b00113f00112e001162d60d23960d1d960d3f460d277e09167e093e5a09165a09224609214609164609134609133a09238c053f4605152005142005189601055a01025a013f4601164601154601050801000800 90 0 15 92 0 15 (.L 82 0x6bc4016b4c0100d69800d60000c40000ad8900af596bca996bae99652a99572a9965d8556c82555782556c7e55577e556c7c55577c55654c5557e20162d4016bca016bae0157820100e35c00d90400af0400d8fc00aefc00d8f800aef800ca9800ae9800ae5400d40000ca0000ae0000cd95713b5d71015d6c5b05575b055746fd6c24fd5724fd6c00fd6c5af9575af96cdcb557dcb56e66b56e42b56e2ab56c24b55724b565d89957d89965cc99572499660c99650c99660099572a8d6ecc856e2a8557d8556ecc5557245565145565065557d84926121926101966e6016be2016ae20165d80157d8016ab8016c4c0165140100b800 0 107))) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R2_pos2 : ckA 12 65 2 10 9 97 0x8a91ba31b931a9318a316a31a531b431a4319431843164315431b521952165219421842174216421542183217321632153211a4119411541153115210a410941054105310521ba40b940a9408a406a406940b540a5409540ba30b930a9308a306a30b530a5309530853075306530b430a430943054302a90b520a520952085206520b420a4209420842074205420b320a32093208320532043201a40194015401a30193015301430142013200a4009400a3005300430042003200932093304220423 [] [(74, 3, 0), (3, 75, 0)] [(0, 11, 15, 0, 4, 15)] (.R 1442 0x7ad800b2cc00acc000acbc00acb800aca000ac9c009e9c00929000909000649000928c00908c006e8c00ac88009288009088007288006c8800ae7c00ac7c00a07c00847c007e7c007a7c006e7c005e7c00be7800ac7800927800907800647800527800ac7400907400527400ac70006a7000a064009264009064005e6400ac6000a260009a6000986000866000ac5c009e5c00985c00865c00825c00ac58007e54009650003e4c003e4800644000443c00423c006c3400243400223400382c005014006e08005008003e0800320800160030ab593095592f95592e95592895592795592295591e95591d95591c955918955917955916955918934527053d17053d18933518913117913114c12d18910d17910d1705051534fd5004dd4204dd3d50d95904cd1000c94a30bd3d52a10552a1493091483091320091373c8d373a8d49308d48308d492e8d482e8d373c89393a89363a893738893638894a30894930894830894a2c89492c89482c89373c85363a8537368536368542807d3d3c7d373c7d56307d3f307d2f307d2f207d57047d50047d42047d3d047d42007d3d6e795f3e794a30794930794830792930793d0479320079396c75386c753c4a75373c754a30754830752930754a2e75482e75292e75356c71373c71363a714a30714a2c710b1871373c6d363a6d3f50692840694930654830652f30652f2065500465565e614a5e61495e61485e613f5e613f5061570461500461505c5d4a5c5d495c5d485c5d4c305d3f34551f204d396c49386c493726491f1e49362445293e412f304122463d21463d293e3d322e3d312e3d365035363a353634351234351134351c1a31297a15337a09286809375e091e5e092830091f3009193009103009372605131a05427e013266010f46010b1a010066000084fc007acc00aac00094c0006cbc00a0b80094b80092b8007aa40094a0007ea00068a000a29c009a9c00949c00789400508000be7c00847c00807c006e7800ae74006c7400ac70007e6800506800a26000a060009a60009860009460009260009060005e6000526000a05c00985c00945c00925c00905c00645c00625c00605c005c5c00525c00945800925800905800c050006e4c006c48004648003e4000463c003e3c005034003834003434002634007a2c005214005e08004e08003008002e08002008001a000fbd650fbb6131836116a9593183590283592f7f592e7f59285359275359307f5516bb510f07452e0541180541170541579f3114672d569d29162f29160729162f251607250f072557a92156a921162f211607210f072118010d17010d56b10558a105569f0556a8fd55a8fd5580fd4280fd152efd4204fd1e04f55078dd425edd0250d92804d11468cd3d64cd3d04cd5904c95704c95604c94f04c9555cc13f5cc14a30c13f00c1315cbd3650bd4204bd5580b9407eb94a30b94930b94800b94000b93f00b956a8a5547ea53d50a51730a54204a53d04a53f6ca14a30a13f00a13400a136509d51309d4d309d4a309d3c7a953d6495324691492091480091325c8d37488d49208d48008d374889394689363c894a2089492089480089374885363c85283c812830813d3c7d373c7d2f3c7d023c7d5f067d3d047d42007d40007d3f007d02007d376c793748792f4879024879224679214679204679323a79313a795f20794a20794920795f14794a1479491479480079290079396c75386c75376c753d6475325c75315c752d5c752c5c752b5c753946753646753246753146752e4675254675214475363c755f20754a20755f12754a1275570275480075290075376c71384471354471363c714a20710c1a715802715602713f0071376c6d363c6d363c693f30692830693f00692f20654a50614950614850613f50613250613150613050612f50612950612750610250612f4861024861293e61203461322e61312e61302e614320615106614d06614c06614a06614906614806614a5c5d495c5d485c5d3f5c5d325c5d315c5d305c5d025c5d43465d32465d31465d30465d2e465d293e5d2e305d1f305d57065d56065d4c065d4a065d49065d48065d0034551d34514f0451600251376c4d37484d2f484d363c4d313c4d2e3c4d243c4d233c4d223c4d213c4d31244d1f204d3f004d396c49386c49376c49315c493946493646493146492e4649363c49233a491f1e493f0049363c453250412750414348412f4841024841224641214641293e41433c41243c41223c41213c411f3c411d3c411c3c411b3c41003c414332412432411f32413230412830412730412430412330412230411f30411e30411d30411c30411b3041321e415106414a0641490641480641325c3d315c3d32463d31463d2e463d293e3d1f323d1f303d232e3d23203d19203d18203d00203d133c352834351e34351d34351c34351334351234351134350034352830351c2a351a2a35182a351a28353d642d5f06294a06294906295f06254a06250034191a281929041551940d4d940d4c940d49940d48940d09140d57b00956b00957a00952a0094fa009598e09508e094f82093f80092f7e092e7e09297e09287e09277e092f680924680960b005377a051d34051c34051b34050034051f30051a2805181005180e05150e05080e051f0605488601428001427e01027e010b68010468010266013250013050010b50010450013348012848011e48011848013046011d46011746010d46011c44011a40011540011d3c011c3c011a3c01183c01173c01153c01133c01123c01103c010d3c01103201009f040082c400be2800140c008208008d0700262b00b31c00a11c00a11800a10400a0f000464c003c4c004640003c40004634003c34003c2800a00800b140005c8c00be78005c78005078005c60005060005c4c00504c00504000101c00b008008008000e04005c00005000001c1f00c16000b56000ab0000850000a8fc0080fc007ed8007ec0007ebc006cbc00aab80080b8007eb8006cb80064ac006ca0006890006c8c006c78006850006c4c003240002a38002a34002a1c008008007e08006808006608006408003208008000007e00006800008b030088ff00b76800b96000a74800b14000af3c00a13c00ad3800a11c00991400911000990c00910c009f04007ed80072d8007ac80068c80066c80064c40090bc0090b8007ea40094a00092a00090a0007ea0007aa00068a0005ea00052a000949c007e9c00649c005c9c00529c00509c00909000689000669000649000509000908c00728c004e8c009088007a7c006e7c008678007a78004878003e78004674003e74003c74004470003e70003c70003a7000426c003c6c00386c008664005e64003e6400ae6000ac60008660004860003e6000346000326000ae5c00ac5c00865c00465c003e5c003c5c00305c00ba5800ac5800a858004458002e5800345400465000345000344c003448003e0c002e0c002c0c00a008009e08005208003e0800320800280800a604009000005200005000003e00003c00003a00003800003400003200003000002e00002a0000b96f00a34e00a34a00994200993e00993a0074e70060c6004ca6004ca2004c9e00347e00347a00347600347200346e00286600286200285e00285a00bb7000bd6400bb6000b15800af5800ad5400bb5000af5000ad5000ab5000b14000af3c00ad38009f3400af3000a93000a330009b3000a92000992000b31c00b11c008b1000990c00910c00890c00b10400ab0000a8fc0076e80078dc0064c00062c000aab80064b80062b80060b8006ca00064a00062a00060a0005ca000549800728c00648c00628c00608c004a8c004688004684004484004680006c78006478006278005c78004678004478004278004068003c68003a6800386800366800ae6000ac60006460006260006060005c60005060004e60004660004460004060003c60003a6000386000366000346000ae5c00ac5c00ac5800a858004054003c54003854003054002e54009e50004c50003450002a5000ae4000324000304000ae3c006c34003034002a3400283400ae0c00ac0c008404007a0400b15f00b15b00b15700b15300851e007d0e00468b004687004683001042000c3600bf7800bf7400bb7000b76800bd6400c16000bb6000b96000b56000b36000b35c00b15c00b15800af5800ad5400bb5000af5000ad5000ab5000b34c00af4800a74800a54400b14000af4000a54000af3c00ad3c00a13c00ad3800a334009f3400af3000a93000a330009f30009b3000c12c009f2c00a328009d28009b2800992800a324009b2400952400a92000992000952000b31c00b11c00a11c00a118009914009110008b1000990c00910c00890c00b30800b108008f0800b10400ad0400a104009f0400ab0000850000a8fc0084fc0080fc00a0f0007af0007aec0076e80072e000a0dc0084dc007edc007adc0078dc0072dc0070dc007ed8007ad80072d80070d8006ed80070d4006cd40096cc007acc0068cc00aec800acc8009ec80068c80066c800acc40064c400aac00094c0007ec00064c00062c00094bc0092bc0090bc007ebc006ebc006cbc0068bc0062bc0094b80092b80090b80080b8007eb8006cb80064b80062b80060b8005eb8005cb4005cb0005ab00064ac005cac005aac0058ac007ea4007aa4006ea40094a00092a00090a0007ea0006ca00068a00064a00062a00060a0005ea0005ca00052a000949c007e9c00649c005c9c00529c00509c005498007894006494009090008690006e90006890006690006490005e9000509000908c00868c00728c006e8c006c8c00648c00628c00608c005c8c004e8c004a8c00488c009088007088006e88006c88006a88004888004688006e84006c84004884004684004484005080004680007a7c006e7c005e7c00527c00487c00be78008678006c78006478006278005c78005278005078004878004678004478004278004078003e7800be7400ba74007074005a74005874005674005274004e74004674004474004274003e74003c7400ba7000b870005870005670004470004270003e70003c70003a7000566c00426c003c6c003a6c00386c005068004c68004068003c68003a68003868003668008664005e64004864003e6400ae6000ac60008660006460006260006060005c60005060004e60004860004660004460004060003e60003c60003a6000386000366000346000326000ae5c00ac5c00865c00465c003e5c003c5c003a5c00385c00305c00ba5800ac5800a858004458003858002e58004054003c54003854003454003054002e5400c050009e50004650004450003450002a50006c4c00624c005c4c00504c00464c00444c00424c003e4c003c4c00344c007048003e48003c48003a48003448002648003c4400384400344400244400be4000ae40006440005040004e40004640004440003c40003a4000384000364000324000304000264000bc3c00ba3c00b23c00b03c00ae3c00443c00423c003a3c00383c00363c00323c00303c002e3c00243c00203c002a38006c34003034002a34002834002634002434002234001a30007a2c00682c00642c00502c001a2c00182c00be28003c2800be24003a2400142400302000301c002a1c00101c002818000e18007a14000c14006810005010000a1000be0c00bc0c00ae0c00ac0c00940c00300c002e0c002c0c00200c001e0c00140c00120c00100c00b20800b00800ae0800ac0800a40800a008009e08008e08008408008208008008007e08007a08007808007008006e08006c08006808006608002808000a0800c00400b20400b00400ae0400ac0400a604008404007a04006e04003004002a04002804001e04001a04001004000e04000c04000a04000604009000008600008000007e00007c00006e00006800006600006000005e00005c00005200005000004800004600004400004200004000003e00003c00003a00003800003400003200003000002e00002a00000400 0 11 15 0 4 15 (.LM 575 0xb23c59a63d598e3d59563d2b363d53243d59023d0f360500566c00a648003640008e3c00363c2b586d10426d0f426d2c386d530449530249216e4147b03d216e3d2b583d2c383d2b383d53043d47043d53a4090f3809522409126e0500b2ac006e8400587000567000a44800b03c00a408003808002408006e042b65650f0365024f490138dd52209d3738853736852c5a712b5a712d3a7137386d521e4952ae4152a0412750415038412138411b384150304152ae3d58a03d52a03d2c5a3d2b5a3d2d3a3d2c3a3d2b3a3d58383d50383d21383d1b383d01383d50303d59023d1c78091c70091270091c6e09276c091246091200091246051c42053738050f3805212205370005124601010e01003a48004e7400424400b2c800a49c006c9c005a7400587400567400a070007870006e7000587000567000427000a06000464800424400ae4000504000384000ae3c00a43c003a3c00383c00363c007008000e0032af651cb9610f215d27a34910a3490fa3491c3b415704c9105ea1365c9d52309d50ae752d5c752c5c752b5c75504475573c752e3c75502e752e24753c44713744711044710f44713c3a71502e7152ae6150ae6150206150ae5d2e2649232649216c45506e412f6e41226e41216e411c6e411b6e41573c4159843d58843d47843d226e3d1d6e3d1c6e3d1b6e3d58623d42463d57443d50443d423a3d59043d58043d57043d50043d47043d42043d124609573c09383a09572e09238405070c01003444004c68005cb4005cb0005ab00064ac005cac005aac0058ac005c9c005498005a74005874005674004648005cb7005cb3005caf005cab00aec800b0c4005eb8005ea000a29c00848c00ae8800a088007888006e88006c8400ae78005c7800ae74008474007874007074006e7400b87000a07000707000ae60006e6000ae5c005c4c00464c007048006e4800a240006e4000a23c008e3c006e3c00623c004e08004608002e08001e08005e00000c001cbb7131ad6132ad5d329f5d229f5d1e9f5d1d9f5d189f5d179f5d279b451093450f9345279f35013add5662c94f4ec94f30c9563cc52f3ca12f26a1426e8d423a8d42008d3c3a89373a893738894f30894f2c894f2889372689371e89500089370089373a85363885373685363685372685371e85370085315e792e5e794f30793126792e26795704793c7a75387275426e753c6e75396e75386e754f30754f2e754f28753724753720755704755004754f0475420475500075370075377e71387271396e71396c715d3a71373a71372071500071370071373a6d36386d37206157045d50045d1d4451377e4d3f5e4d315e4d2e5e4d23484d22484d21484d37204d37004d377e49387249396e49386e49371e493700492138451c1a4537524157044150044131643d37523d32443d50043d47043d1c6c351e6e091d6e09126e091d6c091c6c09126c09273a09173a09123a090f3a092300090f00091d44050f4405232805222805372405018401134801072a01012a012f2601060a014204010078dc0072dc0070dc006e080084dc007edc00acc800acc4006ea4009e9c00649c00648800ac78005e7800ba74008474007a74006e74007e70006c70009e60006e60009e5c009e58009e50004650004450007e4c005e4c00484c007e48006e48006c44009240005e4000524000a03c00923c00643c00523c006c08004608003c08003a0800240800200800a000008400006e00002a00002600002400000a000004001dbf7518995d17995d22915d1e915d1d915d10915d0f915d1e915918a34917834100054127ad3d22ad3d1ead3d1dad3d18ad3d17ad3d16ad3d18993d14973d1887311787310f21250f2121000509423edd3f3edd5966c95660c9565cc95650c90f46c9563cc95630c95604c95660c5565cc55650c55630c5562ec5562ec1562eb9373ca50f20a55630a132469d56309d51309d4d309d32488d324889563889563089484879563e792f3e795630795726795626792f26795704793d6c75425275484675374675024675563e75503e753d3e755f3c75563c753d38755630755624755024753d6c71396c71386c71386a713944713644713f3e71563c713d1671373e613720614f2e59231a51221a51565e4d573e4d563e4d3f3e4d2f3e4d243e4d37204d57044d374649024649563e49503e493f3e49371e49361a45494841484841373e412f3e41493c41483c41293c415032414932414832412f3241491e41481e4157044150044149463d48463d49443d21443d373e3d50323d49323d48323d32203d236c35226c35236e091e6e093650091e50091e3e091d3e09133e09103e09103209563009373e05121a05111a05157e01055001025001373e01133e01123e01050801000800 15)) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_R2_pos0 : ckA 13 321 2 11 9 111 0x9ba18ba1cb31ca31ba319b316b31c531b531c431b431a43184315431c5216521c421a4219421842174215421b3219321832173216321532143211b411a4115411b311531143115210ba10b410a4105410b31053104310521cba05ba0cb40ca40ba409b406b406a40c540b540a5406540cb30ca30ba309b306b30c530b530a53095306530c430b430a43054302ba0c520b520a52095206520c420b420a420942064205420c320b320a32093206320532043201b401a4015401b301a30153014301520142013200b400a400b30053004300520042003200a320a3304220423 [] [(85, 3, 0), (3, 86, 0)] [(0, 12, 15, 0, 4, 15), (0, 87, 15, 0, 84, 15), (0, 87, 15, 0, 86, 15)] (.R 1666 0xd8e800d6e80080e40090d400c4c40080c40082b0006aac00a89c00a69c00689c00a89800a69800849800749800a89400a694007894007294006a9400c88800c48800a288009288008a8800808800748800628800d88400d68400c48400a88400a684008c8400848400588400708000588000707c00a87000a670008a7000627000c46c008a5c00ae58008c54008454004454007050004450004a4400484400743c00723c00283c00263c007434007234007430007230004030003e30003a3000621400561400ca0c00c80c007408006a080056080044080038080018003a45ad2145ad31ab8921ab891bab8916dd5d6593155e9315519315059315048715173b15046d0d6c42e90d1ee90c1ee95e04e95104e94904e94056e50d1ee50c1ee5438cd94804d564bac55536c56404c55d04c54004c564bab16b44b14136b15e04b1478aad4058ad0558ad3500ad54369d53369d34009d4242993a42993a40995436995336995434995334993a42953c40953940953a3e95393e955436955336955432955332953500953a42913940913a3e91393e916bd889498e89488e894042893f42893a42896236894536893136890536893124896504896404895e04895104894904894004894900894274854074853f7485466c85464c85364c856c44855536855436855336852c36854604854004853c72813b72813872813f50813a42812c36812c34810c1a8135008138727d3a427d39407d0c1a7d4556753956752b46753a42753940750c1a755436715336714536713136713124716504715e047151047162626d55626d54626d53626d45626d45566d49046d546069536069453a5d4274552c24552224554604553c72513b72513872513f5051284c51254c513a2a512c22512222510d1e513a2a4d39284d2c4449313649254c45244c452c44453034453a563d39563d39403d3a3a3d393a3d143a3d133a3d3a2a3d201e351f1e351d1e353f80313c80313a80313980312c8031314e312c4e312c80151b6e153104152204151b04153a801165da0d64da0d3580092b6c093a62092162091562092b36092236091c36091236092c80053a2a05151e05498a01346a01114c010c1e01006a0000bd1400a314009314008d0c0080d400bac40072c400a8c000a2c000d8b000d6b000bab00080b0008aac006cac007ea0008c98006c9800568c00d88800d68800ca8800ac88009288009088008e88007484006c84007280006a80008a74005674008a7000aa6c00a86c00a66c006e6c00626c00586c00a86800a66800606800586800a86400a66400dc58005258007454007250004c50004448004c4400444400444000563c00403c003e3c003a3c002a3c008030004e3000742c00581400861000801000da0c006208005808003608002408001e0011d7956dc99511d59167cd913f91913a8f89318b8963c97563b95d166b5d62b55519355119075111075163c34d62c34d19354d19074d11074d67cb453c054539054530054564bb413905252b05251b052564bb215cbb2157b9216593216493215e932151932162b51d318b1d65c31562c315498f151735156505155e051551051549051546010d2105010072f15162e94962e95e0ae94556e50256e52b04d94300d9206cd51f6cd5166cd54068d54004d54060c53956c56404c55d04c55104c54904c54004c53b78c13c72c13b72c14068c15436c15300c162c2b1618ab14056b11a36b16c06b16b06b15606b16504b16404b15e04b15d04b14904b14004b16502b14772ad4572ad3c72ad3a72ad4700ad4500ad3600ad3956a93f80a14068a1344c9d54249d53009d47009d45009d3460993a4e994234995424995300994600993600993a4e953c4c953942955424955300953a4e913c4c91384a913942912b428d2b368d4042893f42893a42893942893142890242896c06896b06895606894004896502894900894800894700894500893900890200893a72853f4e853a4e85364e85314e85024e85254c85244c85234c856c24855524855424856c16855516855416855300854700854600853600852c00853c72813b72813a72813872814068813460812f60812e60813c4c81394c81344c81304c81284c81244a81394281362c816c24810d1e816c14813600812c00813a727d3b4a7d384a7d39427d362c7d0d1e7d64027d45007d3a72752446753942754536752b36750d1e7545007567d87131247145007155566d54566d53566d45566d31566d2c566d02566d314e6d024e6d2c446d233a6d37306d25246d55066d54066d53066d546069536069456069304c692c4469303669223669540669530669003a5d293a59203a591f3a595c04596e02593c72553b72553a72553a4e55314e55024e553c42553b42553942553042552f42552e42552742552642552542552442552042553c28553b28552f28552e28552c24552224554700554500553c72513b72513a72513872513460512f60512e60513c4c51394c51344c51304c51284c513942512640512c22512222510d1e514500513a724d39424d314e49024e49254c492c44492742492542492242492042491f42490042492738492238493036492736492636492536492236492136492036491f3649560649550649540649530649304c452c44452238452236452634452624451c24451b24450024452238412236411c24411b244115423d2b3a3d213a3d203a3d1f3a3d153a3d143a3d133a3d003a3d2b363d202e3d1f2e3d1d2e3d1b2e3d1d2c3d3a1a3d3a80353f80313a80314068312700313a722d3a4e2d27422d6c062d55062d54062d6c06291f3a1d003a1d1d2c1d3f80153a80154504152c04153a80114068114500114300116dac0d54aa0d53aa0d45aa0d2c440d27420d27360d21240d0a160d63c80963ba095cba0965a2095da2095c9009458e09318a09308a092c8a092b8a09316c09276c090c6c096ec8053a80052c44052c3a05203a051f3a05003a052236051d2c051b12051b1005171005091005220605539601498e01488e01498a01398a01028a014a88013c72010c6c01046c01026a013956013456010c56010456013f4e01364e01354e012b4e01214e013c4c01204c010f4c011f4a011d46011746013942012042011f42011d42011742011542011442011242010f420112380100b92000a120008d0c0090fc00a2f00090ec0090e800a2e40090e0008cd80090d400d82c00722c002a2c001614002a0c00160c009008008c08001604009000008c0000160000a123009d1b002a2f00cb4400bd4400bb4400bb4000b13800bb20004c54004254004c48004248004c3c00423c00422c00420c00ba0800c97400c96000609800d88400608400568400606c00566c00605800605400565400604800562c00122000c018001c1800c808008e08001004006000005600002023001c1b00dd9000db9000cd9000931c00911c00c314008f14008ee8008ee4008ae4008ec4008ac40072c4008ac00072c00072ac008e9c008a9c006c9c007298007284006c58007254003848002e40002e3c002e3800722c002e20008a10008e08008a08006c08006a0800380800cc04008e00008a00008800007200006c00009f1f009b1700991300d19800d39000c97400c77000bb7000c56800bb4400b33c00a73400a53000a72c00b920008ae40078e4008cd80086d80080d0006cd0006ad00068cc00a6c400a6c00078c000acb0008ab000aaac00a8ac00a6ac008aac0080ac006cac006aac0062ac0058ac0060a80056a800a69c007e9c006c9c006a9c00689c00569c00a69800789800a694008488008088007e88007488007288008084004e84004484004c80004480004280004a7c00447c00427c00407c00d87000ce7000ca7000c47000747000727000627000447000c46c004e6c00446c003a6c00386c004c68004468003668004a64003464006e60003c60003a5c004c58003a58004054003a54003a5000c01800440c00340c00320c00ba0800b808005808004408003808002c0800c00400a600005800005600004400004200004000003e00003a00003800002e0000d3a300bf8200b37600b37200b36e00b36a007af30064ce0052b20052ae0052aa003a8a003a86003a82003a7e002c72002c6e002c6a002c6600d7a400d5a400d79400d59000c78400c58400c97400c77000c56800c36400bf6400c34c00b34c00c34800cb4400c94400bd4400c940009f3400a72c009b2c00c92000c51c00c31400c8fc007cf4007eec00c4e8007ee8007ee00078c00076c00068c00064c00078ac0072ac0068ac0060ac005ca4005aa4007898006898005098004c94004c90004a90004c8c007884007684007284006084005e84005c84004c84004a84004884004678004874004674004274004074003e74003c7400c47000c46c00606c00566c004c6c004a6c00466c00426c00406c003e6c003a6c00366000465c00425c00405c003e5c00365c00345c00305c00b858007858005258003a58002e5800c44800384800364800783c00743c00723c00363c002e3c002c3c00c40c00920400800400c98f00c98b00c98700934600872e004c97004c93004c8f00124a000e3e00d9ac00d9a800d7a800d9a400d7a400d5a400d99c00d19800cf9800db9400d79400cf9400dd9000db9000d59000d39000cf9000cd9000cb9000c98c00cb8400c78400c58400cf8000cb8000cb7800c17800c97400c77400c77000bb7000c56c00c56800c36400bf6400c96000dd5c00b95c00db5800c55800b75800b55400ab5000c34c00b34c00ab4c00cb4400c94400bd4400bb4400c94000c74000bb4000b33c00b13800a734009f3400a53000a72c009b2c00cb2400c92400bd2400a32400cb2000c92000c72000bd2000bb2000b92000af2000a32000a12000932000c51c00b51c00951c00931c00911c00931800c31400ab1400a914009514009314008f14009510008d0c008b0c00950800c8fc0090fc0080fc0080f8007cf400a2f00080f00092ec0090ec007eec0078ec00c4e800bce800b6e800a2e80092e80090e8008ee8008ae80084e80080e8007ee80078e80076e800a2e40092e4008ee4008ae40080e40078e40076e40074e40090e0007ee00076e00072e0008cd80086d800aed40090d40080d4007ed4006cd4006cd0006ad00068cc00aac400a8c400a6c4008ec4008ac40080c40074c40072c4006cc400a8c000a6c0008ac00078c00076c00074c00072c00068c00064c00062c00072bc0062bc0060bc0074b80072b80062b80060b8005eb8005cb400acb0008ab00084b00082b00080b00074b000aaac00a8ac00a6ac008aac0078ac0072ac006cac006aac0068ac0062ac0060ac0058ac0060a80056a8005ca4005aa4007ea00068a000a69c008e9c008a9c00849c007e9c00749c006c9c006a9c00689c00629c00589c00569c00a698007898007498007298006898006098005098004e9800a694007694007494007294007094005e94004e94004c94007490007290007090005c90004e90004c90004a9000568c004c8c00488c008488008088007e88007488007288006288005888004e8800d884007884007684007284006084005e84005c84005884005684004e84004c84004a8400488400468400448400d88000d68000d480008480007680007080005e80005c80005880005480004c80004a8000488000448000428000d47c00d27c005c7c004a7c00487c00447c00427c00407c004678005874005674005274004874004674004274004074003e74003c7400d87000ce7000ca7000c470007470007270006270004e7000447000c46c00826c006e6c00606c00566c004e6c004c6c004a6c00466c00446c00426c00406c003e6c003a6c00386c008468004c68004468004068003668004a64003464006e60003c6000366000465c00425c00405c003e5c003a5c00365c00345c00305c00dc5800b858007858004c58004a58004858003a58002e58007854007654007254006054005e54005c54005854005654004c54004a54004854004454004254004054003a54007650007050005e50005c50005850004a50004450004250004050003a50002a5000424c003e4c003a4c002a4c00284c00d84800c448006048004c48004a48004248004048003e48003848003648002a4800d64400d44400ca4400c844008444005444004a44004844004044003e44003844003644003444002a44002844002444003840003640002e4000264000244000783c00743c00723c00363c002e3c002c3c002a3c00283c00263c00203c002e38002638008034007834007434007234002834001e34001c34008030007e30007830007430007230006c30006830006230006030005e30005c30005830005630002630001e30001a3000d82c00722c00562c00422c002a2c00d828004028001628003824003624001624003620002e20001220002c1c001e1c00101c00c018008218001c1800bc14009214008014007e14007614007414006e14001a14001614000e14000c14008a10008010007410006c10006810005610001810000a1000da0c00d80c00d60c00ce0c00cc0c00ca0c00c80c00c40c00ac0c00aa0c00420c00380c00360c00340c00320c002a0c00240c00220c00160c00140c00120c00ca0800c80800c60800bc0800ba0800b80800a208009208009008008e08008c08008a08008008007e08007808007608007408007208006c08006a08002c08001a08001808000a0800dc0400ce0400cc0400ca0400c80400c00400bc04009204008004007404003604002e04002c04002204001e04001204001004000e04000c04000a0400060400a600009600008e00008a00008800008600007e00007800007400007200006c00006a00006200006000005800005600004e00004c00004a00004800004600004400004200004000003e00003a00003800002e00000400 0 12 15 0 4 15 (.R 1217 0xae0057c601634a0100c69400c60063ba9563a09563ba0163a00100ba9400a09400ba0000a0005dc89550c8955d22955022955dc84550c8455dc80150c801644a0164280164220100c89400c85000c84464a29551289564a25151785151745151725164a24564a20151780100a2f000a2e800a2e400a29400a25000a24400a2005156f15144e95122e95156e551cead6762ad6742ad672aad5122ad51ca95512295512889674e85672a85674e5551ca5151225151ca4551ca01654a01112a0100cec400ce9c00ca9400a28800ca5000ca44005644002a4400ca006738c56700c567389d67009d65bc9551ca8951388951ca7165bc515e745151045165bc452b84451584455e2845144a0965bc015e480100bce800bc9400a29400bc9000ca8800ce7000ca7000bc50008444004a0800ce0000bc005ec0e95e58e95e44e95e0ae95ec0b15e44b15e28b16716ad6590956490956390955e90955d90955190955090955e48956504956404956304955e04955d04955104955ec09160749165c0895ec0895e38895e008967168567c07165c0715ec0716074716044716712716700716716555ec0515e0a5142584542444567cc2d67cc256616256706256606253a5c15145c152e1a1567cc0d66160d25900967cc015ec001602801661601005c9000c0e80074b80072b800c0b00084b00084ac00909400c08800848800845400c050005c3400cc2c00c0001459910003815104f15e0ae95104e96002e95104e53a3eb9393eb90d1eb964d2b14242b1422ab16002b14294ad484895482895482295500095480095487091483e91482291600291424289422a8960028942948548767d48747d48707d486a7d48227d4294554876514874514870512e5e516002512474452b54455104452e3e3d2e3a3d2e0e3d2e18352e0a352e3e3166022d2e3e1d1f0a1d1f021d1f76153a3e152e3e153c3e093a3e09393e09113e091f92052c74052474052274051f74051474050b0a0563b8015d9001509001017401600201005e940090ec0090e80090e00072bc00d2b00094ac0084ac0078ac00749000948400927c006a7c005c7c005c7400945400a250009050005e50005c50004a50009044005444003e30007614003e14001614003e0800280800740400580400440400b80000ae0000a00000900000020014599511039512b7594840ed483eed483ee9013ee94824e94822e94800e94840e1483ee13940bd393ebd3a40b93940b93a3eb9393eb965d6b169d4b16974b16444b14a8ead4274ad3c74ad4a2aad4a00ad1160a93a3e91647e894a8e854a2a854a00852e5e81487e7d357e7d49767d3f767d49747d3f747d3f707d2e5e7d2f407d0c407d352c7d49047d35047d2e48752e2c752e26752e48591f48592e1e594a8e554a8a554a0055647e512f60512e6051654c51644c515e4c51514c51254c514844513f44514840512f40512e40515e0a516504516404515e04515104515100512e484d241e4d4840494822495d90455090453074454840452c4045224045154045643e45483e45243e45013e4565024564024524783d1f783d1f743d2e483d24263d1f7e311f78311f7431205e311f04312e481d24261d1f7e151f74153b60153b40150b2a15141a151404151f7e092576091f76091476091f7409144c09140009144c051f48053a3e05113e052426053a00052c00052200056390015d90015c9001579001509001144c0148400101100100405000548000484c00544400483c003e140095140092ec007eec00d2e8007ee00076c00074c000d6b000d4b000d2b0008eac0074ac0072a8009088007e88008e84009080005e80005c8000907c007e7c00747c005c7c00487c004874005c58004858008e54006050004c5000484c00b648003e48006044005644004044003e4400783c002834007830006014004014002a140076080094000010001fd39125bb8d25b98d12c56d4a4f150c3af1512af15104f14940ed4840ed3f40ed0540ed4904ed693ee95e0ae94840e13f40e1054cc13b2ac13a2ac13a28c10528c1392abd1652b93a2ab9392ab96bd8b16ad8b169d8b16b74b16a74b1422ab14762ad3a62ad1162ad3960a92e5aa56592996492995e92995192990592996504996404995e04995104993c7291387291422a894824893f2489600c893f0089474e85424085059281487e81486a812f60812e608130428130288149727d3f4a7d3a4a7d124a7d114a7d054a7d48407d3f407d49367d242675600c711f4a6d25246d1f246d247859241e592f60552e6055474e554240553b4055486a51302a51262a5124724d487e495b74494874493f74492574491f74493f40494804496592456492455e92455192454874453174452574452074451f7445494c454940453024456504456404455e04455d044551044549044548044524723d3c3e3d3c3a3d3c1a3d3c60353c40351440351f72313c60313c40312272191c7219391c19220a192674152574152274152074151574151474150b74151560153a40152604150b02151274093c6009144c093c40093b40093c2a090bcc052692054a4e013f40013c2a01080e01003a4c0052740052580060bc0060b8005eb80060a8005aa4006a80005e80005c80004a80006a50006050005e50005c50004c50004a50005e300040300060140060bf0060bb0060b700c51400d6e800d4e800d2e800b6e80090e80092e4008ec40062c000d8b000c4b00062ac00949c008e9c008a9c00629c00929800ba9400b894007e94007494007890007290006084009280009080008480007e80007880007680007480006a8000d27c00787c00767c00787400727000926c00746c007858007854007454006054005e54005c54005854004c54007850007650007450006a5000585000c44800744800604800a24400744400483c00723800603400403400743000723000603000ce2c00cc2c007414006014004014002a14006008004c08002208006200000e001fd5a56275156259155174f15160f10260f169d6e96b40e96a40e96940e90140e90c26e9600ce95e0ae95104e94956e54942e5512ae5492ae50c26e55104e54904e51f68d54744c54724c54700c53a2ac10c26c15104c13a2ab96c74b16274b13142ad4736ad512aad3a2aad312aad4a849d4a449d47449d472a9d452a9d47249d4974994940994900993f40953a40950240953a3e955c2c953a2a953a22956502956402956400955d00953a00953a40913c3e913a3e91393e910f3e913a2a913a22913a00914a8e89488e893f2889306285494085472a85302a854724853f80813b78814974814274813f74813c74813b74813a28813a24814904814804813504813a00813a8a7d3b787d3c747d3c727d6a407d3a407d3a247d3a007d3c74753c72753a407539747147446d49426d49246d3a246d3c60593c4a59519255059255478a553a8a552c8a553c74554562553062552f62552e6255264e55254e55244e554928553c28553b28554724553a24552c24555104554700553a00552c00553a8a512c8a513b78514974513f74513c74513b74513568513a22512c22513504513a00512c005130724d243e4d1f1e4d6274494774493062493a5849474449624249494249492a494904493a58455104451f723d3c4a3d252c3d3926393080352080352074351474352004353c74313a40313940313a083167c82d66c82d3a58193080152080151562153a42152004151504150b02153a00153a8a11272a0d3080093c74092074091574091474093072092572092072091f72091472093a40093940091440091140092600091100090bc805204a05114a05262c05252c053a280564ba016592016492015e9201519201019201154e01082e01012e01312a01070a01650401510401490401007ee80078e80076e800747000744c00743c00743400740800d8e800d4e800d2e800c4e80092e8008ae80080c0008ab00074b00092ac00849c007694007090008e8800728800c48400928400628400d68000d48000d280009280008080007480008a7c00727c00687c00727400727000746c00b858006058004c58004a58009254008a54006254004e54008a5000745000685000744c00724c00604c00a84800624800584800584400723800603400403000c82c004414004214008a10007410007208004c08004008002a0800280800240800ca0000c80000c60000bc0000ba0000a200009200007400002e00002a00002800000a0000040020d9ad20d9a920d9a500059500059125a78d00058d21a78912a78900057900057516af710005450005256bd8e96ad8e969d8e96ad6e969d6e96262e96c44e96b44e96244e95e44e95144e94944e94544e90544e96c42e96b42e96c40e9622ae95104e54904e51f4ad1142ad16236c54072c14062c10c62c16244b15e44b15644b14544b13a42b11124b1600cb14990ad486aad5104ad4904ad424c9d3b78953c72953b7295344e953c4a91383e91658a89628a895e8a89518a89398a89477489646289626289650689560689650489510489498c85534e85624485314485623685622a85312a854904854072814958813a4c81024c81354a814044816c4281403e8140727d3c727d3b727d38727d3b707d3c4a7d394a7d45447d40187d391e75658a715e8a71548a71518a71398a71626271544e716506716504713a446d3a246d301e59261e59251e59498c55626255344e556244554544553144552744554642554724553a24554904553a4c51024c514544513a22516502516402513500513a204d3a1e4d391e4d301e4d477449626249544e49534e496244493a44493144495442495342492c4249543849533849313849542249532249544c45534c45544a45244a453a44455438455338453138453a44413a1e4130723d26723d25723d391a3930723520723514723531803120583164062d131e1d2c8219228a153180152280152158152200154500113a0011228a0d1c8a0d2674091574093956091556092144092044091544091244091238092280053a4405141e05131e05178a010556010256013a4401154401144401050801000800 0 87 15 0 84 15 (.R 0 0x0 0 87 15 0 86 15 (.LM 31 0xc40c62ac0d628a0d454e0d62000d62ac01034e0100c558008a0c004e0c00060062595962380d45380d27380d03380100acb000380c00ac005644b11ca80d56240103240100ac8800a87000240056008954007112a80100ac0000a800 3)))) = true := by decide +kernel
private theorem cert_L2_R1_pm2132_BASE : ckA 11 65 2 9 9 112 0x7981a931a83198317931783169319531a4319431843164315431a5216521a42184217421542193218321732163215321432119411841154119311831153114311521098109410841054109310831053104310521a9805980a940a8409840794069406840a5409540854075406540a930a830983079306930a5309530853075306530a43094308430743054302980a5209520852075206520a42094208420742064205420a32093208320732063205320432019401840154019301830153014301520142013200940084009300830053004300520042003200832083304220423 [] [] [(0, 13, 15, 0, 4, 15), (0, 90, 15, 0, 89, 15), (3, 90, 0, 3, 89, 0)] (.R 1846 0xc96400dcf400daf40086f00098dc0086cc0088b8006eb4006ca0008a9c007a9c00a498007e98007898006e9800cc8c00c88c00b28c00b08c00ac8c00a28c009a8c00908c00868c007a8c00668c00dc8800da88009488008a88005c88007684005c8400768000b27400b07400ac7400a27400907400667400c87000947000866c00906000b45c009458008a5800465800765400465400944c006e4c006c4c00a648004c48004a48007a40007840002a40002840007a38007838007a34007834004234004034003c34005a1400a408009208007a08006e08005a08004608003a08001a003d47b52247b517df6964b1655ab749026f49130149120149026f25679b21669b21609b21569b21059b21048d21183d210471196e44f50e20f50d20f56004f55604f54d04f5435af10e20f10d20f14694e14c04dd1300dd1300d966becd6604cd5f04cd4304cd66beb96466b96d46b94438b96004b9435cb5055cb53700b53600a145449d3d449d3d429d3d44993f42993c42993d40993c40995200993700993d44953c42953d40953c40956ddc8d4d968d4c968d43448d42448d3d448d64388d59388d58388d51388d48388d33388d05388d33268d67048d66048d60048d56048d4d048d43048d4d008d457a89437a89427a894a70894a4e89384e896e46892e38894a04894304893f78853e78853b78854252853d44852e38852e36850d1c853700853b78813d44813c42810d1c81485a793c5a792d48793d44793c42790d1c79593875583875513875483875333875332675670475660475600475560475646671596671586671526671516671486671645a71585a71515a71485a715304714d04714a0471435c6d483c613d445d457a592e26592326594a04593f78553e78553b7855425255294e55264e553d2c552e24552324550e20553d2c513c2a5153704d4a704d534e4d4a4e4d384e4d2e464d33384d4a044d37044d534e49264e49254e492e46493636493d5a413c5a413c42413d3c413c3c41153c41143c413d2c412120392020391e20394286353f86353d86353c86352e86353350352e50353d182d2724252e86151c72152304151c04153d86113786092d70093d66092266091666092d38092338091d38091338092e86053d2c051620054d9001526e01496e01366e01124e010d200100a4dc0092dc00a4d80092d800a52700b748006e4c006e0000cd6c00c96000c94400c92000c12000ad20009b200095180086dc00c8cc00becc0078cc00dcb800dab800beb80086b800c8b400b0b400a2b40090b40070b40084a400a69c00949c00709c005a9000dc8c00da8c00ce8c009a8c00988c00968c007a88007088007884006e84009078005a78009074007270006670005c70006c6c005c6c00de5c00545c007a58007854004e5400704c00464c004e48004648004644005a40004240004040003c40002c40008634005034007a30004e2c004e24005c14008c1000861000160c006608005c0800380800260800200012d9ad09d9ad53abad52abad12d9a95abda952aba912db9d09db9d12d99909d99952ab9942999905bf953d97913391912d5d9165cd7d6acb7966bf6d65bd6960bd6955bd69176f6964b16564c7610cc76164bb616bab596bcd556acd5565cd5566bf555ebf5567ad4d21714d20714d17714d1c054d1c014d13014d206f49176f4964c7450cc74564a9453c05352d05351c053566bf315ebf315abd31679b31669b31609b31569b311c05291c012913012967c72164c7216497214d97211837216705216005215605214d05214a011922050d568709537109536f09526f095584f5526ef55666f55366f55266f54d66f5600af5485af1025af14204e12d04e14600e11300e13d84dd2170dd2070dd1770dd436cdd4304dd536ecd526ecd4364cd3c5acd6450cd6604cd5f04cd5604cd5304cd4d04cd4304cd3e7ec93f78c93e78c9436cc964c6b96390b9435ab91b38b96e06b96d06b96704b96604b96004b95f04b94d04b94304b96702b96496b55878b55178b54b78b54878b53d78b55800b55100b54b00b54800b53800b53c5ab13c5aad4286a5436ca5364ea14b00a14800a136649d3d509d45369d53009d4a009d38009d3d50993f4e993c44993d50953f4e953b4c953c44952d44912d389143448d42448d3d448d3c448d33448d02448d6e068d6d068d43048d67028d4d008d4c008d4b008d48008d46008d3c008d02008d3d78894250893d5089385089335089025089264e89254e89244e896e26896e18894b00894a00893800892e00893f78853e78853d78853b7885436c853664853164853064853f4e853c4e85364e85324e85294e85254c853c4485382e856e26850e20856e16855300853800852e00853d78813e4c813b4c813c4481382e810e20816702816602814800813d78792548793c44794838792d38790e2079480079332675480075460075595a71585a71535a71525a71515a71485a71335a71315a712e5a712b5a71025a713350710250712e4671243c7139327126267148646d36646d364e6d324e6d2e466d32386d23386d003c613d865d2a3c5d223c5d213c5d203c5d5e045d6f025d3e78593d78593d50593350590250593e44593c44593244593144593044592844592744592644592544592144593e2a59312a59302a592e26592326594b00594800593f78553e78553d78553b78553664553164553064553f4e553c4e55364e55324e55294e553c44552742552e24552324550e20554800553d78513c4451365a4d315a4d2c5a4d2b5a4d38504d37504d33504d02504d264e4d254e4d2e464d28444d26444d25444d23444d21444d20444d00444d283a4d233a4d36384d32384d31384d2d384d2c384d2b384d28384d23384d22384d21384d20384d17304d36244d31244d6d064d6b064d366449316449364e49324e492e4649233a492338492736492726492226491d26491c2649002649233a452338451d26451c26451644412d3c41223c41213c41203c41163c41153c41143c41003c412d38412130412030411e30411c30411e2e413d1c413d86394286353d8635436c352800353d78313d50312844312314316e06313d782d3c4e2d27422d3c182d6e062d2338292338252736251c1425203c1d003c1d1e2e1d4286153d86154804152e04156502150b02150902153d8611436c1148001146001160c40d2e460d0b180d65cc0965be095ebe0967ac095fac095e98094896095394093390092e90092d90093370092870090d70096fcc053d86052e46052e3c05213c05203c05003c052338051e2e051c14051c10051810050b10050a1005091005230605589e014d96014c96014d90013c90010290014e8e015370010d7001047001026e013c5a01365a010d5a01045a014250013850013750012d50012250011c5001214e01104e01204c011e48011848013c44012144012044011e44011c4401184401164401154401134401104401133a0100bd3000ab3000951800ab080099080098f80098f40098ec00a6e00094e00098dc00947000dc3000c63000783000180c00aa0800980800940800980000940000ab3300a72b002c3300cf5800c15800bf5800bf5400b94c00bf30004e58004458004e4c00444c004e4000444000443000be0800cd7c00cd7000cd6c00cd5800cd2000649c00dc88006488005a88006470005a7000645c006458005a5800644c005a4c00162000142000122000c418001e1800cc08009608001004005a00002223001e1b00df9800d19800c92c009b2c00992c00c7200097200096f400a2f00096f00090f000a2cc0090cc0078cc0090c80078c80078b40096a00090a00070a000789c00788800705c007858003a4c00304c00304400304000303c007830003020009010009608009008007008006e08003a0800a200009600009000008e0000780000700000a92f00a32300a11f00d3a000d79800cd7c00c17c00cb7800c17800bf7800bf5800bd5400bb5000b14400af4000b13c00bd3000b0f000a2f00090f0007ef000a6e00094e0008ce000a6dc00a4dc0092dc00a6d800a4d80092d80086d80070d8006ed8006cd400b0cc007ec80090b800b2b400b0b400a6b400a4b400a2b40090b40086b40070b4006eb40066b4005cb40064b0005ab00062ac005aac00c8a00084a00070a0006ea0006ca0005aa0007e9c008c8c008a8c00868c00848c007a8c00788c008688005088004688004e84004684004484004c8000468000448000428000ce7400cc7400c874008c74008474007a7400787400667400467400c870005070004670003c70003a70004e6c00466c00386c003868003668007264003e64003c60004e5c003c5c004258003c58003c5400304c00c41800be1400c40c00460c00be0800bc08005c08004608003a08002e0800c40400b000005c00005a00004600004400004200004000003c00003a0000380000300000d7a700c38a00bb7e00bb7a0080ff0068d60054ba0054b60054b20054ae003c8e003c8a003c86003c82002e76002e72002e6e002e6a00dbac00d9ac00dba800d9a800db9c00d99800c98c00cd7c00cb7800c97400c77400c37400c76000bb6000c75c00cf5800cd5800c15800cd5400c95000c74400a94400b13c00a33c00cd3000c92c00c72000cd080083000084f800c8f40084f40084ec007ec8007cc8006cc80068c80078b4006cb40064b40062b40060a8005ea8007e9c006c9c00529c004e98004e94004c94004e90007c88007888006488006288006088004e88004c88004a8800487c004a78004878004478004278004078003e7800cc7400c87400c870006c70006470006270005a70005870005670004870004470004270004070003c7000386400486000446000426000406000386000366000326000bc5c007e5c00545c003c5c00305c00c84c003a4c00384c007e40007a40007840003840003040002e4000ca2400ca0c00c80c009a0400860400cd9700cd9300cd8f009b5a008d3e004e9b004e97004e9300144e000e4200ddb400ddb000dbb000ddac00dbac00d9ac00dda800dba800d9a800d7a800d3a000db9c00df9800d99800d79800d59800d19800cf9800d59400cd9400cf8c00c98c00cf8800db8000cf8000c58000cd7c00cb7c00c17c00cb7800c17800bf7800c97400c77400c37400cd7000bf6c00df6800c16800bd6800b76800c96400c76000bb6000b36000d75800cf5800cd5800c15800bf5800d55400cd5400cb5400bf5400bd5400b55400ad5400c95000bb5000d74c00b94c00ad4c00ab4c00d54800b74800b54800ab4800a74800c74400b14400a94400af4000b13c00a33c00cf3400cd3400c13400ad3400a73400a53400cf3000cd3000cb3000c13000bf3000bd3000b53000ad3000ab30009b3000c92c009d2c009b2c00992c00a728009b2800a72400a52400c72000b32000b12000a320009d20009b20009720009d1c009518009118009d1400ad0c00cd0800ad0800ab0800a70800a5080099080087080087040083000086fc009af80098f80084f8007ef800c8f400c0f400acf400aaf400a6f400a4f4009af40098f40096f40090f4008af40086f40084f4007ef4007cf400b0f000a2f0009af00096f00090f00086f0007ef0007cf0007af00098ec0084ec007cec0078ec0078e80076e800a6e00094e0008ce00084e000b4dc00a6dc00a4dc0098dc0092dc0086dc0084dc007adc0070dc00a6d800a4d80092d80070d8006ed8006cd400b2cc00b0cc00a6cc00a4cc00a2cc0090cc0086cc007acc0078cc0070cc006ecc0090c8007ec8007cc8007ac80078c8006cc80068c80066c8007ac40078c40076c40066c40064c4007ac00078c00066c00064c00062c00060bc0090b8008ab80088b80086b8007ab80066b800b2b400b0b400a6b400a4b400a2b40090b40078b40070b4006eb4006cb40066b40064b40062b4005cb40064b0005ab00074ac0062ac005aac0058ac0060a8005ea80084a4006ca40096a00090a0008aa00084a0007aa00070a0006ea0006ca00066a0005ca0005aa0007e9c007a9c00789c006c9c00649c00529c00509c007c98007a98007898007698006298005098004e98007a94007894007694006094005094004e94004c94005a90004e90004a90008c8c008a8c00868c00848c007a8c00788c00668c005c8c00508c00dc88007c88007888006488006288006088005c88005a88005088004e88004c88004a8800488800468800dc8400da8400d884008a84007c84007684006284006084005c84005884004e84004c84004a8400468400448400d88000d68000d480006080005680004c80004a8000468000448000428000487c005c78005a78005478004a78004878004478004278004078003e7800ce7400cc7400c874008c74008474007a7400787400667400507400467400c870008870007870007270006c70006470006270005a70005870005670005070004c70004870004670004470004270004070003c70003a70008a6c004e6c00466c00426c00386c00ce68004a68004068003868003668007264003e64003864004860004460004260004060003c6000386000366000326000de5c00bc5c00865c007e5c007a5c004e5c004c5c004a5c003c5c00385c00305c007c58007858006458006258006058005c58005a58004e58004c58004a58004658004458004258003c5800da54007c54007654006254006054005c54004c54004654004454004254003c54002c54004450004050003c50002c50002a5000dc4c00da4c00d64c00d44c00c84c006c4c00644c00624c005a4c00584c00564c004e4c00444c00424c00404c003a4c00384c00304c002c4c00da4800d84800d64800d44800ce4800cc48008a48006248004c48004a48004248004048003a48003848003648002c48002a48002648003a44003844003044002844002644007e40007a40007840003840003040002e40002c40002a4000284000224000303c00283c008638007e38007a38007838002a38002038001e38008634008434007e34007a34007834007034006c34006634006434006234006034005c34005a34002834002034001c3400dc3000783000463000443000dc2c00da2c00422c002a2c00182c00382800182800da2400d82400d62400ce2400cc2400ca24004224003824003624002a24002424001624001424003820003020001620001420001220002e1c00201c00101c00c418008818001e1800ca1400c01400be14009a14008614008414007c14007a14007214001c14001614001214000e14000c14009010008610007a10007010006c10005a10001a10000a1000dc0c00da0c00d60c00d40c00ce0c00cc0c00ca0c00c80c00260c00180c00160c00140c00120c00ce0800cc0800ca0800c00800be0800bc0800ac0800aa0800a60800a408009a08009808009608009408009208009008008608008408007c08007a08007808007008006e08002e08001c08001a08000a0800de0400ce0400cc0400ca0400c40400c004009a04008604007a04003804003404003004002e04002404002004001404001204001004000e04000c04000a0400060400b00000a200009e00009600009000008e00008c00008400007a00007800007000006e00006600005c00005a00005000004e00004c00004a00004800004600004400004200004000003c00003a00003800003000000400 0 13 15 0 4 15 (.R 1552 0xdb6800d56800b42400b4006aab696aa5696d13695aca255aca01654c0100d55400d54800ca9800ca2400b40c00ca006ad7556b2b556a2b556a25556ad7496b2b496a2b496b27496a27496a254965be9965aa99557a5552384d65be2565aa255aca0d65be0165aa0100d75400d74800aaf400be9800aa9800a47000aa5400a45400a44c00aa4800a44800be2400aa2400ca0c00be0000aa0015d75509d7556bad556b2b556a2b5515d7496ba7495546f55524f55504f55500f55fcc9955cc995f2499552499552a8d52347152cc6966406955cc5552cc5555245552244d5fcc4955cc4952cc495504495fcc2555cc2555ac2565be0d3d60091260095fcc0155cc01664c01662a0166240100d75800d74c00cc9800aa8c00cc8000cc5400cc4800cc2400ac2400be0c00600809bd956b2b596b25596b2b4d6b274d6b254d66ac99553a8d66ac81567a8155cc7566ac6966ac55567a5553384d66ac4966ac25562a255624255fcc0d30ce0966ac0100db6800acf400cec000ac9800ac8000cc7400a67000ac6800ac5400a65400a64c00ac4800a64800bc2400b42400cc0c00ac0009db7d6dc17d09db796dc17909db696dc1696b2b595646f55624f56724c156ce99562499562a8d56ce8156248166ac7553347156ce6953ce6956ce5553ce5556245553244d56ce4953ce496b44496a444956ce2566ac0d56ce01674c01122c0100db8000ce9800ac8c00ce8000ac7400ce6800ce5400ce48004448002c4800ce2400ac0c00ce0003ad996d2b816d17816d138167c0c167c09956ce8d563a8d67c081607a8156ce7567c06960406967c055607a5556045567c049228a49168a49602a49607a2d602a2d67c02560162556ce0d154c0967c001604a0100c0f400c0c000c09800ac9800c09400ce8c00c08000ce7400c054008a4800c02c00ce0c00ac0c004c0800c00003bf9903bf5960c4f5605cf56046f5600af560c4c1627ac1600ac160c4b96046b9602ab96798996698996598996098995f9899569899559899604a996704996604996504996004995f049956049960c495627a9567c48d60c48d603a8d60008d60c481600a8167c47560c475627a7562467560c455600a55307a49455c4945464960c42d3d6015206015156015301c1567c00d26980960c401622a0100609400568000c4f4007ac00078c000c4b8008ab80074ac00989800c48c008a8c008a8800c480008a5800c45400564c00603800c42c00c00c00be0c00600800c400155d99000389030b81030b7d5546f5600af55604f56202f56240c13d40c13c40c10e20c166d6b94544b9452cb96202b93a78ad3a76ad3c62ad1362ad3c38ad4c4a994c2a994c24995500994c00994c76954c40954c2495620295558c8d45448d452c8d62028d459c89679a81669a81609a81569a814c7c814c7a814c76814c6e814c2481670481660481600481560481620281558c752b62713126712b2671679a69669a69609a69569a69539a69529a694d40696704696604696004695604695304695204694d0469459c595598555584554c7c554c7a554c7655306255534c55620255550055317a4d2b584d257a49304049560449304041303c41300e41301a39300a39304035600a2d62022d650a25600a255f0a2530401d200a1d20021d207c153d401530401505160d3d40093040091a4009124009209a052e7a05257a05237a05207a05157a050b7a050b0a0565bc015f9801559801017a0162020100629800ab180098f80098f40098ec007ac40078c400d6b80076ac007a9400d68800d488009c8800c08000ac80009a80006e8000608000607800ac68009c5800da5400d65400d45400ac54009854008454006254006054004c5400584c009848004034007c14004014001614001214004008003408002a08007a04005c0400460400bc0000b40000aa00009800000200225dad155dad225da9155da9155d9d12039d132f4d122f4d132f49122f495501194c42f94c40f95540f54c40f50140f54c26f54c24f55500f54c00f54c42ed4c40ed3d42c53c42c53d40c53c40c53d42c13c42c13d40c13c40c16702c167dab96bd8b96ad8b96b7ab96a7ab96646b91364b13b78ad3c58ad3d409566848d55848d55008d4e96894e2c896b26896a26894e00893062855584814c84813784814d7c81427c814d7a81427a814276813062813142810d4281372e81600a816604816004815604814d0481370481670281304a79302e79302879668475550075532e71522e71532671522671312671568469538469528469424069024069670269304a5d204a5d1c265d30205d4e96594e90594e0059668455558455528455427c556b7a556a7a55316455306455674e55664e55604e55564e55534e55524e55264e555546554c46554246554c42554242553142553042556d2c556b24556a2455600a55670455660455600455560455560055304a51252051327a4d2c5a4d2b5a4d174a4d4c424d31424d53404d52404d25404d17404d4c244d5f9849559849306249174a496a42495542494c42493142493042492e42492342492242491642496640495540495340495240494c4049254049174049014049670249660249257e41207e41207a41304a41252841208435207e35207a35216235200435052a2d052a25304a1d25281d208415207a153e6415154e15094e153e42151542150b4215094215151c15150415208409267c09207c09157c09207a09154e09150009154e05304a05204a051a4a053d40051240052528053d00052e00052300056598015f98015e98015a9801559801154e014c420101100100da2c002a2c002a24002a2f00da5400425400422c004224005884004a50004a40004014009d20009af80084f800d6f400d4f40084ec007cc8007ac800dab800d8b800d6b800d4b80078b000aa8c00988c00848c00968800988400628400608400aa80009880008480007a80006080004a80004a7800aa7400847400605c004a5c00da58009658006454004e54004a5000d64c00d44c00b24c005a4c00404c00d64800d448004248004048007e40002a38007e34006414004e14004214007c08009c00001000165db51341ad1241ad155da91341a91241a920d79926bf9526bd9513c9654e51210d3cfd4d42f94c42f94242f90542f94d04f96b40f56a40f5600af54c42ed4242ed054ec93e2cc93d2cc93d2ac9052ac93d2cc53c2cc51754c13d2cc13c2cc16ddcb96cdcb96bdcb96adcb96d7ab96c7ab9452cb91366b53c64b13b62ad305ea9679a9d669a9d609a9d569a9d539a9d529a9d059a9d67049d66049d60049d56049d53049d52049d3f78953b7895452c8d55268d4c268d42268d620c8d42008d4b5089454289059a855584854c84854c6e85316485306485324485322a855584814d7881424c813d4c81134c81124c81054c814c42814242814d3881252879552675422675620c75420075204c71532671522671312671262671202671530471257e5d1c265d25205d6d7a593164593064594b50594542593e42596d26595392555292556d7a55536e55526e554c6e55424255322c55272c5525785155844d4c844d6d7a4d6b7a4d6a7a4d557a4d537a4d527a4d4c7a4d427a4d337a4d267a4d257a4d217a4d207a4d177a4d31644d42424d55044d53044d4c044d679a49669a49609a49569a49539a49529a49557a494c7a49267a49217a49207a494d4e494d42496704496604496004495f04495604495504495304495204494d04494c04492578413f40413f3c413f1c413f64393f42391542392078353f64353f42352378191d78193c1e19230a19277a15267a15237a15217a15157a150b7a153d42152704151c7a09137a09154e093e4209279a054e5001424201080e01003c5000547800545c0064c40064c00062c00064b00062ac005ea8006e84006284006084004c84006e54006454006254006054004e54004c540062340042340064140064c70064c30064bf00daf400d8f400d6f400d4f400aaf40098f4009af00066c800dcb80066b4009ca00096a00090a00066a0009a9c00be9800bc98008498007a98007e9400789400648800aa84009a84009884008a84008484007e84007c84007a84006e8400d68000d480007e80007c80007e78007874009a70007a70008468007e5c007a58006458006258006058005c58004e5800a654009254007c54007a54006e54005c5400c84c007a4c00644c00624c00ac48007a48004a4000783c006438004238007a34007834006434007a14006414004214004e08002408006600000e0020d9ad21dda921d9a920d9a9122f4d206d496bdaf56adaf56d42f56c42f56b42f55342f51742f50142f50d28f5620cf5600af55604f55304f54d5af14d44f14d2cf10d28f14d04f1206cdd3d2cc90d28c93d2cc53d2cc16e7ab93344b5332cb54e8aa14e46a14b46a14b2ca1482ca14b26a14d7a9d4d429d4d009d4242993d42990242993d40995e2e99532e993d2c993d24996702996602996600996500995f00993d00993d42953f40953d40953c40951040953d2c953d24953d00954e968d4c968d59668d422a8d3266894d42894b2c89322c894b26894286853e7e854d7a85457a85427a853f7a853e7a85532e853d2a853d26855504855304854d04854c04853704853d00853d90813e7e813f7a813f78816c42813d42813d26813d00813f7a793f78793d4279427a753c7a755966754d44715326715226714d26713d26714236693f645d3f4c5d214c5d3d425d1c265d4b90593d90592e90594866593266593166593066592750592650592550594d2a593e2a594b26593d26592e26594b00593d00592e00593d90552e90553e7e554d7a55427a553f7a553e7a55536c55526c55496c55376c553d24552e24554904553704553d00552e0055327851254051202051539a4d529a4d647a4d4b7a4d64664d59664d32664d31664d3d5c4d174c4d4b464d6b444d6a444d64444d59444d4d444d4d2c4d52044d4d044d536c49526c493d5c49364c49174c495604492078413f4c41262e413c283d328639218639217a39157a392104393f7a353d42353c42353d08353d5c193286152186153d44152104153d00153d9011217a09157a092678092178092078091578093d42093c4209154209124209270009120009214c05124c05272e05262e053d2a0566be01679a01669a01609a01569a01019a01165001083001013001332c01070a016704015604014d04010084f4007ef4007cf4007a74007a50007a40007a38007a0800a53400dcf400d8f400d6f400d4f4009af40090f400b2cc0086c80090b8007ab8009ab4008aa0007c98006c9800769400968c008c8c00788c00d68800d48800c88800b288009a8800668800dc8400da8400d88400d684009a84008684007a84009080007880006c80007878008c74007874007a7000846c00bc5c00645c004e5c004c5c009a58009058006658005058009054007a54006c54007a5000785000645000664c005c4c006c48005c4800783c006438004234007a2c004614004414009010007a10007808004e08004208002a0800260800ce0000cc0000ca0000c00000be0000ac00009a00007a00003000002c00002a00000a0000040021ddb521ddb122ddad21ddad22d5ad22dda921dda900059d00059900059500058100057d17b57933c96522c9650005595205350005351b87096ddcf56cdcf56bdcf56adcf56cdaf56bdaf56e46f56d46f56446f56046f55646f54d46f54846f50546f56e44f56d44f56e42f54d04f1124ed9204cd9152cd96438cd4378c94366c90d66c96046b94846b93d44b91226b9620cb94d98b54c6eb54d04b5454ea136509d3e7e993f78993e78993650993f4c953b409567908d64908d60908d59908d58908d56908d51908d46908d3c908d4b7a8d66668d64668d67048d56048d4d9489644689594689334689643889642c89592c89332c894d04894378854d5c853d4e85024e85374c854346856e44854340854378813f78813e78813b78813e76813f4c813c4c81484681431a813c20796790756690756490756090755990755890755690755190754690753c90756666756466756704755604753d46713d267152047132205d27205d26205d4d94596466593650596446595946594846593346592846594a44594b26593d26594d04593d4e55024e554846553d24556702556602555200554900553700553d22513d20513c205132205153944d4b7a4d526e4d645c4d64464d59464d3d464d33464d2e444d593a4d333a4d4a384d524c49254c493d46493626493d46453d20453278412778412678413c1c3d327839217839157839338635215c353d4e2d3d122d3d462514201d2e8819239015238615225c152300154800113d0011529209277a093c5a09224609214609164609134609133a092386053d4605152005142005189001055a01025a013d4601164601154601050801000800 0 90 15 0 89 15 (.R 11 0xb28c00b27400b40c00260003db6903d56959008d5900755a120d13b20100b200 3 90 0 3 89 0 (.LM 31 0x463023b03123a23123063123900d00b08c00a28c00b03000a23000900c58c88d51c88d583a8d513a8d58c87551c87558063151063158c80d51c80d48c80d00c88c00c87400c80c00900c64b28d64b27564b20d48000d03260100b20c 12)))) = true := by decide +kernel
private theorem cert_L2_R1_pm2032_BASE : ckA 11 65 2 9 5 23 0xa9319831793169319531a4319431843195216521a421842154219321532119411521094105210832083304220423 [] [] [] (.M 0 0x0 16 1 (.L 31 0x121c2d00242c001c2c12202d121e2d0e0e2d0e181d00243c00202c001e2c00161c00181c002030002440002648001c3000284f001a3a00142e002a50001a28001420001018000a1e00081a002c54002438002c0c000a08001804000800 11 18) (.L 23 0x112025002224002024110e25100e2511181d10181d00223000203000181c00161c00142e00142000121c001018000a1e00081a00224000202c002024000a08001804000800 9 17)) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L2_R1_pm2130 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 2 1 3 0 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 8 a e (b x) (b y) (b x') (b y') := hpm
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R0_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R0_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R0_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R0_pos0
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
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2130_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm2130_R2_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm2130_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm2130_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (k + 1) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 8) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R1_pm2130_BASE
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
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_R1_pm2132 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 2 1 3 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 9 a e (b x) (b y) (b x') (b y') := hpm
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R0_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R0_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R0_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R0_pos0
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
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x hne2) (bd p₂ x hne2) (bd x p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ x) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k → Wc n (b p₂) true (a) (a + 1) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 11) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2132_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 12) (f := 129) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm2132_R2_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm2132_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 321) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R1_pm2132_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 3) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 2) (v := 3) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (k + 1) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  have hR2 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 1) k₁ → Wc n (b p₂) true (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 9) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R1_pm2132_BASE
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
    have e_hc1 := hc_x (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 3) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 3) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR2 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

set_option maxHeartbeats 2400000 in
private lemma branch_L2_R1_pm2032 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 2 0 3 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 5 a e (b x) (b y) (b x') (b y') := hpm
  have Yb := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 5) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R1_pm2032_BASE
set_option maxHeartbeats 2400000 in
private lemma solve_L2_R1_late2 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hbit : b x' (2 * e + 1) = b x' (2 * e)) (hbit2 : b x (2 * a + 3) ≠ b x (2 * a + 2)) : False := by
  have Y := lay_of (n := n) (Z := 11) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b x) (2 * a + 2); have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have my_lt : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b y) (2 * a + 2); have := lt_lt (b y) (2 * (a + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b x') (2 * (a + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b y') (2 * (a + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hlt_e : lt (b x') (2 * (e - 1) + 2) = 1 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega, hbit]
    cases b x' (2 * e) <;> rfl
  have hlt_a : lt (b x) (2 * a + 2) = 0 := by
    unfold lt; rw [show 2 * a + 2 + 1 = 2 * a + 3 by omega]
    cases h1 : b x (2 * a + 3) <;> cases h2 : b x (2 * a + 2) <;> simp only [h1, h2] at hbit2 ⊢ <;> first | exact absurd rfl hbit2 | rfl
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
  have hm2_3 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by omega
  have hm3 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 0 ∨ lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_3_c3_02
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 1 = true ∧ ei (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 4 ≠ 2 ∧ b1 (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 0 = false := by decide
      have heq8 : ei (cd 0xa8419841794178416941684195418541a5316531a431943184315431a5216521a421842154215321432119411531143115210941053104310521a94098407940694095409530a430943084305430a52095206520a4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 1 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_3_c0_12
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 0) 1 = true ∧ ei (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 0) 4 = 2 ∧ b1 (cd 0xa8419841794178416941684195418541a931a83198317931783169316831a531953185316531a431943184315431a52195216521a4218421542153211941153109410531a94098407940694095409430a420942054205320432019401530143015201420094005300430052004200832083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne mx_lt; generalize lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm0_2 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 2 := by have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have hm1 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 0 ∨ lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 1 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_32_c1_01
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 2) 1 = true ∧ ei (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 0) 1 = true ∧ ei (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 0) 4 = 2 ∧ b1 (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm0_2]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 1) 1 = true ∧ ei (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 1) 4 = 2 ∧ b1 (cd 0xa52165215421532115210521a520952065205420532015300530083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my_lt; generalize lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  rcases hm1 with hm1_0 | hm1_1
  · have hm3_2 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R1_320_c3_2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 2) 1 = true ∧ ei (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 2) 0 = true := by decide
        have heq8 : ei (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 2) 8 = 9 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 0) 1 = true ∧ ei (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 0) 4 = 2 ∧ b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 1) 1 = true ∧ ei (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 1) 4 = 2 ∧ b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1_0]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 3) 1 = true ∧ ei (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 3) 4 ≠ 2 ∧ b1 (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 3) 0 = false := by decide
        have heq8 : ei (cd 0xa8319831793178316931683195318531a43194318431a42184215421932153211941152109410521a9409840794069409540953094308430a520952094208420542043201940184014200940084004200832083304220423 3) 8 = 9 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact branch_L2_R1_pm2032 hn d b bd rev tri anti isl fit ha2 hce he full hxy hxy' ⟨hm0_2, hm1_0, hm2_3, hm3_2⟩
  · rcases hm3 with hm3_0 | hm3_2
    · exact branch_L2_R1_pm2130 hn d b bd rev tri anti isl fit ha2 hce he full hxy hxy' ⟨hm0_2, hm1_1, hm2_3, hm3_0⟩
    · exact branch_L2_R1_pm2132 hn d b bd rev tri anti isl fit ha2 hce he full hxy hxy' ⟨hm0_2, hm1_1, hm2_3, hm3_2⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a e ha2 hce he hem full x y x' y' hxy hbit hbit2 hxy'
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
  exact solve_L2_R1_late2 hn d b bd rev tri anti isl fit ha2 hce he hfull hxy hxy'' hbit hbit2
