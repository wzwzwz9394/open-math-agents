import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
H4.R1.H2: a = 1, a + 5 < e < n - 2 (layouts L1_M2_R1 and L1_M2_R2).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2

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



private theorem cert_pm_L1_M2_R1_m1 : ckA 9 16 1 7 0 17 0x83214321831143113211032103118310731043108210721032100320031002120213 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 8 0x2004001c04001e42001a3a001e30001a3000182c001600 1) (.LM 11 0x80c000604000e10001c04001a3a00101f001a30001828001220001400001200 3)) (.LM 7 0x60400040400080c000808000a13000c14000c00 1)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R1_m0 : ckA 9 16 1 7 0 52 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 [(0, 8), (1, 254)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 39 0x274885274685004e8c004684004884004e9000529c0056a70058ac005cb0005c0c000e0c00141c002e28171c2900100c001620002e2c00325c001c28004a9e00448e003467004a88004478003668001e38003c00001e0000180000123200122a003a6c002e38001210004208003a08004804000804 33 39) (.LM 23 0x4884004684004e90004c8c00529c0050980056a70054a3004a9e00448e0058ac0058a8004a88004478003c00001800001232005ab0001210005a0c004208004804000804 33)) (.LM 22 0x100c000e0c000c0c000a0c00162000141c001618001414001c2c001c2800223800264700284c001e38001e0000180000123200122a002c50001210002c08000804 3)) (.L 73 0xa5a0d0a300d005a2800300c0a5cb5181c292e162918180d003038003030005c2c00180c1814391810312e182d1816290c100d005c3000302c0030200018202e0631182e2d181e2d182e21181e210f16210c0c21002e2c001818001618000c0c005cb4005c0c00100c002e20001620002e2c00100c00325c001c2800660c005a0c0034670066c80064c4005ab00058a8003668001e38001e2c00182c00162800180c001e000018000060c60050aa00123200122a0060bc005098005e8c004c8c00468000386c00305c00303c001018001210004008003808000804 3 10)) (.LM 24 0x100c000e0c000c0c00162000141c001618001c2c001a28002238002034005a0c002647002443005ab00058a800284c0028480050aa005098004c8c00467c002a50003e08002a08 3)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R1_3_m2 : ckA 9 16 1 7 0 41 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 [(0, 247), (1, 254), (2, 6)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 3 1 (.L 34 0x213c6d213a6d004274003a6c003c6c004278004684004a8f004c9400509800500c000e0c000c0c00141c001218002628002624002a4c002c57002e58003e86003876001026003e7000386800305c00284c001010003608003008003c04000804003400002800 27 33) (.LM 19 0x3c6c003a6c004278004074004684004480004a8f00488b004c94004c90003e86003876004e98003e70003868004e0c003608003c04003400 27)) (.LM 24 0xe0c000c0c000a0c00141c001218001414001828001624001c30001a2c004e0c00203b001e37004e98004c9000224000223c004492004480004074003a64002444003208002408 3)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R1_31_m3 : ckA 9 16 1 7 0 23 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 [(0, 247), (1, 254), (2, 253), (3, 4)] [] [] (.LM 22 0xc14000a1000080c000e18002c0c00220c00101f002c54002a5000224000203c001220002652001c3e002648001c34002430001a3000182c001424001608001408 5) = true := by decide +kernel

private theorem cert_pm_L1_M2_R1_32_m3 : ckA 9 16 1 7 0 26 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 [(0, 247), (1, 254), (2, 251), (3, 2)] [] [] (.LM 29 0x2030001e3000264000243c002a4c002848002e57002c5300305c00305800326000320c000a0c00080c000c14000c10000e1800101c00122300142400224e001c3e002238001c34001628001808001608002004001a00 12) = true := by decide +kernel

private theorem cert_L1_M2_R1_pm3012_BASE : ckA 9 16 1 7 2 45 0x876183217321432187117611571147118311731143118211621132110721062103210611862076205720472083207320432087108610761057105610471046107310631072106210321003200710061002100612061302120213 [] [] [] (.M 0 0x0 9 16 (.L 136 0x214079004278004078003c081e0e09003c1c000e081e3a1d1d241d070209003a4800241c0004041d024912021d0124091256051234050056480034042b42492134491a48050048680042682442692120690042401022852b364921244521324112081d00566c004264004248000e101954852b3a6d210249070211005684005484005674005464002404000e041926a92b02852a02852b02751258052a560507560500324c0058040056042146812b46752340752404692a0265191e4d2446090746092340092a46052c42052b42051d4205004278004274005884005684004684004680004604004a8c00344000323c00203c00461c00101c002410002408004c97001a3e004e98005848002444003240002240001a2c0016240028200048040052ae0052aa004492003e82002a53001c420010260056a800509c00568c00548c00488c00488400527c00447c004074003c74003e70003a6c003464002c5400544c00364800344800263c001c3000182800561c00141800101000500c000c0c004008003a08003408004204003204000804003800002c00 30 33) (.LM 26 0x2a141514151512150014140012140a0c150a06150906150a120d001418002a28002e5400305f003260002a24000a0c003464002c54001424001418001214000c1400120c000c0c003408002c00 5)) = true := by decide +kernel

private theorem cert_L1_M2_R1_pm3021_BASE : ckA 9 16 1 7 3 27 0x862176215721562147214621832173216321432183114311821162113211032107118320732043203210032002100612061302120213 [] [] [] (.M 0 0x0 10 32 (.LM 57 0xa08050809050209022005002008000808100e09040e09000e08070c09040c0900201c000e18000c1010021d060a11000a10000e04000a04050211072805052805002804021441101c29142605131c05002638002c4c002814000c1400305b00326000281c000e1800200400225200224e001e4200101f00346400284c002038002230001e3000182c001c28001220000e1000340c001408000c08002804001c04000804001600001200 2) (.LM 67 0xa08050809050209022005002008000808100e09040e09000e08070c09040c0900201c000e18000c1010021d060a11000a10000e04000a04050211072805052805002804021c41022639142605131c05002638131a39002634131435001a28002434002c4c002a48002814000c1400305b002e5700326000325c00281c000e1800200400225200224e001e4200183600101f00346400284c002038001c34002230001e3000182c002628001220000e1000340c002608000c08002804001c04000804001600001200 2)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_m1 : ckA 10 272 1 7 0 15 0x932143219311431132110321031193104310921032100320031002120213 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 8 0x1c04001804001a3a001632001a28001628001424001200 1) (.LM 10 0x80c000604000c10001804001632000e1b001628001420001000000e00 3)) (.LM 6 0x60400040400080c000808000a13000a00 1)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_m0 : ckA 10 272 1 7 0 5 0x92103210021002120213 [(0, 12), (1, 254)] [] [] (.LM 4 0x612000608000404000800 4) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_2_m2 : ckA 10 272 1 7 0 47 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 [(0, 251), (1, 254), (2, 2)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 40 0x26447d26427d004c8400427c00447c004c880050980054a30056a8005aac005cb7005c0c000e0c00141c002e28171a2900100c001620002e2c00305c003263003464003668001a2800489a00468b00408600386f001c3700122a004880004074002e34001210003e08003808004604000804003a00001c00 31 38) (.LM 20 0x447c00427c004c88004a84005098004e940054a300529f0056a80056a40058af00489a00468b00408600488000407400580c003e08004604003a00 31)) (.LM 21 0x100c000e0c000c0c000a0c00162000141c001618001414001a2c001a28002034002443002648002a4c002c57001c3700122a001210002c08000804001c00 3)) (.LM 24 0x100c000e0c000c0c00162000141c001618001a2c001828002034001e3000580c0056b200244300223f0056a4002648002644004ea600284f004e94004a84004278003c08002808 3)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_2_m3 : ckA 10 272 1 7 0 23 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 [(0, 251), (1, 254), (2, 253), (3, 4)] [] [] (.LM 22 0xc14000a1000080c000e18002c0c00220c002a5a00204600101f002a5000203c001220002652001c3e001427002648001c34002430001a3000182c001608001408 5) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_3_m2 : ckA 10 272 1 7 0 44 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 [(0, 247), (1, 254), (2, 6)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 3 1 (.L 37 0x233e71233c71004678003c70003e7000467c004a8c004e9700509c0054a00056ab00560c000e0c000c0c00141c001218002628002624002a4c002c57002e5800305c00428e00407f003a7a00326300284f001026004274003a6c001010003808003208004004000804003600002800 28 35) (.LM 20 0x3e70003c7000467c004478004a8c004888004e97004c9300509c0050980052a300428e00407f003a7a004274003a6c00520c003808004004003600 28)) (.LM 24 0xe0c000c0c000a0c00141c001218001414001828001624001c30001a2c00520c0050a600203b001e3700509800224000223c00489a002447004888004478003c68003408002408 3)) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_31_m3 : ckA 10 272 1 7 0 23 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 [(0, 247), (1, 254), (2, 253), (3, 4)] [] [] (.LM 22 0xc14000a1000080c000e18002c0c00220c002a5a00204600101f002a5000203c001220002652001c3e001427002648001c34002430001a3000182c001608001408 5) = true := by decide +kernel

private theorem cert_pm_L1_M2_R2_32_m3 : ckA 10 272 1 7 0 28 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 [(0, 247), (1, 254), (2, 251), (3, 2)] [] [] (.LM 31 0x2234002034002a44002840002e54002c5000325f00305b00346400346000366b00360c000a0c00080c000c14000c10000e1800101c001223001424001628002656002447001e4200182f00263c001e38001a08001808002404001c00 13) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R0_pos3 : ckA 10 16 1 7 1 36 0x876197118711761157114711731143119211821132110311962086207620572047207320961086107610571047109310831073109210721032100720071002100612061302120213 [] [(26, 3, 0), (3, 27, 0)] [] (.LM 62 0x2e1817121917061917460d002e2400121800460c23225d1700251720191016190b1019090a1923340d170401000c0c004668003a68001018003c74002420003e7b00407c00264800284f004280002a50004644002e4000224000203c001e38001620001214001200003876002c57001a3a000e26000e22004484003668003864003260002e58002e4400202c00182c001a28001420001014000c14000e1000440c00340c000a0c002e08003604000804003000001800000400 6) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R0_pos1 : ckA 11 528 1 7 1 32 0xa7118711761157114711831173114311a211921182116211321106210311a6207620572047207320a31083104310721032100720071002100612061302120213 [] [(21, 3, 0), (3, 22, 0)] [] (.L 71 0x161015002c20002c14161821160c15002c30002c180c3459160219060805003430000c101a10311a0a211a00211600211606191a0615060e111a2a0d1634011a3201192801081401140401000c0c00325000101800101400366400182000386f003a70001a30000e10001c37003c74003458001e3800142000121c003e7b00306a002e5b00203f00162b001627000e2200346400345400304c002848002644000e18001014000c14000e10003e0c002c0c002a0c000a0c002808002408002008002e04002c04000804002200001600001400000400 5 22) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R0_pos2 : ckA 11 272 1 7 1 29 0xa711a31193114311a211921132110311a62096207620572047207320a31093107310431072106210321006200710031002100612061302120213 [] [(23, 3, 0), (3, 24, 0)] [] (.L 78 0x1b3029181e2900303c0036280a2e6d0f34610a385d1b02290a1e0500343c003828001e040a2e711a103d0f140500365c002e280034200014041c345d1b065d1a0e3d170c291702290f14211a0c210f181d0c121d1a061d1a06191706191a2e0d0a10050a0c05060a05001418001e30001e28000a0400203c00101400100400224300386800346000244400182400162000360c00360400326e00326a00264b001a33001a2f00102600366000345c003258002c5400284c001c3400142000121c001418001018000c1400101000380c002e0c000e0c000c0c002808003004002e04000804002a00001c00 10 27) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R0_pos0 : ckA 12 1296 1 7 1 26 0x93114311b211a211921132110311b6207620572047207320b3107310431072106210321007200620071002100612061302120213 [] [(21, 3, 0), (3, 22, 0)] [] (.LM 65 0x2c28161c29160a29002c38002c140e3259160e15003238002c1c19103916021d070805003220000e10190c391602290e1421190a2116061d0e18190c1219190619190615071011192a0d0a1005000e0c00141c001414001c30001c28001e3800101000100400203f003258002240001824001620003066002e5b002447001a33001a2f00102600325400305000284c00142000101c001218001414001014000e14001010002c0c002a0c000c0c000a0c002408002e04002c04000804002600001a00 10) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R1_pos3 : ckA 10 256 1 7 1 43 0x9711871176115711561147114611931173116311431162113211062103119620762057205620462063205610471046109310731063104310921072106210521042103210062007100610031002100612061302120213 [] [(2, 19, 21), (21, 2, 21)] [] (.LM 95 0x4c4c13489926044d00484c004c08240a4d13320926100900324c002614003208001008192a4d130415192609080009081c01003254001c20002608085099134e91054691244a8d19045519284d27164d13202d0e0c210e0e19054409223e09132a09082a0900447c005020001820004e90004a8c004a88002c30004e9700509c005098002e5800325000441400121400305f0052a000346400346000202c001e24001c1c0054a700408e00366b00244300243f00123a004c90004a9000488400427c004078003e74003c70002a4c00284c002844002640002234004e2c001628001424002a20001a1c001018000e1800461400121000540c000e0c003e08003a08003608003208002a08004604000804003800002400001c00000400 19) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R1_pos1 : ckA 11 544 1 8 1 28 0xa8119811871168114811831172110721a720872068205820571048104710a310831043108210321003200810031002100712071302120213 [] [(2, 13, 24), (15, 2, 24)] [] (.LM 63 0x404021e050f0e05001e1c0f201d00201c10021d002004101a050d0a05001a14000e0410041d0d0415101a0907080500203c000e10001a0810043d051e35101c350f0815071011072c09052c09162a090d1e09002c54002e58000a0400305f003260002038002c1c00101c002c1400101400101000224300346400244400142000366b00264b00182b002a50001e34001c34001c2c001624001218001e10000a1000360c000c0c002a08002808002608002008001e08000804001800 1) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R1_pos2 : ckA 11 528 1 8 1 28 0xa8119811871168114811831172110721a720872068206710581057104810a310831043108210321003200810031002100712071302120213 [] [(2, 14, 24), (16, 2, 24)] [] (.LM 63 0x404022005100e0500201c10221d00221c11021d002204111c050e0a05001c14000e0411041d0e0415111c09070805002240000e10001c08110441052039111e39100815071011072c09052c09162a090e2009002c54002e58000a0400305f00326000223c002c1c00101c002c1400101400101000346400244400142000366b00264b001a3e00182b002a50002038001e38001a2c001624001218002010000a1000360c000c0c002a08002808002608002208002008000804001800 1) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R1_pos0 : ckA 12 1104 1 9 1 29 0xb911a911981179114911931182110821b8209820792069206810591058104910b310931043109210321003200910031002100812081302120213 [] [(2, 14, 27), (16, 2, 27)] [] (.LM 64 0x404022005100e0500201c10221d00221c11021d002204111c050e0a05001c14000e0411041d0e0415111c09070805002240000e10001c08110441052039111e39100815071011072e09052e09172c090e2009002e5800305c000a0400326300346400223c002e1c00101c002e1400101400101000244700366800264800142000386f00284f001a3e00182b002c54002038001e38001a2c001624001218002010000a1000380c000c0c002c08002a08002808002208002008000804001800 1) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R2_pos3 : ckA 10 16 1 7 1 23 0x96208620762057204720732086107610571047109310831073109210721032100720071002100612061302120213 [] [(21, 3, 26), (3, 22, 29)] [] (.L 40 0x161219002c24002c180012181600251620191016190b1019090a19160619160401000c0c00101800222000244400264b00284c002c4000203c001e38001620001214001200002a53001a3a000e26000e22002c5400202c00182c001a28001420001014000c14000e10000a0c002c08000804001800000400 6 22) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R2_pos1 : ckA 11 528 1 7 1 26 0xa6209620862076205720472073208610761057104710a31083107310431072106210321007200620071002100612061302120213 [] [(23, 3, 26), (3, 24, 29)] [] (.LM 62 0x2e10172411121011170c11002420002e18120a21173019180e1912061512300d00301c000c1000300c18241d121a1d0d141d18061d1722191118190c1219061011182e0d000e0c00141c00262800284c001014001010002a53002c54003048002e44002444002240001a2800182400162000326300325f00325b001e42001c37001c33001c2f00102a00102600305c002e48002434002230001e30001828001218001018000e18001414001010000a0c003208000804001c00 4) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R2_pos2 : ckA 11 272 1 7 1 58 0xa71197118711a61176115711561147114611a3118311731163114311a211921182116211321106210311a62096207620572056204720462073206320a61096108610761057104710a31093108310731063104310a210721062103210076007200620032007100610031002100612061302120213 [] [(35, 3, 29), (3, 36, 32)] [(3, 43, 0, 3, 41, 0)] (.R 348 0x1706e50206d9396ea5395ea52f5ca503346d1d30691030690c3069222e691d1c691d1a693906693906651d4461360c6103445d1a305d19305d360c5d1a2a3d24003d1a32391a26391926391a30351d24351a24351824351724351a22351822351d1c3536062d0f0e292406291d2425121a251d14250f0e250f0c252406251018211d14210f1c1d10181d100a1d1a061d182419172419121a19120e190f0e191018151d44111d1c111018110e18110918110818112b600d24460d22460d1a460d19460d18460d19260d181c0d171c0d131c0d0b140d0e0e0d29040d1b040d295c092e50090348090346091a36091936091836090b36091d44050e18050e0e05070a0524040100140c00120c005ca4005ca0001c28001a28001a2400241c001c1c001a18001c10001c0c0064b8003a48003a38003834003a2800100c001004000a040068cb006ad0003e74003c7000486800366800345400304400304000303000182400182000181c006c18001814001810006c0c003608001804006ada00427f00407b00306e00306a006ed4006acc0068cc0072bc005eb80064b4006ea4005ca4005ca000468800448400448000447400466400346400466000346000326000445c00305c00324c00344400304400344000304000483c003438003238002638001e38003434003034002434001c34002030001a28002020001e1c00201400441000600c005208004404001e000070df0062ce0058c20058be0058ba0058b60054a7004ea200468b002c5e00284f00284b00284700284300183e00183a0018360072e00072dc0072d8006ed4006ad0006acc0068cc0072bc0064b8005eb80064b40062b40060ac0056a80072a4006ea4005ea4005ca4005ca0005aa000589c005098004e9400488c004688004484004480004474003e74003c70004868004668004468003a68003668004664003664003464004660004460003a6000366000346000326000445c00345c00325c00305c003454002a5000344c00324c003a48003448003048002e48002c4800344400304400344000304000483c00343c002a3c003a38003438003238003038002e38002638002438001e38003834003434003034002434002234001c34003430003030002030001c3000362c00242c003a28001e28001c28001a28001628001e24001a2400182400142400182000142000122000241c00201c001c1c00181c00141c00121c006c18001a18001218000e18001814000e14004410003a10001810001210001010000a1000720c006c0c00600c00520c00480c00460c00440c003a0c00300c002e0c001c0c00160c00140c00120c00100c000e0c000c0c005208005008004c08004808004608003608003408003208003008001608006004005604004804004404003a04001004000e04000a04000804000604004a00004800002a00001e00000400 3 43 0 3 41 0 (.L 109 0x3934093932090072680072640072080206e5392e69392e65396c5d1a1c5d1a1a5d1a14391a12351a48291a48251a10251a3a211a20211a18211a06211a0221396c093952090336093630093616091a3a051a18050c100500100c0072a4003a68006c60006c5c003440003430006c2c004828004824003a2000202000360c005208003408003208003008001608003a040034040010043906a53906691d0669360c61360661360c5d36065d1a0e411a0e31360c2d241e291a1e29240629241e251a1e252406251d12211d08211008211a061d0b24191a480d1a440d18440d1b040d2906091a06091906091806090b06091a48051d1c051d120509080508080524060500483c006c2c004828001e28004824003a24001e24003018002e18002418003a1000201000121000101000520c00480c00440c00340c00300c002e0c006c08000608001c04 2 57)) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R2_pos0 : ckA 12 1296 1 7 1 24 0xb620a620962076205620462063209610761057104710b310731043107210621032100620071002100612061302120213 [] [(21, 3, 29), (3, 22, 32)] [] (.L 58 0x15100d002a2000100c150c2115201908200d002020002018100c21102c19150819002c18002a10160219152011100e1100201c002c04100a1d100615102c0d060805160605000c10002c0c160619060e11162a0d000c0c001018002220002444002c40000e14000e1000264b001e4200284c001e3800141c002e5b002e53001a3a00182b000e22002c54002a40001a2c001624000e18001214000e10002a0c000a0c002e08000804000604001800 3 21) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R3_pos3 : ckA 10 256 1 7 1 23 0x96207620572047207320571056104710461093107310631072106210521042103210071002100612061302120213 [] [(15, 2, 0), (2, 17, 0)] [(2, 14, 21, 2, 16, 21)] (.R 40 0x2424002808001c08141e3913182d121825121425102209141e090e1e0900242800264800283c00263000284f002a50001824002c57001a3300284c002240002038001e38002430001e30001c2c00182c00182800162400142400122000101c000e18001414000c10000a0c002c08001e08000804001a00 2 14 21 2 16 21 (.L 9 0x14262d141c2d00283800262c0e045113122d1324250e2009002008 11 20)) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R3_pos1 : ckA 11 544 1 8 1 22 0xa720872068205820482083205810571048104710a31083107310821072103210081002100712071302120213 [] [(13, 2, 0), (2, 15, 0)] [(2, 12, 24, 2, 14, 24)] (.R 39 0x201c002408001808121a3111142510141d10101d0e1e09121a090c1a0900202000224000243400222800264b00264700284c00141c002a5300162b000c1e002444001e38001c30001a30002028001a2800182400142400142000121c00101c001014000c10000a0c002a08001a08000804001600 2 12 24 2 14 24 (.L 9 0x1222251218250024300022240c0449110e2511201d0c1c09001c08 9 18)) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R3_pos2 : ckA 11 528 1 8 1 23 0xa720872068204820832068106710581048104710a310831073108210721032100810071002100712071302120213 [] [(15, 2, 0), (2, 17, 0)] [(2, 13, 24, 2, 16, 24)] (.R 39 0x2a40002a3c002808001a0815224115043d121621090c15102209141e090d1e0900121800242400264800283c00284f002a50002a44001620002c57001c46001c3e00182f000e22002240001e3400242c001c2c001624001220001218000c14000e10000c0c002c08002a08001e08000804001800 2 13 24 2 16 24 (.LM 19 0x241412121512101500121400101409061508061509100d000a0c00101400100c001420001a2800203700203c102a3d10043d0f2809002008 5)) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_R3_pos0 : ckA 12 1104 1 9 1 26 0xb820982079206920492093207910781069106810591049104810b310931083109210821032100910081002100812081302120213 [] [(15, 2, 0), (2, 17, 0)] [(2, 13, 27, 2, 16, 27)] (.R 42 0x3048002c08001a08182649141621090c15102209161e090d1e09001218002824002a50002c3c002e5b002e5700305c00304c001620003263001c4e001c3e00182f000e22002e58002648002c44002440002240001e3400282c001c2c001624001220001218000c14000e10000c0c003208002e08001e08000804001800 2 13 27 2 16 27 (.LM 26 0x281414121514101500121400101409061508061509100d000a0c00101400100c001420001a28002437002e48172049002e40172c41170441102209002c40002208173049160441112c09002008 5)) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm2012_BASE : ckA 10 272 1 7 1 69 0x876196217621562146216321971187119611761157115611471146119311831173116311431192118211621132110721062106110311972087209620862076205720562047204620832073206320432096108610761057104710461093108310731063105310431092107210621052104210321007200620032007100610031002100612061302120213 [] [] [(3, 49, 0, 3, 48, 0), (2, 25, 0, 2, 24, 0), (38, 3, 26, 39, 3, 29)] (.R 783 0x76ac1056ac1036ac13568c10568c11168b10b68b10568b13460b1345eb12104b11e04b11734ad21449d1e3e9d2144992c4a91274a912d4a892c4a89274a89264a893402893002893400892d4a7d2c4a7d284a7d274a7d351e7d2d1e7d2c1e7d43127d30027d2d007d2c007d34027526367117347112347111347125327127047126047125047124346d1f346d1e346d12346d11346d0d346d24326d1e226d1f1e6d1f1c6d244a691f4a691e2269431c69274a651d4a651c34651b34651d22653c0c652c04651e425d22265d1d225d1f1e5d270459223e511b3451202a513400513000512c0051213c4d202a4d22284d1f1e4d2c004d2228491e26491f1e490416492228451e26451f1e454316453616453416454306413e06412c0041290041270041203e3d202a3d1b2a3d17283d13283d12283d11283d35003d30003d2d003d2c003d284c39253e39243e39223e39203e392634391c34391b34392428392228391f28391b28391a28391c26391b26391a26391226391126391f1e391d18393402393400392d00392c00391c0039203e35213c352126351e26351726351426351b24351a24351124351f1e351d18353002352c02352c00351d222d12222d1f1e2d34022d2c022d203e29282a29202a291b2a29151e292812291a1229100e29360629284c25203e252634251f28251a2825141c251f1425111025100e25100c251d22211116211f1421101e1d35061d34061d34021d30021d192819141c19140e19100e191116152c02151f4a111f1e111116110f16110e16110a1611091611081611347a0d316c0d1b2a0d1a1e0d191e0d151e0d0f0e0d0e0e0d056809016809345e09244a09224a09214a091f4a091e4a09194a091b38091a38091638091f1e091f00091600091400091300090f00090e00090d0009346c054460052c6005224a051f4a050f16050e16050d16050f0e05070a05070605356801306801345e01223e010f2a012228010e28010d26011f1e010e1e010d1e014314010914012f04012d04012c04012904012704010060b40060b000140c00120c0060000088c00068c00068bc001e28001c28008624001c2400281c001e1c001c1c001c18002610001e10001c10001e0c001c0c0068040070d0003e50003c50003c4c003e3c008638003c38003e28003c24000a0c001004000a04003e00003c000074e30076e80078d800447c00867800427800887000567000345c00445000344c003448003444008638003434008628001628008624001624008620001620007818006c14006a1400681400161400381000161000860c00780c00380800160400380000850e0076f200488b004687003472008504007aec0076e40074e40086d80078d8007ad0006cd0006ad00070cc0068c00068bc0060b40060b0005a94005094004a90004a8c004a88004a84004a7c004a7800386c005668004c68003c68003868003668004a64003a64003464005054003654002e50002a5000384c00364c00344c002a4c00284c003848003648003448003248002848002648006c44003844003644003444003244002e44002844002644002444008640005240004e4000363c002a3c00203c004a38003838003638003438002838002038001e38002e34002834002634001e34001c34003a3000223000862c006c2c00682c00222c001c28002220006a1c00681c00201c006c14006a14006814002214004a10006c0c006a0c00680c00200c000a0c006c04005804004e04004a04002000001e00001c00001a00001400008106007cf7006ee60064da0064d60064d20064ce0062c3005cbe004e9b004e97003066002c57002c53002c4f002c4b002c4700164200163e00163a0016360085040080fc0086f8007aec0076e80076e40074e40086d80078d8007ad00070d0006cd0006ad00070cc006ecc006cc40088c0006ac00068c0007ebc0068bc0066bc0064b80068b40060b40060b0005eb0005aac0058ac005ca80068a40068a0005aa00052a0005898005098004e98005a94005894005094004e94004c94005890004e90004a90004a8c006088005a88005888004e88004c88004a88004888005884004e84004c84004a84004484005080004c8000607c005a7c00587c00507c004e7c004a7c00487c00447c00407c008678005878004e78004a78004278003e78006074004e74004c74004a74004874003e74003c74008870005670004e70004c70004a7000586c004c6c00486c003e6c003c6c00386c005868005668004e68004c68004a68004868003e68003c68003868003668004a64004864003a6400386400366400346400565c00445c00425c003e5c003c5c003a5c00385c00345c00325c00305c004e58003858005054004054003654004850004450004050003e50003c50003650003450003250003050002e50002c50002a5000424c00404c003e4c003c4c00384c00364c00344c002e4c002c4c002a4c00284c003e48003c48003a48003848003648003448003248002e48002848002648008644003e44003c44003a44003844003644003444003244002e44002844002644002444008640005240004e40003840003e3c00363c00343c00323c002e3c002a3c00283c00263c00243c00223c00203c008638003c38003a38003838003638003438002e38002838002638002438002238002038001e38003a34003634003434002e34002834002634002434002234001e34001c34003a30002230001c30001a3000862c006c2c00682c00242c00222c001e2c001c2c001a2c00182c008628003e28003428002028001e28001c28001628008624003c24002224002024001c24001624001424008620001c20001a20001620001420001220006a1c00681c00601c00281c001e1c001c1c00141c00121c007818001c18001218000e18006c14006a14006814006014001614001014000e14004a10003e10001610001410001210001010000a1000860c007c0c007a0c00780c006c0c006a0c00680c00600c00340c00320c001e0c001c0c00140c00120c000e0c000c0c000a0c005e08005a08005808005608005208004e08004c08004a08004808004408004208003e08003c08003808003608003408008804008604006c04006804006204006004005804004e04004a04004404004204003e04003c04003a04001004000e04000a04000804000604000404005400005200004e00004400003e00003c00003800002c00002a00002800002600002000001e00001c00001a00000400 3 49 0 3 48 0 (.R 0 0x0 2 25 0 2 24 0 (.R 754 0x43349d43049d272479271a791c0439272435274c0d27340d27320d26120d1c040d035809031409004e68004e64004e48004c2400580c008608001c08001408272e69272e65274c5d2742492738492704492650252c360d1c320d2c140d0a3e09433c090e3c091238094336091f36091e36090e36090a36090336094334090a3409033409033209004e8400586c003864004c5c00345c00325c003848005828005024003e08003c0800360800340800320812269d272e85272685272e79271a790e04712c046d1c2e651c0465274a5d264a5d1c4a5d1a4a5d194a5d26425d26245d1c045d272e4d2642491c0449272e352c3e292c1229285a252c3c252c34252c340d2c320d194a09174a09252e091b28091a28091928090e26091f24091e24091b24091a2409192409004c8400587c005878005868005864004e5c004a5c003650003648003448003248005a240028080026080024080938b52724852624852c247d2c1a7d2c24792c1a792d56712d2e712c28692c2865263a5d253a5d27385d27045d27025d2c24511b245102245127244d274c491c4c491b4c492748491b48491a48491948492c04491c04492c4c35274c352c48352748352c24351c3625134c09124c09134a09124809144409134209124209173809005aac005aa000866c005a5c003a5c00385c005850004c4c004a4c005848004c48004848004c34004834003624005a08004808004408004208004e042d2ead2d04ad2724852624852c1c79271c79021c79271a791204710e047143346d1e1c6d43126d2d685d1d605d1c045d2c445126244d25244d2c4249273a49263a49253a49243a49193a492c4c39274c391c4c391b4c39263a391d2439273a35263a35243a351d24351b4c25261c252d68090e4c09342e092d2e09242e09222e09212e091f2e091e2e09132e09122e090e2e0927380500589000588800588400866800685c00605c00565c003a48004c38003a34002e080038041226b11758ad2c44912c2e892c26892c2e852c26852c2e7d2c1a7d2c2e792c1a7943226d43226934445d30445d2d445d34245d30245d2d245d2c025d2c2e4d2d68491d60493444493044492d44492c0249436c45436845263a392c2e391d60352c2e352d1c25281c252202092102091f02091e02091702091202092c04051c04050086d80086d0006888006088005a8800585c006848006048004c48005a38005038003a3800603400320c000404431cd94312d13428893028892d2889300a891d105d34025d30025d2c025d3068512d68513024512d2451301a512d1a51346049303e492d3e49341a49301a492d1a49261a493668392d68392868391d6839342839341a392d1a39281a39346035264035303e352d3e35283e352d6825286825346025303e252d3e25283e2534282519780d022e0517100500607c005a7c00507c007864006850004034002e20004414433ed94322d93402893002892c028936227d301e7d2d147d28147d30027d3c22651d225d1d105d340e51244449243e49223e493402493002493c6c45346c45174445171045361a39363e352826352626352026353622353002352852291744212210151742052224052124051f24051e24050d2405006c7c00504c004c4c00404c004848004448003e48006c4400444400603c006c34005a2800522800362800342800442000681c0086080042040024041d60d143209d3402893002892c22852c1a7d36147d360a7d30027d2c027d271a791f1a6d1f106d4312691f445d281c4d261c4d201c4d201a4d213c491d3c49241a49221a491f1a49223e45212445431245360245300e3d284039264039272639340239363e35243e35223e35113e35201c353602353668292d68292968292868291b12291a1229284025264025113e251c34251b34252226211f1a2134141d34061d1f22151c360d1c340d34140d1f1a09430009123c050d3c052226052126050e26051f1a05432001006c7c006074004a5c00485c00445c004e4c00424c004248003c48004244003e44008640006c38004038004e34003e34006828004024003424004420003620002e2000262000601c004414003e1400360c00340c003c04002604002404002204001a044302d11d68c10904b10e289d0d269d05108930147d36027d272879271c792c1a792c02792c00791e1c6d1e1a6d1e106d25265d24265d22265d272c511e1c5125444d24444d21444d253e4d243e4d223e4d272c4d2144492226492c2249211a491e1a49010a492144452226454310451f1045360a45340a452c0a4543064130143d202839360239243e35223e35213c351d3c352426352226351f26350126352c22353460292028251c10251b10251a1025111025223e21133e211c22211b22211a22211722211322211e1a2130141d1222151f10151b220d1a220d110a0d1e1a091e0009133e050e3e051e1c051e1a051e10050e10050d1005110a050e0a051e1c01001014008678006874004e58004050004a4c00484c00444c003e4c005844003c38003c34006028003c24003e20003c20002620002220001c20003e14002414002214001c1400200c001208008604003e040038040010041d16d11f6ac10f6ac11304b10d04b12d1c7d30027d433e793422753c0c651f1c5d1f1a5d2c045d270459201e51201c51201e4d251c4d241c4d221c4d1f1c4d201a4d1f1a4d1f1c491f1a491f1c453416452c16451f1645437c4130283d253e39243e39223e391e3e391d3e392c2639272039201e392712391e3e35201e351f1c351f1c2d2840292920293006293402293002293400293000292d00292c00291e3e252720252014252c00251c00251e3e211d16211f12211f08211c08211308211108210e082130061d1f08151208151108150e08150e3e112c200d27200d1c200d10140d1730090e26090314090a00090900091c88051f1e051f1205431005020a050a08050908050808050a200109200100867c006a7c00685000605000584c005844007c40005240004e40006a3c00403c005a38003e38003c3400682c00582c003a2c004028002028003e24002024003218005814003e1000241000221000141000121000101000600c003008002c08002608001a08000a08008804001e04008600 38 3 26 39 3 29 (.LM 16 0x1c0c033c390338390e860d434e0d1e4e0d1c4e0d1c040d0e040d034e090e380900869c004e78003838004e0c000608 3)))) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R0_pos3 : ckA 10 256 1 7 2 37 0x9711871176115711471173119211821162115211421132110621032196207620572047209320732063205320432053104310721062105210421032100710031002100612061302120213 [] [(29, 12, 4), (13, 29, 4)] [] (.L 71 0x1f0a21081c15003e20001c200e1e211f0221001e200010040f20211f1e21101221083a05003e3c002024003a201f3a3d1022251114251d1e21003a3c0022281d1a3d1f023d111629003e74003e0400407c00222c00428300448400264400284f004688002a50001e20001c1400488f003c77002c5700244700244300243f00243b003e7000386c00366800346400386000325c00224000203c001e38001e3400162800142400122000101c001618003e14000e10000a1000480c000c0c003008002c08003c04003a04001e04000804002e00002400 8 31) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R0_pos1 : ckA 11 544 1 8 2 23 0xa811981187116811481183114311a211921132110321a32053204320531043104210321003100210071202120213 [] [(14, 7, 4), (8, 14, 4)] [] (.L 48 0x110819061211002218001218092219110219002218000c04111419061c05002228001c18111c290e1419001c280022240908450e102911022911022500223800220400244400264b00284c002a50001418001210002c57002046001e3b00162b001627002034001a30001420000c14002210000a0c00080c002c08001e04001c04001404001204000604001800001600 6 17) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R0_pos2 : ckA 11 528 1 8 2 32 0xa811981187116811481183114311a211921132110321a720872068204820a3208320732063206310531082107210621052103210081002100712071302120213 [] [(23, 11, 4), (12, 23, 4)] [] (.LM 53 0x16040b2e05002e2c170e2d171a1d001a1c0d1c1d0e101d001c200e1e210f1221002e34001e241718350f142500345c003668001e2800386f003a7000223c002447003c74002648003e7b00326a00305f00284f00203f00203b002037000c26000c22000c1e003258002c54001e38001c34001a3000142400122000161c00101c001414000c10003e0c000a0c002808003004002e04000804002a00002000 1) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R0_pos0 : ckA 12 1104 1 9 2 24 0xb911a91198117911491193114311b211a21132110321b320632043206310531043105210421032100210081202120213 [] [(15, 8, 4), (9, 15, 4)] [] (.L 56 0xa0a05000a04000e1400101f0016200014140b1e210a0215001e20001404000a040f02210a0e05050e05001004000e0401101d082405002420120c2100241812161900242c121e2d001e2c081e490f122d12022d00243c00240400264800284f002a50002c5400141c001618002e5b00224a00203f00182f00182b00081a002238001c3400162400101c001018000e1400080c002e08002004001e04001604000604001a00001800 1 10) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R1_pos3 : ckA 10 16 1 7 2 28 0x9711931183114311921182113211032196208620762057204720932083207320721062103210072006200320071002100612061302120213 [] [(22, 8, 9), (8, 23, 9)] [] (.L 62 0x171615002e2c002e1417182d171015002e30002e20170e31170c2d17022117321d17321908360500362000321c00181c003218082c6d072c65062c651b32590c141d16101d0c101d1610191b340500161400182c001820001e3000203f00366400325c00224000182800340400306a003066002447001a3300122a003668003258003054002a50002648001c34002c2000141c00101c00161800101800161400101400121000360c000a0c002608002e04000804002800001c00 5 23) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R1_pos1 : ckA 11 528 1 7 2 25 0x83114311a2119211821132110321a620762057204720a3207320721062103210072006200320071002100612061302120213 [] [(20, 8, 9), (8, 21, 9)] [] (.L 51 0x151615002a2c002a1415182d151015002a30002a20150e31150c2d150c2115301d15301900301c00181c0030180728610628610c141d14101d0c101d14101900161400182c001820001c30001e3b00305400203c001828002e62002c57002243001a3300122a003050002e4c00264800282000141c00101c001618001018001614001014001210000a0c002208002c04000804002400001a00 5 21) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R1_pos2 : ckA 11 272 1 7 2 28 0xa711a31193114311a211921132110321a6209620762057204720a32093207320721062103210072006200320071002100612061302120213 [] [(22, 8, 9), (8, 23, 9)] [] (.L 62 0x171615002e2c002e1417182d171015002e30002e20170e31170c2d17022117321d17321908360500362000321c00181c003218082c6d072c65062c651b32590c141d16101d0c101d1610191b340500161400182c001820001e3000203f00366400325c00224000182800340400306a003066002447001a3300122a003668003258003054002a50002648001c34002c2000141c00101c00161800101800161400101400121000360c000a0c002608002e04000804002800001c00 5 23) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_R1_pos0 : ckA 12 1296 1 7 2 25 0x93114311b211a211921132110321b620762057204720b3207320721062103210072006200320071002100612061302120213 [] [(20, 8, 9), (8, 21, 9)] [] (.L 51 0x151615002a2c002a1415182d151015002a30002a20150e31150c2d150c2115301d15301900301c00181c0030180728610628610c141d14101d0c101d14101900161400182c001820001c30001e3b00305400203c001828002e62002c57002243001a3300122a003050002e4c00264800282000141c00101c001618001018001614001014001210000a0c002208002c04000804002400001a00 5 21) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3012_BASE : ckA 10 272 1 7 2 36 0x971187117611571147119311731143119211821132110321962076205720562047204620932073206320432053104310721062105210321007200710031002100612061302120213 [] [] [(7, 27, 9, 7, 26, 9), (26, 12, 4, 26, 13, 4)] (.R 58 0x3a3800202800361c0e0a751d02391016291b061d1b3c0d000e0c003a6800161c001618003a04003e7400202c00407f00428000264000243c002a4f00284b004484002c54002c50001c14003c0c00468b00387a00387600366b002e5b00224300223f00223b00102a001026003c6c00386400326000203c001c30001628001a24001424001618000e18003a14001010000a1000460c000c0c002e08003604003404001c04000804003000002200 7 27 9 7 26 9 (.R 20 0xf12351a1c311a0c2d1a022d0b0e050b0c05003438001e28001e24003418000e04000c040e3a690f20290f20251014251a0e19010e1907340500341c 26 12 4 26 13 4 (.LM 22 0x34341a12351a02351a1e2500343c001a041a143d0d1e05003428001e041a02290f14050014041a20290a20050034400020041a1641101605001e3400342c001604 13))) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R0_pos3 : ckA 10 16 1 7 3 17 0x96208620762056204620932063209210821062103210062002100612061302120213 [] [(2, 8, 0), (9, 2, 0)] [] (.L 24 0x10100100202000100010162110042108040100200800200000203c001e38001c34001620001836000c2200202c00182800141c000e14000c10000a0c001008000804001600000400 0 16) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R0_pos1 : ckA 11 528 1 7 3 30 0xa72097208720762057204720a3209320832073204320a710971087107610571047108310731092108210721062103210062002100612061302120213 [] [(2, 9, 0), (10, 2, 0)] [] (.LM 84 0x2c28163a29161229162a25003a58003a28002a241d18591d12291d3825151025152821003a300038240028201d00311c10251c3621140a210036200028140018001d04311d04291c22251b20211b0e211b261d141615140e150b0e150c12090c1201090401001014002c3000162000161c001632001a2c003a08003a00003676001c37003668003464001e38003066002c54003050002a5000203c00222400142400202000122000281c00261c00161c002e5b002e57002e53002e4f002447002443000c22000c1e003a7000386c00364c00384400364000282c00182400101c000e14000c10000a0c002408001408001208000804002e00000400 10) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R0_pos2 : ckA 11 272 1 7 3 16 0xa620762056204620a3206320a210921062103210062002100612061302120213 [] [(2, 8, 0), (9, 2, 0)] [] (.L 23 0xf1001001e200010000f16210f0421080401001e08001e00001c3e001c34001620001836000c22001e2c00182800141c000e14000c10000a0c001008000804001600000400 0 15) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R0_pos0 : ckA 12 1296 1 7 3 55 0xb62176215721562147214621732163214321731163114311b211821162113211072103210711b7208720a62076205720562047204620b320a32073206320b710a710871076105710561047104610b310a310931073106310b210a210921062103210062002100612061302120213 [] [(2, 8, 0), (9, 2, 0)] [] (.LM 307 0x50240048240952a10952912960252860252848250060a00050900052900060a43012a5005224294825006024005024004824304c25294c25244c25304625294625284625244625291c25231c25005238004638005224004c24004624293439233439292c39232c39291a39231a39292c35232c35292c25262c25232c25291025261025231025292c21262c21232c21005268004668005258004c580046580052341a5aa5165aa50d5aa5085aa52d1a69231a692d1a59261a59231a592d1059261059231059005a34004c34004634005a20004c200046202d00692900692d00352900352600352300352d00212900212600212300212958012d4e012c4e01005a9c00589c004634004c24004624004620001a000010000914c12c5aa52d5e9d2c5e9d294269234269232e592d04592604592304592d0435260435230435306a292604252404252304252d04212604212304212d48090d2c09082c090d10090d1e010d1001080401004c58004c08005298005098005a9000529000509000508c005a58003434002c34005a08001a08001e0000183e00183a0018360060b4005eb4005eb00060a4005ea0005e9c00609800608c00528c00488c00223000460800460000448e0026470064c00062bc00528400468400448000407c00284c0068cb0066c7004086003a7e006ad0006acc006ac0005eb4005aa40058a40052a000529800509800528c00508c005284004480004078003e78005268003a64002a50002848002648003434006a28006028006024004824001424002c2000321c00181c001008005200006cd7005cc2005cbe0056b60056b20054a7004ea200387a00366b003667002e5b002e5700204a000c2a000c26000c22000c1e006ad0006acc006ac00064c00062bc0060b4005eb4005eb0005ab00060a4005aa40058a4005ea00052a0005c9c005a9c00589c00569c006098005298005098004e94005a90005090004c9000608c00528c00508c00488c00528400468400448000407c004078003e78005268004668004268003a6400386000465c005a58004c58004658002e58002a5000284c002848002648003438002c38003434002c34001e34001c3400223000202c006a28006028006024004824002c24001c24001424002c20001a2000122000301c00181c00161c000e14000c10006c0c000a0c005a08004c08004808004608002e08002c08001a08001208001008005404000804005200004e00004c00004a00004600003600003400001e00001a00001400000400 9) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R1_pos3 : ckA 10 256 1 7 3 27 0x572056204720932073206320432097108710761057104710461073106310531043106210521042103210062002100612061302120213 [] [(10, 2, 30), (2, 11, 30)] [] (.L 63 0x1a1e3100343c0034301a1c3d1a16311a322d00343800322c1a18391a303119282d19102d192a2100303000282c002a2018123114042d182c25152c21161221002c240028081a2039181e31161a25141409001a24002038001e34001e3000203f002240002444002e5b002e57002e5300264b003464003460003058003254002c5400325000344000303c001e38002c34001c3000182c00282800182400162000122000101c000e18001214000c10000a0c002608001408000804002e00 12 26) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R1_pos1 : ckA 11 544 1 8 3 40 0xa72187216821672158214821472183217321432183114311a211921172113211082103210811a8209820872068204820a320832053204320531043107210521042103210072002100712071302120213 [] [(10, 2, 33), (2, 11, 33)] [] (.LM 102 0x341c074669233a691a1a1d1a181d00467400343400181c2310751a16351d16210c281d003a2c00342c00281c1d2a2d1a2a2d141a1d002834002a2c141635152e2d003430002e2c00282c0c3a691d182d17182d14182d1a022d003a3000182c0016041d28310c042d01042d02180500283000180814143117042d14042d1404290c1409002e0800345c00325c003a54003454004074004068003e64003a5000280800265200448000427c002648002444004a8f004a8b004887002046004c94004c90003a68002038001828001c24001a1c004e9b003c8200387600366b003066001e3b001e37001e33000c26003c60003860003058002e54002e30001a2c00462000162000461c000e18001214000c10004e0c000a0c002a08001608001408003604003404001804000804002c00001e00 7) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R1_pos2 : ckA 11 528 1 8 3 57 0xa721972187216821672158214821472183217321432183114311a211921172113211082103210811a820982087206820672048204720a3208320732063204320a810981087106810671048104710831073106310531043108210721062105210321007200320031002100712071302120213 [] [(14, 2, 33), (2, 15, 33)] [] (.L 602 0x191011001010001a20001c37003638001c280032201b60391b14393002390e54291908213054050060a800606c005438003428003210001c040a6aa9355aa93034a930146d2a34392a12393002392a02391a60292a3425191a110e34050e0805006ab4006aa8005468006038003238006028001c10001a100034043514b53514a930146d2a1469190839041c35305a290e48111a1405006068004838005a280054280014043514b53514a9300e6d3004692434392412392d54292a36292434250e34110a360500546c00486800343800601c0034100034080036042a166d2a0e6d3014692a1469241469011469301269300c691a1239304e292a4e293048292a48293046292a4629273629243629304e1d30481d30461d1a12191a12090a4e051b1605001c28004e6c00486c00542c004e2800482800462800362800342800342400541c004e1c00481c00461c00341800481000341000160430166d2a166d27166d24166d30146d27146d24146d30066d30026d2a026d1b12392a4a2d27382d24382d1a36292d32292732292432292332291b16292a02291a36251b14252a4a1d27381d24381d23381d27321d24321d23321d25161d1a36191b14192404111a04110b38051b14051b0e05004e70004870004670005a64004a2c00362c003628003228003624004a1c00361c00321c00361800360c000808003804001404271671241671231671270e71240e71230e712d48652d04652704651b04391a0439304e2d2a4e2d254e2d30482d2a482d30462d2a462d1b382d2348291948291b38291c16291904290104291b38251c1625254e1d1b381d1c221d27161d24161d23161d25041d19041d1b06191b380d043209041a090232051c22051c0e050b0e05005a64004e64004864004838004e2c00482c00462c00382c004e2800482800382800382400381c00221c00380c003608003408003208000e08002204000e042a5ad50a6ac10966c13560b5190ab507049d07049130488d07168d27427124427123427127407124407123407130026d3002692d1a65271a65241a65010c45041a393004392404392d043527043524043527322d24322d23322d1c222d30062d27042d25042d24042d23042d2a022d1c22291116292704292404292304291c22251116251c221d11181d1c161d1b161d19161d11161d02161d010c1d30061d27041d24041d23041d2a021d25021d1118191116190c0e190b0e19110619306e0d306c0d1c220d1c160d1b160d11160d2d4a091b1e091a1e090b1e090a1e09071e09191c090d1c09091c090710092554051c40051116050b060507060500181c004e0800549c00529c005a94005494005a9000223000222c002228002224005a080060b40060a8005ea400609c006090005a9000549000608c002644000c0c004808004608006004000c04004692002a4f006ac00066c00064c00062bc00548c00488c004688004484002c5400101c006018001018001a10001010006acf006acb0068c7003e86006cd4006cd0006ec0006cc0005aa800549c00529c00549000548c004688004e84004884004684004480004280004e70004870004670004070003e7000546c004e6c00486c005468004868004e64004864004664002e58002c50002a5000363c00363800343800323800323400602c00382c00322c00222c00602800362800322800222800162800602400342400222400162400322000601c00321c006018005a1400321400341000321000600c00380c000c0c0036080034080032080038040036040034040032040070df0070db005cc2005cbe0058b60056ab0050a6003c82003a73003a6f003a6b003a6700305f00245200103200102e00102a001026006cd4006cd0006ec0006cc0006ac00066c00064c00062bc006ab40060b4006aa80060a8005aa8005ea4005ca00058a000609c00549c00529c005098005a94004e94006090005a9000549000608c00548c00488c004688004e84004884004684004484004e80004880004680004480004280004e70004870004670004270004070003e7000546c004e6c00486c003c6c00386c005468004868003668004e64004864004664002e58002c54002c50002a5000384400264400244000363c00343c003638003438003238003234001c3400223000602c004a2c00362c00322c00222c00202c001e2c006a28006028003428003228002228001e28001c28001628006624006024002224001c24001624001424001a2000601c00361c00321c001e1c00181c00161c00101c006018001818001618001418001218001018000e18005a14004810003410003210001010000c10000a1000700c006e0c006c0c00600c00360c00160c000e0c000c0c006008005a08004e08004a08004808004608003608003408003208003008001e08001c08001a08001608001408001208001008006004005604005404004e04004004003804003604003404003204000c04000a04000804000604004c00003a00 4 25) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_R1_pos0 : ckA 12 1104 1 9 3 48 0xb821982179217821692159214921482193218321432193114311b211a21182113211092103210911b920a92098207920782049204820b32093208320632053204320631053104310821062105210321008200320031002100812081302120213 [] [(13, 2, 36), (2, 14, 36)] [] (.LM 344 0x2018101a19100219002004000c04002018001a18002008002004064e35100a19101215101209101205004e34001e340020240f4835271235104e250d1219104809094e05004834004e240012180012140048080012082412352748250648250548250948092412090942050048240042240012140012040956910956852b48852422252122250922150922050056900056840048440042440022140022042b14912b1485241c45211c45051c45054839241c29111c05004838004238004228001c04243839213839013839213829003838003828002214211c45011c45213c391c3c39213639213439213c291c3c292136292134291108150e3c05003c38003638003438003c28003628003428002210241e45241c45241e41241e391e1e391b1e391a1e392102391e1e291b1e291a1e2921022911041100483c001e38001e28000808001c0400140424363d24043d1e043d0f04390104391a36290f36290f04290104290e1815041e09041809021e05004e4000483c003c3c00363c003c28003628001c14001814002208001e082148ad09549d2b4e910f0a91271a4127024124183d1e183d1b183d0518391e04391c04391b04391a04392704352404352404311e04311b04311e04291c04291b04291a04290c1e150c0815243809111c090a1c09101a090f1a090c1a09091a091c4205003c0800427800407800487000427000486c004808004e90004e84004c8000486c00426c003608003408004e04000c0400346e00549c00529c005098004268003668003464003260005624004e18004818001018001810005aaf005aab005aa70058a3002c62005cb4005cb000488400427800407800426c00426800346400325c00305c002c4c004244003c3c00363c00343c00223c00203c001e38001e34001e3000262c001e28005624004e24002224001e20004e18004814001e14002210001e10002208002008001e08002204002004001e04005ebb004a9e004a9a004692004487003e82002a5e00284f00284700284300283f00102e00102a001026005cb4005cb000569c00549c00529c005098005690004e90005684004e84004884004c80004a7c00467c004278004078003e74004870003c7000486c00426c00426800366800346400326000325c00305c002c4c002a48004244003c3c00363c00343c00223c00203c003838002238001e38002034001e34001e30001c30001a3000242c005628003828001e28001c28005624005424004e24002024001a2400161c004e18004818001218001018004814000c14002210001e10001010000c10000a10005e0c000e0c004e08004808003c08003808003608003408002208002008001e08001c08001a08001808001408001208004e04004404004204003c04002204002004001e04000c04000a04000804003a00002800 6) = true := by decide +kernel

private theorem cert_L1_M2_R2_pm3021_BASE : ckA 10 272 1 7 3 51 0x962176215721562147214621732163214321321103219720872086207620572056204720462093208320732063205320432097108710761057105610471046107310631053104310921082107210621052103210072006200320031002100612061302120213 [] [] [(14, 2, 0, 13, 2, 0), (2, 16, 30, 2, 15, 30)] (.R 246 0x60bb005eb700428e0062c00062bc004e94004e90004c90004a90004e8c004c8c004a8c004a88004888004688004884004684004e74004c74004874004674004474004274004074003c74004e70004c70004a7000487000466c004e68004c68004a6800486800486000466000465c00305c002e54002c54003c48003048003a4400384000343c003c30003030001a30003a2c00342c002e2c00242c00182c00622800382800242800162800342400162000141c005618003418005614003414003a0c00140c003408001c08001a080034040064c70054b20054ae00408a003e7b003e77003e73003e6f003e6b00326300265600123a00123600123200122e00122a0062c00062bc0062b0005cb0005aac0054a40052a000629c00589c004e98004e94004c94004e90004c90004a90004e8c004c8c004a8c00488c004e88004c88004a88004888004688004e84004c84004a84004884004684004e80004c80004a80004880004680004480004280004e78004c78004a78004e74004c74004a74004874004674004474004274004074003c74004e70004c70004a70004870004670004470004070003a7000466c00386c004e68004c68004a68004868004c60004860004660004a5c00485c00465c00305c002e58002e54002c54004250004848004648004248003c48003a48003048002848004044003a4400284400264400244400384000364000244000343c003c34004830004230003a30003030002e30002430001a3000402c00382c00342c002e2c002a2c00242c00222c00182c006228003628002e28002428002028001628002e24004820004220003a2000182000162000401c00381c00181c00161c00141c00121c00101c005618001218005614001214001210000c10000a1000640c00620c00400c00380c00160c00140c00100c000e0c005608004e08004a08004808004608003408003208003008002008001e08001c08001a08001208005604003404000c04000a04000804005000003e00001c00 14 2 0 13 2 0 (.R 424 0x104e09104a09004e40004a4027464125464110460900464023364123244123144123402923382923362900468000467000466c00464823148123147123146d231449230e4923141d004628234829232e29004828002e28244a29174a29004a28254c29004c28264e29004e280a629d0a069d27384127144127402927382927620d00629c004e80004e7031069d271681270e81270681271671270e71270671004e2c004e1c004e0c31069d27422d273a2d27421d273a1d27420d273a0d004e84004e74004e0c271885271085271875271075253841251441264029254029244029253829201629274a0d27480d004c80004a80004a70004e3000423000402c004028004e2000422000401c004a0c00480c00400c270e85272281262281252281251671250e71274a45261645251645273c31211631210e3126422d25422d20422d204229263829211629273c21270e21210621274a1d25421d23421d20421d25420d24420d20420d25100d24100d250e0d004c84004a84004880004e78004c70004e44004c44004a44004a2c00422c004a20004820004e1c004a1c00421c00420c252485271685261685260e85272281262281252281242281271a79271671261671250e49274845264845254845253a45251645274c2d253a2d21242d210e2d243829212429270e21250e21240e2125062124062127481d25481d253a1d21241d26161d253a0d21240d240e0d002028004a74004870004248004844004044003840003c34003c30004c2c003828003628003c2000481c251875271671261671251671241671232249212249244245234245204245263a452524452424452616451c14411e18351e3a31263a2d262e2d2038291b38291c16291e3a21251821263a1d262e1d25181d24181d17161d004c74004a48004848004844004644004244003a44004e34004a30004830003a3000382c002e2c003828003a2000381c002e1c00380c000a08272475262475274c49251649241649240e492416452316452116451d1645271835274c312516312416311d1631240e31210e311d0e3127482d26482d25482d17482d243a2d233a2d213a2d203a2d1c3a2d1c3a291d16292416212406212106211d062117481d243a1d233a1d213a1d203a1d1c3a1d24161d243a0d213a0d203a0d1c3a0d24160d051e09005668004e48004c48004e34004e30004c3000482c003a2c003a28003a1c00241c001e14003a0c1a0aad31589d274685264685254685254481234481274a792746752646752546752744752644752544712344712b026926305d253c49243a49233a49213a492630492716492616492128451e1835270435263c31253c31263031271631261631240e31210e311d0e3125482d243a2d233a2d213a2d27342d26342d25342d24342d172a2d1d242d2038291d2429121629253c211e18210b18212406212106211d0621243a1d233a1d213a1d1d241d17181d12181d20161d1d161d1c161d12161d17121d08061d0f34150f0815243a0d213a0d1d240d20160d1d160d1c160d12160d23480924300923300900100c003c2000182000181c004830004230003c30003a3000243000242c00242800629c00589c004880004870004868004860003c48003048002848002844005614004e08004808005604004c9e002c53005cb0005aac004e98004c9000488c00466c00486000466000465c002e58002e54002e30002e2c00121c005618001218001214001e10001210004a08004808004608001a08 2 16 30 2 15 30 (.L 27 0xf0c05060805001e18000c10001e0401043d0f34191a12190f04190612110656090256050f34051a0a05000a040012140012100034240034140056081a04251a04152b34090034081a1e09051e09001e08 1 15))) = true := by decide +kernel

private lemma pm_cases_L1_M2_R1 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 1 + 5 < e) (hen : e < n - 2) (hR1 : e + 1 = n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 1, 1 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {1, 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 < m) ^^ decide (e - 1 < m))) :
    PmAt 3 0 1 2 1 e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 2 1 1 e (b x) (b y) (b x') (b y') := by
  have Y := lay_of (n := n) (Z := 9) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have mx_lt : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) < 4 := by
    have := lt_lt (b x) (2 * 1 + 2); have := lt_lt (b x) (2 * (1 + 1) + 2); omega
  have my_lt : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 1) + 2) < 4 := by
    have := lt_lt (b y) (2 * 1 + 2); have := lt_lt (b y) (2 * (1 + 1) + 2); omega
  have mx'_lt : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b x') (2 * 1 + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b y') (2 * 1 + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hm1 : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 1) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R1_m1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0x83214321831143113211032103118310731043108210721032100320031002120213 1) 1 = true ∧ ei (cd 0x83214321831143113211032103118310731043108210721032100320031002120213 1) 8 = 1 + 1 ∧ b1 (cd 0x83214321831143113211032103118310731043108210721032100320031002120213 1) 0 = false := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R1_m0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 0) 1 = true ∧ ei (cd 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne mx_lt; generalize lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 1) 1 = true ∧ ei (cd 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x8621762156214621632187118611761157115611471146117311631143118211621132110721062106110311872086207620572047208320732087108610761057105610471046108310731063108210721062103210072006200710061002100612061302120213 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
  have hm2 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨
      lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R1_3_m2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 0) 1 = true ∧ ei (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm0]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 1) 1 = true ∧ ei (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 2) 1 = true ∧ ei (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 2) 0 = true := by decide
      have heq8 : ei (cd 0x87118611761157115611471146117311631143118211621132110721032106118720762057204720832073208610761057105610471046107310631072106210321007200620071002100612061302120213 2) 8 = 7 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; have h1 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 1 := fun h => hne (Or.inl h); have h2 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 2 := fun h => hne (Or.inr h); rcases (show lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 0 ∨ lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 by omega) with hv | hv <;> (rw [hv]; decide)
  rcases hm2 with hm2_1 | hm2_2
  · have hm3 : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R1_31_m3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 0) 1 = true ∧ ei (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 1) 1 = true ∧ ei (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 2) 1 = true ∧ ei (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 2) 0 = true := by decide
        have heq8 : ei (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 2) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2_1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 3) 1 = true ∧ ei (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 3) 8 ≠ 1 + 1 ∧ b1 (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 3) 0 = false := by decide
        have heq8 : ei (cd 0x86217621562146216321861176115611461163116211062186207620572047207320721007200612061302120213 3) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact Or.inl ⟨hm0, hm1, hm2_1, hm3⟩
  · have hm3 : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 1 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R1_32_m3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 0) 1 = true ∧ ei (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 1) 1 = true ∧ ei (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 2) 1 = true ∧ ei (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 2) 0 = true := by decide
        have heq8 : ei (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 2) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 3) 1 = true ∧ ei (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 3) 8 ≠ 1 + 1 ∧ b1 (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 3) 0 = false := by decide
        have heq8 : ei (cd 0x86117611571156114711461173116311431182116211321103210711871076105710471073107210072007100612061302120213 3) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact Or.inr ⟨hm0, hm1, hm2_2, hm3⟩


private lemma pm_cases_L1_M2_R2 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 1 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 1, 1 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {1, 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 < m) ^^ decide (e - 1 < m))) :
    PmAt 2 0 1 2 1 e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 1 2 1 e (b x) (b y) (b x') (b y') ∨ PmAt 3 0 2 1 1 e (b x) (b y) (b x') (b y') := by
  have Y := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have mx_lt : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) < 4 := by
    have := lt_lt (b x) (2 * 1 + 2); have := lt_lt (b x) (2 * (1 + 1) + 2); omega
  have my_lt : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 1) + 2) < 4 := by
    have := lt_lt (b y) (2 * 1 + 2); have := lt_lt (b y) (2 * (1 + 1) + 2); omega
  have mx'_lt : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b x') (2 * 1 + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b y') (2 * 1 + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hm1 : lt (b y) (2 * 1 + 2) + 2 * lt (b y) (2 * (1 + 1) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_m1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨by decide, by decide, fun z m hc => ?_⟩
    have hcd : b1 (cd 0x932143219311431132110321031193104310921032100320031002120213 1) 1 = true ∧ ei (cd 0x932143219311431132110321031193104310921032100320031002120213 1) 8 = 1 + 1 ∧ b1 (cd 0x932143219311431132110321031193104310921032100320031002120213 1) 0 = false := by decide
    simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
    rw [hc.2]; rw [one_tb, decide_eq_false hne]
  have hm0 : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) = 2 ∨
      lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
      (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_m0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x92103210021002120213 0) 1 = true ∧ ei (cd 0x92103210021002120213 0) 8 = 1 + 1 ∧ b1 (cd 0x92103210021002120213 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; have h2 : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) ≠ 2 := fun h => hne (Or.inl h); have h3 : lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) ≠ 3 := fun h => hne (Or.inr h); rcases (show lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) = 0 ∨ lt (b x) (2 * 1 + 2) + 2 * lt (b x) (2 * (1 + 1) + 2) = 1 by omega) with hv | hv <;> (rw [hv]; decide)
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0x92103210021002120213 1) 1 = true ∧ ei (cd 0x92103210021002120213 1) 8 = 1 + 1 ∧ b1 (cd 0x92103210021002120213 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm1]; decide
  rcases hm0 with hm0_2 | hm0_3
  · have hm2 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_2_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 0) 1 = true ∧ ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 1) 1 = true ∧ ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 2) 1 = true ∧ ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 2) 0 = true := by decide
        have heq8 : ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210611031197208720762057204720732097108710961076105710561047104610931073106310721062103210072006200710061002100612061302120213 2) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    have hm3 : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_2_m3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 0) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 1) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 0 = true := by decide
        have heq8 : ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm2]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 8 ≠ 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 0 = false := by decide
        have heq8 : ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    exact Or.inl ⟨hm0_2, hm1, hm2, hm3⟩
  · 
    have hm2 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 ∨
        lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 2 := by
      by_contra hne
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
        (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_3_m2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 0) 1 = true ∧ ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 0) 0 = true := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm0_3]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 1) 1 = true ∧ ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 1) 0 = false := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; rw [hm1]; decide
      · refine ⟨by decide, by decide, fun z m hc => ?_⟩
        have hcd : b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 2) 1 = true ∧ ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 2) 0 = true := by decide
        have heq8 : ei (cd 0x97118711961176115711561147114611731163114311921182116211321107210321061197208720762057204720932073209610761057105610471046107310631072106210321007200620071002100612061302120213 2) 8 = 7 - 1 := by decide
        simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
        rw [hc.2]; have h1 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 1 := fun h => hne (Or.inl h); have h2 : lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) ≠ 2 := fun h => hne (Or.inr h); rcases (show lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 0 ∨ lt (b x') (2 * 1 + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 by omega) with hv | hv <;> (rw [hv]; decide)
    rcases hm2 with hm2_1 | hm2_2
    · have hm3 : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_31_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 0) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 1) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 0 = true := by decide
          have heq8 : ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 2) 8 = 7 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 1 = true ∧ ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 8 ≠ 1 + 1 ∧ b1 (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 0 = false := by decide
          have heq8 : ei (cd 0x96217621562146216321961176115611461163116211062196207620572047207320721007200612061302120213 3) 8 = 7 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inl ⟨hm0_3, hm1, hm2_1, hm3⟩)
    · have hm3 : lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 1 := by
        by_contra hne
        refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
          (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
          (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L1_M2_R2_32_m3
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 0) 1 = true ∧ ei (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 0) 8 = 1 + 1 ∧ b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 0) 0 = true := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm0_3]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 1) 1 = true ∧ ei (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 1) 8 = 1 + 1 ∧ b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 1) 0 = false := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm1]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 2) 1 = true ∧ ei (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 2) 8 ≠ 1 + 1 ∧ b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 2) 0 = true := by decide
          have heq8 : ei (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 2) 8 = 7 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; rw [hm2_2]; decide
        · refine ⟨by decide, by decide, fun z m hc => ?_⟩
          have hcd : b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 3) 1 = true ∧ ei (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 3) 8 ≠ 1 + 1 ∧ b1 (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 3) 0 = false := by decide
          have heq8 : ei (cd 0x9611761157115611471146117311631143119211821162113211032107119710871076105710471073107210072007100612061302120213 3) 8 = 7 - 1 := by decide
          simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
          rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * 1 + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
      exact Or.inr (Or.inr ⟨hm0_3, hm1, hm2_2, hm3⟩)


set_option maxHeartbeats 2400000 in
private lemma branch_L1_M2_R2_pm2012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 1 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 1, 1 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {1, 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 2 0 1 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 1 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (2) k → Wc n (b p₂) true (1) (2) (k + 1) →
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
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_0]; exact hz2'
  have hR0 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (2) k₁ → Wc n (b p₂) true (1) (2) k₂ →
      Zo (2 * n - 1) (d p₁ y') (0) = true → Zo (2 * n - 1) (d p₂ y') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k → Wc n (b p₂) false (1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (2 * (e - 1) + 3) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (show 6 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (show 6 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e - 1) k₁ → Wc n (b p₂) false (1) (e - 1) k₂ →
      Zo (2 * n - 1) (d x' p₁) (2 * (e - 1) + 3) = true → Zo (2 * n - 1) (d x' p₂) (2 * (e - 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k → Wc n (b p₂) false (2) (e - 1) (k + 1) →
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
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm2012_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm2012_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 1) (by decide) (by decide) (show 10 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (2) (e - 1) k₁ → Wc n (b p₂) false (2) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ y') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (2) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR2_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.2.2.1, hxy'.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR3_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e) k → Wc n (b p₂) false (1) (e) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (0) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (0)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm2012_R3_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 6) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 6) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (show 6 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (show 6 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm2012_R3_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 8) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (4) (5) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm2012_R3_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 8) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 2) (by decide) (by decide) (show 7 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm2012_R3_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 1) (v := 9) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 1) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 8) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_x' (by decide) hc3
        have w_hc4 := hc_std (s := false) (u := 1) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 2) (by decide) (by decide) (show 8 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc1 e_hc3; exact hR1 (4) (k + 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR3 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (e) k₁ → Wc n (b p₂) false (1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (0) = true → Zo (2 * n - 1) (d p₂ x') (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 1) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm2012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 7) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 7) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR3 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 6) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y' (by decide) hc4
    rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (show 8 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_M2_R2_pm3012 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 1 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 1, 1 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {1, 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 1 2 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 2 1 e (b x) (b y) (b x') (b y') := hpm
  obtain ⟨q0, hq0⟩ := full true (1) (2) (e + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hmem : (e + 1) ∈ ({1, 1 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega)
  obtain ⟨q1, hq1⟩ := full false (2) (e) (0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp)
  have hR0_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (3) k → Wc n (b p₂) false (1) (3) (k + 1) →
      p₁ ≠ q0 → p₂ ≠ q0 → Zo (2 * n - 1) (d q0 p₁) (2 * (1) + 1) = true → Zo (2 * n - 1) (d q0 p₂) (2 * (1) + 1) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ q0) (2 * (1) + 1) = true := by
      rw [Zo_rev (rev q0 p₂ hne2.symm) (bd q0 p₂ hne2.symm) (bd p₂ q0 hne2)]
      cases h : Zo (2 * n - 1) (d q0 p₂) (2 * (1) + 1)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (3) k₁ → Wc n (b p₂) false (1) (3) k₂ →
      Zo (2 * n - 1) (d q0 p₁) (2 * (1) + 1) = true → Zo (2 * n - 1) (d q0 p₂) (2 * (1) + 1) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq0) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (2) k → Wc n (b p₂) true (1) (2) (k + 1) →
      p₁ ≠ q1 → p₂ ≠ q1 → Zo (2 * n - 1) (d p₁ q1) (2 * (2) + 3) = true → Zo (2 * n - 1) (d p₂ q1) (2 * (2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q1 p₂) (2 * (2) + 3) = true := by
      rw [Zo_rev (rev p₂ q1 hne2) (bd p₂ q1 hne2) (bd q1 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q1) (2 * (2) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3012_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq1
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (1) (2) k₁ → Wc n (b p₂) true (1) (2) k₂ →
      Zo (2 * n - 1) (d p₁ q1) (2 * (2) + 3) = true → Zo (2 * n - 1) (d p₂ q1) (2 * (2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (1) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({1, 1 + 1, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR1_step (fun k p hk1 hk2 hp => ne_of_wc_sign (by decide) hp hq1) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm3012_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have w_hc4 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have e1 := wc_uniq bd rev anti fit w_hc1 hq1; have e3 := wc_uniq bd rev anti fit w_hc3 hq1
    subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have w_hc3 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 0) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0
    subst e1 e3; exact hR0 (4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz

set_option maxHeartbeats 2400000 in
private lemma branch_L1_M2_R2_pm3021 {n N e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) (hae : 1 + 5 < e) (hen : e < n - 2) (hR2 : e + 1 < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {1, 1 + 1, 1 + 1, 1 + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {1, 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {1, 1 + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (1 < m) ^^ decide (1 + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (1 < m) ^^ decide (1 + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (1 < m) ^^ decide (e - 1 < m)))
    (hpm : PmAt 3 0 2 1 1 e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 3 1 e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k → Wc n (b p₂) false (1) (2) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (0) = true → Zo (2 * n - 1) (d x' p₂) (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (0) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (0)
      · rfl
      · exact absurd h hz2
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_0]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1296) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp1
        subst e_hc1 e2; rw [ps_0]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 10) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp2
        subst e1 e_hc2; rw [ps_0]; exact hz2'
  have hR0 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (2) k₁ → Wc n (b p₂) false (1) (2) k₂ →
      Zo (2 * n - 1) (d x' p₁) (0) = true → Zo (2 * n - 1) (d x' p₂) (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (3) k → Wc n (b p₂) false (1) (3) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d x' p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ x' hne2) (bd p₂ x' hne2) (bd x' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3)
      · rfl
      · exact absurd h hz2
    rcases (show (k = 4 ∧ k + 1 = e - 2) ∨ (k = 4 ∧ k + 1 < e - 2) ∨
                 (4 < k ∧ k + 1 = e - 2) ∨ (4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 544) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 528) (l := [0, 1, 2, 3, 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 8)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (show 10 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1104) (l := [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 9)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R2_pm3021_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (show 11 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (show 11 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR1 : ∀ k₁ k₂, 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (1) (3) k₁ → Wc n (b p₂) false (1) (3) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ x') (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (1) (3) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 10) (f := 272) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, e + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
    (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_M2_R2_pm3021_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 1) (v := 2) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_x' (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 1) (v := 2) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_x' (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_x' (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 1) (v := 3) (k := 5) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_x' (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 1) (v := 3) (k := 4) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (show 9 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit _gr near a e ha1 hae hen _hem full x y x' y' hxy hxy'
  subst ha1
  rcases Nat.eq_or_lt_of_le (show e + 1 ≤ n - 2 by omega) with hR1 | hR2
  · have Y := lay_of (n := n) (Z := 9) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
    rcases pm_cases_L1_M2_R1 hn d b bd rev tri anti isl fit hae hen hR1 full hxy hxy' with h2 | h3
    · exact close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 2) h2
        (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R1_pm3012_BASE
    · exact close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 1) (E := 7)
        (by decide) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (pmCode := 3) h3
        (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M2_R1_pm3021_BASE
  · rcases pm_cases_L1_M2_R2 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' with h1 | h2 | h3
    · exact branch_L1_M2_R2_pm2012 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' h1
    · exact branch_L1_M2_R2_pm3012 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' h2
    · exact branch_L1_M2_R2_pm3021 hn d b bd rev tri anti isl fit hae hen hR2 full hxy hxy' h3

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2.sol
