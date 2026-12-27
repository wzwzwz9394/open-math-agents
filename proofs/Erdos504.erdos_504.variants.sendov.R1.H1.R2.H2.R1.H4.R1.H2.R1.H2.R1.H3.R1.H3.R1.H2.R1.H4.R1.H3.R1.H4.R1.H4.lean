import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
Layout L2_R2 late-e late-a late-y' branch, pair-mode 1232.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4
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
private theorem cert_pm_L2_R2_3_c3_02 : ckA 12 1089 2 9 0 67 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 [(2, 247), (3, 5)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 2 (.M 0 0x0 0 4 (.LM 44 0x62b00060b0006ec4006cc00078dc0076d8007cf0007aec0080fb007ef70083000082fc00850700840c00120c001e27002a3c003854003e700064c700407c0064040042830044840074040070040068040072ea006ae2006ade0066d2005ec20072d40066bc006ab8005eb8005cac0046880050b2004eae00488f005008004808004e00 44) (.LM 46 0xc0400080400181b00141300203000202800244000284b003050183c511e3651003c6c1e3e6d003e6c00365000283800103a00100c00120c001e27002a3c003c60003854003e78003e70000e04001a1f00407c0022340042830044840024440068040066d20066bc005eb8005ca4004688002e48004aa600488f00326300325f004808004a00003200 1)) (.LM 38 0xa0400080400161700141300222c00202800244400244000264b00284c00283800103a00100c00120c001e27002a3c003854003850003e7000407c000e04004283001a1f004484002234007004006ae2006ab4005aa8004688003444004caa00488f003a73003a6b004808004c00003a00 1)) (.LM 16 0xe04000c04000a04000804001a1f00181b00161700141300223400203000222c002028002444002440002c4b002c00 1)) = true := by decide +kernel
private theorem cert_pm_L2_R2_3_c0_12 : ckA 12 1089 2 9 0 62 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 [(2, 247), (0, 6)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 3 1 (.M 0 0x0 3 2 (.L 53 0x2c48810058800048802c50812c4e81243a8124427500589c005080004e800040740042740050840058a0005eb00062bf0064c40068c8006ad3006a0c00100c001a2300223400264400488400284c004487002a50004404002c57002e58005a04005204004a040054b6004ca6004ca2004696004692003e8200549800467c004c78003e78003c7000305c003676003472003263005890003608003208003400 32 44) (.LM 33 0x4274004074005084004e80004487006ea0006c9c0044040072dc0070d8005a04005204004a040076e70074e30054b6004ca6004ca2004696003e820078ec0078e800549800467c004c78003e78003c70007af3003676003472007a0c003608003400 29)) (.LM 33 0x4274004074005084004e800044870058a000569c004404005eb0005cac005a04005204004a040062bf0060bb0054b6004ca6004ca2004696003e820064c40064c000549800467c004c78003e78003c700066cb00367600347200660c003608003400 29)) (.LM 16 0xe04000c04000a0400080400181f00161b001417001213001e30001c2c001e28001c2400203c002038002443002400 1)) = true := by decide +kernel
private theorem cert_pm_L2_R2_31_c1_2 : ckA 12 1089 2 9 0 50 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 [(2, 247), (0, 253), (1, 4)] [] [] (.M 0 0x0 3 1 (.L 62 0x234275234075004684004680235281005280294c81294a81005294004c80004a80004074004274004c840052980056a4005aaf005cb40060b80062c300620c000e0c000c0c00161f00141b00202c001e28001c3e00244000243c001c30001820000822002848000804004487002a50004404000a04002c57001217002e58001a24004e0400489e00489a003e82004878003e78003c7000305c00223400367600347200326300264b00264700528c003608003208003400002600 29 35) (.LM 33 0x4274004074004c84004a80004487005298005094004404000a040012170056a40054a0001a24004e04005aaf0058ab00489e00489a003e82005cb4005cb0004878003e78003c70002234005ebb003676003472002647005e0c003608003400002600 29)) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R0_pos3 : ckA 12 1088 2 9 7 24 0xb931a93198317931693195319431b5216521542193215321194115411931153109410541053104310832083304220423 [] [(0, 7, 15), (11, 0, 15)] [] (.LM 42 0xc10061411060011001410000c000a00110612010a0a01001414001200090e190a00150a10110a1601091601060a01001a24002234002444001010000a0000101700264800182000284f002a50001c30002c54001e38002e5b00203f00162800162400142000121c001418000e18000c14002e0c000e08002004000800 4) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R0_pos1 : ckA 13 2178 3 10 7 26 0xca41ba41a9418a417a41a641a541c63176316531a43164312a4126411a5116511a4116410a510651064105410942094305320533 [] [(0, 7, 18), (11, 0, 18)] [] (.LM 44 0xc10061411060011001410000c000a00110612010a0a01001414001200090e190a00150a10110a1601091601060a01001a27001e3400263c00284c001010000a00001823001817002a50001c30002c57002e5800203800305c00224000326300244700162800162400142000121c001418000e18000c1400320c000e08002404000800 4) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R0_pos2 : ckA 13 2177 3 10 7 27 0xca41ba41a9418a417a41a641a541c63176316531a431643154312a5126512a41264125411a51165115410a5105410942094305320533 [] [(0, 8, 18), (13, 0, 18)] [] (.L 47 0xc0e19001818000e180c12190700190710010018240010000c2225081601002224001600111e25111c250c14190b1a0100202c002840002a50001418002c54001e28001e24002e5b00305c00223c002238003260002444001c2400162000346700264b000a2200082600081a002230001a2c00182800181c00101c00121800340c000a08002604000c00000800 6 12) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R0_pos0 : ckA 14 4357 4 11 7 27 0xdb51cb51ba519b518b51b751b651a651d741b741a6417641b54165413a613b5136512b612a612b511b610b6106510a520a5306420643 [] [(0, 6, 21), (9, 0, 21)] [] (.LM 41 0x2a40152841152641002a4c002840002640002030001032001018080019000c00060e01001000000e0015224108120107120100161f001c2c002838002a50002c54002e5b00305c002240001e42003260001e34001a28000e18003467002447000a1a00082a002a4400122000121c00340c000a08002404000800 16) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R1_pos3 : ckA 12 1088 2 9 7 9 0xb43054305320193015300930083204220423 [] [(3, 1, 30), (1, 5, 30)] [] (.L 14 0x50805000a0400080405060504060500080c000c10000e1800101f000a10000a0c000608000604001000 1 5) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R1_pos1 : ckA 13 2178 3 10 7 10 0xc5406540643026401a4016400a40094205320533 [] [(3, 1, 33), (1, 5, 33)] [] (.L 15 0x50805000a0400080405060504060500080c000c13000e1800101c001223000a10000a0c000608000604001200 1 5) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R1_pos2 : ckA 13 2177 3 10 7 10 0xc540654064302a4026401a400a40094205320533 [] [(4, 1, 33), (1, 6, 33)] [] (.L 15 0x60a05000c04000a04060805050805000a10000e1400101c001223000612000c14000c10000608000804001200 1 6) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R1_pos0 : ckA 14 4357 4 11 7 11 0xd6507650754037502b5027501b500b500a5206420643 [] [(4, 1, 36), (1, 6, 36)] [] (.L 16 0x60a05000c04000a04060805050805000a10000e1700101c001220001427000612000c14000c10000608000804001400 1 6) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R2_pos3 : ckA 12 65 2 9 7 25 0xb940a940b930a930a8309830793069309530b430a4309430a420942054209320532019301520093005200832083304220423 [] [(3, 23, 12), (24, 3, 12)] [] (.L 39 0xe180d001c0c00180c032839031e3114300d0e160d0f040d0330090f2c09002c08002c54003050002a4c00284c002648001e30001c2c00224a00143200142e002240002034001a2400142000121c001018000a1e00081a002c3c002838001e38001c3000300c00160c000a0c003008000804001e00 3 14) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R2_pos1 : ckA 13 2113 2 9 7 28 0xc940b940a940a8309830793069309530c430a430943054309420542093205320193015301520094009300530043005200832083304220423 [] [(3, 25, 12), (26, 3, 12)] [] (.LM 51 0x1014083415082415003420003414002414050e491a3021182421121e211a062112301d18061d122015100c151a061518340d00201800141b00346000305c002e5800243c001828002a5a001c3e002a50002844002234002030001c30001a2c00182400366b00264b002643000e2e000826003048002440001e20000e14000c1400340c00100c000e0c000a0c003608000c04000804002600 5) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R2_pos2 : ckA 13 1089 2 9 7 22 0xc931c4315431432114310431c940b940c930b930a93098307930693095309430932019300930083208330423 [] [(2, 14, 12), (15, 2, 12)] [] (.L 42 0x151805002a30002a04001804010455152831021a050c0405002830001a080018081504311404310c1e090c1c090d0209021e05001e30001a0400163600163200162800142400280800265200102600264800244400101c000e18000c14000a10002046000612002a50001c30002a08001e08001c08000608001e04002000 1 21) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R2_pos0 : ckA 14 5185 2 9 7 34 0xd940c940b940a9409840794069409540b930a9309830793069309530d4309430543084205420932053201940193015301520084009300530043005200832083304220423 [] [(3, 31, 12), (32, 3, 12)] [] (.L 85 0x1f180d003e3000180c1f32311924310324311f023112320d0c1205003248001824003e04010c7d1940490c24251f3219004048002424003218200a49121a2519221900324400243400401400320c201049190c45122235121c35122021200621190619122215110c1520061519400d193e0d002438002430003448003668004064002218000c0400386f00306600141b003a7000305c002e58002440001a28001a24002a5a001e42003c74002a50002848002438002234001e34001c2c001a2400428300427b00264b002647000e2e000826003e64002444001c34002020000c1400400c003e0c00100c000e0c000c0c000a0c004208001204000804002600 3 31) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R3_pos3 : ckA 12 1088 2 9 7 10 0xb430543053201930153009300530052004220423 [] [(4, 1, 2), (1, 6, 5)] [] (.LM 19 0xc0c06040d06020d000c08000c04060a09060209060805000a08000604000a0f000e1400101c001223000c14000c10000608000404001200 3) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R3_pos1 : ckA 13 2178 3 10 7 11 0xc5406540643026401a4016400a400640063005320533 [] [(4, 1, 2), (1, 6, 5)] [] (.LM 20 0xc0c06040d06020d000c08000c04060a09060209060805000a08000604000e17000e0f00101c001220001427000c14000c10000608000404001400 3) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R3_pos2 : ckA 13 2177 3 10 7 25 0xca50ba50a9508a507a50a650c540a5406540a53095306530a43064302a5029502a4026301a400a4006300942094305320533 [] [(6, 1, 5), (1, 8, 8)] [] (.L 46 0x11121d00221c00121c11161d09021d09140500222c00140411202d11182d111c250a10050a0c05001418001e2800223c00223800223000264400284c002a53002c5400161c001a3a002e5800202c001a2c00182000161c00305f002447002443000a22000a1a00081e00224000182c001c24001424001420000a0c003008000e04000c04000804002400 7 17) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R3_pos0 : ckA 14 4357 4 11 7 68 0xdb51cb51ba519b518b51b751b6517651d741c74187417641b541754165413b61375136510b6107510651db60cb60ba609b608b60b760db50cb50ba509b508b50b750d650b6507650d640b640a6407640b540a54075403b603a6037603b5037503740364035402b602b502a5027501b501740164015400b6007600b50075007400a520a5306420643 [] [(12, 1, 5), (1, 15, 8)] [(1, 12, 36, 1, 6, 36), (0, 49, 21, 0, 52, 21), (3, 45, 18, 3, 46, 18)] (.R 172 0x870b0076eb0076e70062d2005eca005cb7004487004483000c56000c3e000c3200084e00082e008504008300007ef8007cf40072e0007adc0074dc0070d80070d4006cd40070d0006ed0006ccc006cc8006ac80068c8006ec00062c0005ab00058ac0054a4005ca0004e98004c9400488c005284004c84004684004280005278004278004274003e74003c74004270004070003a7000526c00426c003c6c003a6c003a68003668004064003a64003864003664003c60003a6000425c003c5c003a5c003858002e58003a54003654003254004050003250002c5000384c00324c002e4c002c4c00284c00524800264800524400504400424400284400264400523c00423c003a3c00363c00323c002e3c002a3c00243c00223c00203c003a38003438001e38004034002834002234001e34004230003630002030001e30001a2c002428001628002224001624003e2000202000101c004218003618002a18001e18001818004014002414001e14001c14001814001014000e14000c14002610002210001010000a1000860c00420c00200c001e0c00180c00100c000c0c000a0c006808006208005c08005008002408002208007604007404006e04003204002604002204001e04001a04001804001604001404001204000e04000a04000804000604006e00006400006000005e00004400004200004000003e00003a00001000000400 1 12 36 1 6 36 (.R 201 0x3470c9386cc9386ac92d4c85133285123285294275293c75293675213a711d426d213a692136692942652140651d386521366529425d293c5d213a5d00324d172c4d19264929424519264521363d1d363d1d2a3d192a3d111a3d0a163d09163d0a023d09023d213a392942352140352028351128350028352136312102310f1a2d0f022d213619210219294215214015080e150f06150c06150f02150c02150f021108021110180d21020d1150093774052136051d2a05192605211e051d1e051b1e05171e05151e05101e050e1e051018050f18050618050318050d1605080e051b0c05150c050f0c05060a053760013160011940011440011d3e01083e01193601002e3c00203000202000200c00100c001004003043003023006ed0003c60003a60003a5c003a54003a3c003a38007adc00427800427400426c00423c00423000421800420c007cf40062c00052840052780060000066c3007ef8006ccc006cc80054a4002834001a2c00101c004014000e14000a0c005008001a04000e04000a040080ff0056ab004ea2002837002c1f0028170083000074dc0070d80070d40070d00058ac005a98004e98004c94004274003c74003a6000385800325400325000384c00324c00284400323c006e04003204003e000036000078f6006ade00489600387e00387a0038760085040072e00078d40070d4006cd4006ed0006cc8006ac8005ab000488c005284004c84004684004280005278004274004270004070003a7000426c003c6c003a6c00406400386400425c002e58003654004050002c5000384c00324c00284c004244004034001e30004014000c04 0 49 21 0 52 21 (.R 119 0x2e4c005244004230004218002414001014004210001e10005a0c005204003a040068001132a517424d21384d1d4245210a31000821210a19125215124215082015121e15211c15294211292611212611211c11170a110f0a110e0a112d420d210a0d293a051d3205003205291a05346401193a01042601011a010068c8004270005264003a6400524c00424c005248004248005244004244003a44005214004214002e14002014001e14001c1400101000200c005204003204001a040010040026003470c93400c91332a51232a51132a51132851226851126851132752132712942651d426513425d21324d12143d11123d2134391018152902152102151702151002150f02150e021508021110020d082005291e05211e051d1e05191e05171e05111e05101e050e1e050d1e051332010070c8003a6c004268004264004248003244001e28001e24001814001e10004204002004001e04000c04000604006800003200 3 45 18 3 46 18 (.L 44 0x80401001008001000020621080201000608000200020821035009042209080209022205016e0100221000500c002204006e00000400042645012645020a21000221115211294211114211292e11132e11172611291e11171e11111e11285c0d052409115205113a05132e05172605001805000c053768010268010c4201064201005c0c 0 8)))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R4_pos3 : ckA 12 1025 2 9 7 12 0xb43074305430642054207320632053201520052004220423 [] [(1, 5, 15), (6, 1, 15)] [] (.L 28 0xa0c050014180014040a02190a0805001404000c040008040a12110a1005080a05060a05040a0500142000101c001210000e1000080c00162b00162700040e001424001014000c14000a10000a04000404001600 1 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R4_pos1 : ckA 13 2177 2 10 7 12 0xc43074305430642054207320632053201520052004220423 [] [(1, 5, 15), (6, 1, 15)] [] (.L 28 0xa0c050014180014040a02190a0805001404000c040008040a12110a1005080a05060a05040a0500142000101c001210000e1000080c00162b00162700040e001424001014000c14000a10000a04000404001600 1 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R4_pos2 : ckA 13 2113 2 10 7 12 0xc43084305430742054208320732053201520052004220423 [] [(1, 5, 15), (6, 1, 15)] [] (.L 28 0xa0c050014180014040a02190a0805001404000c040008040a12110a1005080a05060a05040a05001420000e22001210000e1000080c00162b00162700040e001424001014000c14000a10000a04000404001600 1 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R4_pos0 : ckA 14 4417 2 11 7 12 0xd43084305430742054208320732053201520052004220423 [] [(1, 5, 15), (6, 1, 15)] [] (.L 28 0xa0c050014180014040a02190a0805001404000c040008040a12110a1005080a05060a05040a05001420000e22001210000e1000080c00162b00162700040e001424001014000c14000a10000a04000404001600 1 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R5_pos3 : ckA 12 1025 2 9 7 14 0xb940a940984079407930693095309430932019300930083208330422 [] [(8, 0, 20), (0, 9, 23)] [] (.L 18 0xa10010014000010000a120108120100142000162800182c00101c000e18000c14000a10001a33000612001424001220000608001a04 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R5_pos1 : ckA 13 2177 2 10 7 15 0xca40ba40a9408a407a407a306a30a530a430a3201a300a30093209330422 [] [(8, 0, 20), (0, 9, 23)] [] (.L 19 0xa10010014000010000a120108120100142000162b00182c001a3000101c000e18000c14000a10001c37000612001424001220000608001c04 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R5_pos2 : ckA 13 2113 2 10 7 15 0xca40ba40a9408a408a307a306a30a530a430a3201a300a30093209330422 [] [(9, 0, 23), (0, 10, 26)] [] (.L 19 0xb12010016000012000b140109140100162400182c001026001a3000101c000e18000c14000a10001c37000612001628001424000608001c04 0 11) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R5_pos0 : ckA 14 4417 2 11 7 16 0xdb40cb40ba409b408b408b307b306b30b530b430b3201b300b300a320a330422 [] [(9, 0, 23), (0, 10, 26)] [] (.L 20 0xb12010016000012000b140109140100162400182f001a30001026001c3400101c000e18000c14000a10001e3b000612001628001424000608001e04 0 11) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R6_pos3 : ckA 12 1025 2 9 7 13 0xb940a94098407940793069309530943093201930093008320833 [] [(7, 0, 20), (0, 8, 23)] [] (.L 18 0x90e01001200000e0009100107100100121c001424001628000e18000c14000a1000080c00182f00040e00122000101c000404001800 0 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R6_pos1 : ckA 13 2177 2 10 7 14 0xca40ba40a9408a407a407a306a30a530a430a3201a300a3009320933 [] [(7, 0, 20), (0, 8, 23)] [] (.L 19 0x90e01001200000e0009100107100100121c00142700162800182c000e18000c14000a1000080c001a3300040e00122000101c000404001a00 0 9) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R6_pos2 : ckA 13 2113 2 10 7 14 0xca40ba40a9408a408a307a306a30a530a430a3201a300a3009320933 [] [(8, 0, 23), (0, 9, 26)] [] (.L 19 0xa10010014000010000a1201081201001420001628000e2200182c000e18000c14000a1000080c001a3300040e001424001220000404001a00 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R6_pos0 : ckA 14 4417 2 11 7 15 0xdb40cb40ba409b408b408b307b306b30b530b430b3201b300b300a320a33 [] [(8, 0, 23), (0, 9, 26)] [] (.L 20 0xa10010014000010000a120108120100142000162b00182c000e22001a30000e18000c14000a1000080c001c3700040e001424001220000404001c00 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R7_pos3 : ckA 12 1025 2 9 7 31 0x74216421b940a9409840794069409540b4309430843074306430543084207420642054209320832073206320532019301520093005200832083304220423 [] [(1, 29, 36), (30, 1, 36)] [] (.LM 59 0x262813282913122900282800262414162913242500282c002424142a2d121025002a2c00242015202d15182d141e29131c25122221121a21002a30002e5400305c003263003464003668002a4000283c00203c002638001e38002434001c34002220001a2000181c00101800386f002c57002c53002c4f002c4b002c47000a1e00081a002a5000284c00264800244400202c00182c001e28001628001c24001424001220000a0c003808000804002c00 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R7_pos1 : ckA 13 2177 2 10 7 31 0xc52175216521742164215421432114310431ca40ba40a9408a406a40a540c430a4305430a420a32053201a30153015200a30053005200932093304220423 [] [(1, 26, 39), (27, 1, 39)] [(1, 9, 33, 1, 6, 33), (6, 1, 2, 9, 1, 5)] (.R 72 0x1034750c0e05090e0500344000181c00121c1038751038691c1c410c1c1d091c1d003838001c1c0e32710e141d003238001c281920391900390e1a290e1629060a05193001001824001c30001c2c001c24002038002030002240000a0400244700101700326000264800142000141c003a6800386400346400326000305c00284c001c2c00182c001a2800162400141c003c77003c73002c5e002a53001e37000c2600081e003a70003a6c003868003240001c34001628000c14000c0c002a08003c04003604000e04000804003000002c00001e00001c00 1 9 33 1 6 33 (.R 2 0x3a40000c04 6 1 2 9 1 5 (.L 7 0x1b2005101805003640001804103a6d0c1205001204 1 27))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R7_pos2 : ckA 13 2113 2 10 7 83 0xca31ba31a9318a316a31a531b431a431943184315431c521a52185216521b4219421842174215421a32193218321732143211a4119411a31193114310a410431ca40ba40a9408a4089407a406a40a540c930a9308a307a306a30a530c430a430943064305430a52095206520a4209420842064205420a320932083206320532043201a40194015401a301530143015200a9005400a3005300430052004200932093304220423 [] [(1, 64, 39), (65, 1, 39)] [(1, 14, 33, 1, 8, 33), (8, 1, 2, 14, 1, 5), (21, 1, 15, 20, 1, 15), (38, 1, 20, 39, 1, 23), (38, 2, 20, 39, 2, 23)] (.R 758 0x29031d020319270f010470d9476ca94704a5450e853b0e852c28652228652c56612c26612344551b44552c4a512b44512542512c564d26564d2c4a4d2c3c4d2b304d2c4a492c3c492526491e2649141229149a25400e2545801d3b801d4772093070050270052a6c05296c051544052220051c16051116051016050e1605008ee40072dc008ed80070d8004a84005660004454004450004a4c003c4c004a4800382c00222c00202c001c2c009a24008c2400801c007204007004006c044697014696ed4786e54786d94370d90470d90170d92526853b0e853b0c852b2661222c553b96512b4251224251222c514b0e513b0c5125564d1e564d2556491c462d11462d10462d0e462d23302d4d962546962540961d3b961d39961d400c1d3b0c1d070c113986053886052316050086e40086e000990c0097000096ec00466000445800425000564c00564800462c00962400961c008018007618007210007010000c10009804000c04370f354b03014b02ed2c56790b26712b26612326612246592126512b464d1c464d2b46492126490b20450b464123262d4b022537781d36781d4b021d210e194002193b02194c96050696053678052a7805297805006ca8006ca4007ad8008f0c0084f4009a84005878005678003c6c00365c004658004c50004a4c00464c00424c00464800423400781c006e1c006c1c004e1c00421c009804009604009404009204008604008404001404149d35377335149d2d079b2d079b29079b2536791d2a791d29791d39031d36031d2a031d29031d27031d02031d4b9b1927031947030d4d0305468b014702f1468aed4d96e54372e10472e1417cdd2152d9415eb5415e9d015e9d2a529d2b5899142c992c56950b268d2b46892b46854d0e852c3e792c36792b36792c566d2c466d2b466d22466d2b386d2c2e6d2b2e6d2234652b46612336612b26611b465d264659224659233659232e592234551b3455232e55252e512126512b464d23404d21404d21304d1e304d1c304d252e4d232e4d2b4649234049214049232e49202649224641233641232e39214035211e351c302d111e2d101e2d4d0e25460225400225275e1d21401d21121d46021d45021d41021d40021d3c021d39021d38021d37021d36021d2f021d214019200e19400219408a053b8a054c82054b82054a82054982054382054282053c82053982053882053782053682053082052f82052e82052a82052982050a82050282053b8005080e050a0c05007cdc00384400364400364000383800382c00970c0096f80096e400467800467000466c004a5c00465c004644004638009b2c009b28009b2400569400568c005670005660009d34009d2c005eb40058ac006ca8005e9c00589400528400587c009a24008c24004224009a1c008c1c008a1c00401c001a1c00121c009618008018005208001204000e04000c04009f3b005eb7005eb30052aa001e27001a1f00181b00a13c00992c009b28009b2400970c008704008504008d00008b00008300008cec008aec0082ec0084e40082e40082e00078dc0078d80082c00060bc0078a80078a4006ca40054a40052a0005e9c00529c007684004e84004c84004678003e7800466c00386c00446800366800965000364400303c009a3400263400243000302c00262c00961c00941c00921c00261c00961800821000820800980400960400940400920400840400800400780400760400913200912e00912a009126007f0a007f06007f020074fa0074f60074f20074ee004ca2004c9e003a7e003a7a00307200306e00306a00a3400088fc0090e8007ee80096e40086e40078dc0078d80074d40062c00078a80078a4005894004c9400588c00568c004c8c004a8c004688007684006c84005284004e84004c8400468400448400468000428000587c004678005670003e7000466c004468004464004660004260004060003c60003a60003860003260004a5c00465c00385c00365c009a4c00404c00304c00404800464000423c00223c00203c002e38004034001e3400302c00262c001a2c00422400401c00721000a547008f1b008f17008f130068e60066d60064c700488f00488b00488700488300103a000a2e00a34000a13c009d34009d2c009b2c00992c009b28009b24009b18009718008f18008d1400990c00970c008f0c009508009904009704009504009304008b04008704008504009700008d00008b000083000088fc0096f80082f80084f4008af00082f0008cec008aec0082ec0080ec007ee8009ae40096e40086e40084e40082e40086e00084e00082e00072e0009adc0082dc007cdc0078dc0072dc0082d8007ad80078d80070d8006ed80074d40082c00070c00062c00082bc0060bc0082b80082b4005eb4005cb40058ac0082a80078a8006ca80082a40078a4006ca40060a40054a40052a000809c00769c005e9c005a9c00549c00529c005898005698005894005694004c9400588c00568c004c8c004a8c004a88004688007684006c84005284004e84004c84004a8400468400448400468000428000587c005678004678003e78005670004670003e7000466c00446c003c6c00386c004468003668004464003464004660004260004060003c60003a6000386000366000326000585c00565c004a5c00465c00385c00365c004458003658002e58003654003454002e54002c54009c50009a50009650004250003250002e50002c50009a4c00404c003c4c00384c00304c002e4c00284c005848005648002e4800284800264800464400384400364400464000444000364000224000423c00303c00223c00203c004638003838002e38002238009a34004034002634001e3400243000302c00262c00222c00202c001e2c001c2c001a2c009228008228007828007628002828009a24008c24004224002824001424009a1c00961c00941c00921c008c1c008a1c00401c00281c00261c001a1c00121c00101c009618008018002818001418000e18008210007210007010000e10000c1000a40c00100c008c08008208007208007008006808006408005408009a04009804009604009404009204008e04008c04008a04008604008404008204008004007804007604001604001204000e04000c04000a04000804006600004800 1 14 33 1 8 33 (.R 14 0x8a84007684004464005860003654005650004a5000584c004c4c005848002824008a1c002a04001004 8 1 2 14 1 5 (.R 80 0x9508009b04009304004c5000282800941c00921c004210002810002610001a10000e10002a04390f35370f35148b054d0f05410e85040e852658512642512c3251410e51040e51410e4d040e4d040e35140e294a821d49821d39821d38821d04821d37781d36781d0a781d154605233805232205008284004c84005864004654008a5000825000765000585000824c00821c00781c003804002204262685262485410e852c30652c28652336552c56512656512c4a512544514542513b42512232512c2451450e51410e513b0e5126584d410e4d265849141229418a1d408a1d3c8a1d3b8a1d1c1c05111c05001c04 21 1 15 20 1 15 (.R 67 0x82ec009ae4009adc008250007250007050006c5000762800701c006c1c004c08007604004c0427031d270319020319219b05139b052703014128ed0128ed4d82e54d0ee54d82dd4172dd022899012899380885360885390e513908513808513608514102513902513802513602513002512e025127025102025138084d3808353b282914022939821d38821d39081d38081d36081d210e110a92052e82052782053070050270050070c00072100070080084e40082e40084e00082e00082b800829c009204002804 38 1 20 39 1 23 (.R 0 0x0 38 2 20 39 2 23 (.L 118 0x468025460e2546801d46761d008024008d00008cec464f01464eed008c9c468e9d46049d008e9c008c0847529d460209022805008ea40060a4005a9c006080005a800028044754a53026812d2681301a812d824d30704d2d424d301a4d3070351442050082b4008ea800809c005a8400824c00704c005a4c0070340042042783014612ed414eb54702a9474ea547029d46029d40029d2d5c852d4e852d28852d5c512d4e4d41424d38424d30424d27424d27164d384235304235278205210e0500425000424c00423400421c00829c008284007084006c84006084005c84004e84005c50004e2c00762400761c0028080054040914ed219ae1139ae10d9ae14d72e1219ad94d6ed94702a541769d47029d46029d40029d3b029d4128853828853628853028852e2885272885380e85360e852e8251278251307051027051380e4d380e3527022d3b02293b02253b021d1472093b4e052a4e05294e05004e08004e04 9 70)))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R7_pos0 : ckA 14 4417 2 11 7 87 0xdb31cb31ba319b316b31b531c431b431a431943184315431d521b52185216521c421a4219421842174215421b321a32193218321732143211b411a411b311a3114310b410431db40cb40ba409b408b408a407b406b40b540da30ba309b307b306b30b530d430b430a43064305430b520a5206520b420a420942064205420b320a32093206320532043201b401a4015401b301530143015200ba005400b3005300430052004200a320a3304220423 [] [(1, 66, 42), (67, 1, 42)] [(1, 14, 36, 1, 8, 36), (8, 1, 2, 14, 1, 5), (21, 1, 15, 20, 1, 15), (38, 1, 20, 39, 1, 23), (38, 2, 20, 39, 2, 23)] (.R 787 0x290329020325270f090472dd4a6ea94a04a5480e853c0e852c28652228652c56612c26612344551b44552c4a512b44512542512c564d26564d2c4a4d2c3c4d2b304d2c4a492c3c492526491e264914122914a225420e2548841d3c841d4a74093172050272052a6e05296e051544052220051c16051116051016050e16050094e80074e00094dc0072dc004a84005660004454004450004a4c003c4c004a4800382c00222c00202c001c2c00a22400922400841c007404007204006e04499f09499ef14a8ce94a8cdd4672dd0472dd0172dd2526853c0e853c0c852b2661222c553c9e512b4251224251222c514f0e513c0c5125564d1e564d2556491c462d11462d10462d0e462d23302d519e25499e25429e1d3c9e1d3a9e1d420c1d3c0c1d070c113a8c05398c05231605008ce8008ce400a118009f08009ef000466000445800425000564c00564800462c009e24009e1c008418007818007410007210000c1000a004000c04380f454f03094f02f12c56790b26712b26612326612246592126512b464d1c464d2b46492126490b20450b464123262d4f0225387a1d377a1d4f021d210e194202193c0219509e05069e05377a052a7a05297a05006ea8006ea4007edc007cdc009518008afc0088f800a284005878005678003c6c00365c004658004c50004a4c00464c00424c004648004234007a1c00701c006e1c004e1c00421c00a004009e04009c04009a04009804008c04008a0400880400140414a54538754514a53d07a33d07a33907a33507a331377b292a7b29297b293a03293703292a03292903292703290203294fa3252703254a031951030d4991094a02f54990f1519ee94674e50474e54380e12152dd435eb5435e9d015e9d2a529d2b5899142c992c56950b268d2b46892b4685510e852c3e792c36792b36792c566d2c466d2b466d22466d2b386d2c2e6d2b2e6d2234652b46612336612b26611b465d264659224659233659232e592234551b3455232e55252e512126512b464d23404d21404d21304d1e304d1c304d252e4d232e4d2b4649234049214049232e49202649224641233641232e39214035211e351c302d111e2d101e2d510e25490225420225275e1d21401d21121d49021d48021d43021d42021d3d021d3a021d39021d38021d37021d2f021d214019200e194202194290053c90055086054f86054e86054d86054c86054686054586054486053d86053a86053986053886053786053186052f86052e86052a86052986050a86050286053c8405080e050a0c050080e000384400364400364000383800382c009f18009f00009ee800467800467000466c004a5c00465c00464400463800a33c00a33800a33400a33000569400568c00567000566000a54400a53c005eb40058ac006ea8005e9c00589400528400587c00a22400922400422400a21c00921c00901c00401c001a1c00121c009e18008418005208001204000e04000c0400a74b0060bf0060b70060b30052aa001e27001a1f00181b00a94c00a13c00a33800a33400a330009f18008d0c008b0c00890c0093080091080087080092f00090f00086f0008ae80086e80088e40086e4007ae0007cdc007adc0086c40062c0007aa8007aa4006ea40054a40052a0005e9c00529c007884004e84004c84004678003e7800466c00386c004468003668009e5000364400303c00a23400263400243000302c00262c009e1c009c1c009a1c00981c00261c009e1800861000860800a004009e04009c04009a04009804008a04008804008404007a0400780400974200973e00973a00973600973200831600831200830e00830a0077020076fe0076fa0076f60076f2004ca2004c9e003a7e003a7a00307200306e00306a00ab50008f040096ec0082ec009ee8008ce8007ae0007adc0076d80064c4007aa8007aa4005894004c9400588c00568c004c8c004a8c004688007884006e84005284004e84004c8400468400448400468000428000587c004678005670003e7000466c004468004464004660004260004060003c60003a60003860003260004a5c00465c00385c00365c00a24c00404c00304c00404800464000423c00223c00203c002e38004034001e3400302c00262c001a2c00422400401c00741000ad5700952700952300951f006aea0068da0066cb00488f00488b00488700488300103a000a2e00ab5000a94c00a54400a53c00a33c00a13c00a33800a33400a33000a324009f2400952400932000a118009f18009518009d14009b1000a10c009f0c009d0c009b0c00990c00910c008d0c008b0c00890c009f08009308009108008708008f04009f00008700008afc0088f80090f40086f40092f00090f00086f00084f00082ec00a2e8009ee8008ce8008ae80086e8008ce4008ae40088e40086e40074e400a2e00086e00080e0007ae00074e00086dc007edc007cdc007adc0072dc0070dc0076d80086c40072c40064c40062c00086bc0086b80086b4005eb4005cb40058ac0086a8007aa8006ea80086a4007aa4006ea40062a40054a40052a000849c00789c005e9c005a9c00549c00529c005898005698005894005694004c9400588c00568c004c8c004a8c004a88004688007884006e84005284004e84004c84004a8400468400448400468000428000587c005678004678003e78005670004670003e7000466c00446c003c6c00386c004468003668004464003464004660004260004060003c60003a6000386000366000326000585c00565c004a5c00465c00385c00365c004458003658002e58003654003454002e54002c5400a45000a250009e50004250003250002e50002c5000a24c00404c003c4c00384c00304c002e4c00284c005848005648002e4800284800264800464400384400364400464000444000364000224000423c00303c00223c00203c004638003838002e3800223800a234004034002634001e3400243000302c00262c00222c00202c001e2c001c2c001a2c009828008628007a2800782800282800a22400922400422400282400142400a21c009e1c009c1c009a1c00981c00921c00901c00401c00281c00261c001a1c00121c00101c009e18008418002818001418000e18008610007410007210000e10000c1000ac0c00100c009208008608007408007208006a0800660800540800a20400a004009e04009c04009a04009804009404009204009004008c04008a04008804008604008404007a04007804001604001204000e04000c04000a04000804006800004800 1 14 36 1 8 36 (.R 14 0x9084007884004464005860003654005650004a5000584c004c4c00584800282400901c002a04001004 8 1 2 14 1 5 (.R 83 0x9d14009b1000a30c00990c004c50002828009c1c009a1c00981c004210002810002610001a10000e10002a043a0f45380f4514910d510f0d430e85040e852658512642512c3251430e51040e51430e4d040e4d040e35140e294e861d4d861d4c861d3a861d39861d04861d387a1d377a1d0a7a1d154605233805232205008684004c8400586400465400905000865000785000585000864c00861c007a1c003804002204262685262485430e852c30652c28652336552c56512656512c4a512544514842513c42512232512c2451480e51430e513c0e5126584d430e4d26584914122943901d42901d3d901d3c901d1c1c05111c05001c04 21 1 15 20 1 15 (.R 68 0x86f000a2e800a2e0008650007450007250006e5000782800721c006e1c004c08007804004c0427032927032502032521a30d13a30d2703094328f10128f15186e9510ee95186e14374e10228990128993908853708853a0e513a08513908513708514302513a02513902513702513102512e025127025102025139084d3908353c28291402293a861d39861d3a081d39081d37081d210e110a98052e86052786053172050272050072c4007410007208008ae80086e8008ae40088e40086e40086b800869c009804002804 38 1 20 39 1 23 (.R 0 0x0 38 2 20 39 2 23 (.L 118 0x498425490e2549841d49781d0084240093080092f0494f09494ef100929c49949d49049d00949c0092084a529d4902090228050094a40062a4005a9c006280005a800028044a54a53126812d2681311a812d864d31724d2d424d311a4d3172351442050086b40094a800849c005a8400864c00724c005a4c0072340042042787094912f1434eb54a02a94a4ea54a029d49029d42029d2d5c852d4e852d28852d5c512d4e4d43424d39424d31424d27424d27164d394235314235278605210e0500425000424c00423400421c00869c008684007284006e84006284005c84004e84005c50004e2c00782400781c0028080054040914f121a2e513a2e50da2e55174e521a2dd5170dd4a02a543789d4a029d49029d42029d3c029d4328853928853728853128852e2885272885390e85370e852e8651278651317251027251390e4d390e3527022d3c02293c02253c021d1474093c4e052a4e05294e05004e08004e04 9 73)))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R8_pos3 : ckA 12 1025 2 9 7 31 0x79316931b940a9409840794069409540b4309430843074306430543084207420642054209320832073206320532019301520093005200832083304220423 [] [(1, 29, 18), (30, 1, 18)] [] (.LM 59 0x262813282913122900282800262414162913242500282c002424142a2d121025002a2c00242015202d15182d141e29131c25122221121a21002a30002e5400305c003263003464003668002a4000283c00203c002638001e38002434001c34002220001a2000181c00101800386f002c57002c53002c4f002c4b002c47000a1e00081a002a5000284c00264800244400202c00182c001e28001628001c24001424001220000a0c003808000804002c00 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R8_pos1 : ckA 13 2177 2 10 7 34 0x7a316a31ca40ba40a9408a406a40a540c430a430943064305430a420942084205420a32093208320632053201a301530152005400a300530043005200932093304220423 [] [(1, 32, 18), (33, 1, 18)] [(7, 1, 2, 11, 1, 5), (14, 1, 15, 13, 1, 15)] (.R 68 0x303c003030002c30004018002c18000e0418263d18203d182a31162a31162231182031162a191610192002190d4005074005070c0500282c003050003040003460003668002c20002a18001018000c0400386f00141b003a7000304c002e4800182800224e00224a003c74002c44002840002a3000223000202c001824003e7b00326300325f00325b003257000e2e00082600305c002e58003054002c5400263c00203c002438004034001e34002030001a3000401c001818000e18000e0c003e08004004000804003200 7 1 2 11 1 5 (.R 32 0x1c040e2405002404121e05121a05002434001e04122e350f2805140c05002e34002818122e3d172c35171e35141819140a19002e3c00283c002c3400283000281417303d14303d161835143031160c15140215141605000a04000c14001604 14 1 15 13 1 15 (.LM 7 0x2c18002c14160219160215002c04161a05001a04 6))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R8_pos2 : ckA 13 2113 2 10 7 59 0xca31ba31a9318a317a316a31c5216521542153214321143113210431ca40ba40a9408a406a40a540c430b430a4309430843064305430b420a42094208420742064205420a320932083207320632053204320194015401a301930153014301520094005400a3009300530043005200932093304220423 [] [(1, 54, 18), (55, 1, 18)] [(8, 1, 2, 15, 1, 5)] (.R 337 0x64bc006490006478006474004a60003a6000485c00484c00424c004848006a18002e04002804001e04001004000e041800c91700c93262bd3260bd320095324e912e30910b26913814913200910e1e7d324e792e3079324e75273c752e3075383a71243a652548611d4861253c611f1e6138066125485d23485d243a5d1e3a5d24305d2338592236551c345121265124404d23404d21404d21324d1e324d1c324d24304d2440492430492026491f3c3d243a391c3a392e1e391e1e391e322d243a290f10193502191702190f02190f7205087205177005077005396c05386c05356c05176c05146c050f6c05086c05076c05080c05070c0532600117300100702800222b003a44003c3c003a38003c2c003a28004878007074004874004860005c90004e90004e780062bc00509c006a18001218001204000c04000a04006edb006ed70052a3002027001a1b0018170070dc0070d80064c40064c00054a4004a78003e78004874003c74004670003c70003a7000446c003c4800324000263400243000322c00262c00261800241400300000327e00327a00327600327200326e0072e00072d80066c80064c00062c00062bc0060bc0056a8004e9000488c004688004684004880004680004280004e78004a7800487400467000446c003868004864004264004064003c64003864003464004860003c60003a6000386000404c00324c004048005c3c00303c00203400322c00262c001a2c0048280074e70068cf005abe0058af004c97004c93004c8f004c8b004c87004c8300103e00082e0072e00070dc0072d80070d8006cd40066c80064c40064c00062c00062bc0060bc0070b8005eb80056a80054a400649c00509c005c90004e90004a9000488c004688004684004880004680004280005c7c004a7c005c78004e78004a78004878003e78007074005c74004874003c74007070004670004470003c70003a7000446c003868004864004264004064003c64003a64003864003464007060005c60004860003e60003c60003a6000386000705c006c5c00465c003c5c003a5c00385c00305c004458003858002e58006c54003654002c54006c50004250003850003450002e5000404c003c4c00384c00324c00304c002e4c00284c003c48003048002648003a4400324000723c006c3c005c3c003c3c00303c007038005c38003a38003838003038002e38001e3800263400203400243000322c00262c001a2c007028004828003a28003824007220006c20001e2000701c006c1c002e1c006a18002e18002618001e18001218001018000e18002414000c14000c1000740c00700c00300c00140c00100c000e0c005808006c04006804001604001204000c04000a04000804006000005a00004c00004a00004800 8 1 2 15 1 5 (.L 135 0x3638051c1205006c700038241c70d9383c71383071362a711c44551c0c251c02250070780070600044540038180038041e5ce1185ce13848612e1c61222c552e3e392e3c392e3a391c2e191c26191c02191c2e051c2805007090005c7c005c78005c7400445800385000384c005c38003e38002e18002e04245ce11f64b91e64b91d64b90e64b92246591c46511c464d1f4a39323c39323a39252e39173c19173c051e16051e0c05005c9000647c006478006474004a5c00465800465000464c003a38003c2c003c182464b932307d2e307d323079322e79381c79323075322e75381c711c465d253c5d232e59234251232e51232e4d253c391f3c391d3c391c3c391e482d24322d1e26191e1e191e0a191708191e24150064b8007078004864006460003e6000645c00465c003c5c004250003c4c003c48003c3800482c001e18003c14002e10325eb9382e910b2679381c79242665324a611f4a6132486132485d25485d23485d1e485d2126511e484d1e48491e4839242e3924262d0f02191e02151702111e1e05170e05000a04000c14001e04 1 54)) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R8_pos0 : ckA 14 4417 2 11 7 35 0x8b317b316b31db40cb40ba409b406b40b540d430b430a43064305430b420a42094205420b320a3209320632053201b301530152005400b300530043005200a320a3304220423 [] [(1, 33, 18), (34, 1, 18)] [(7, 1, 2, 11, 1, 5), (14, 1, 15, 13, 1, 15)] (.R 71 0x303c003030002c30004018002c18001a04000e0418263d18203d182a31162a31162231182031162a191610192002192042050d4205074205070c0500282c003050003040003460003668002c20002a18001018000c0400386f00141b003a7000304c002e4800182800224e00224a003c74002c44002840002a3000223000202c001824003e7b00326300325f00325b003257000e2e00082600428000305c002e58003054002c5400263c00203c002438004234001e34002030001a3000421c001818000e18000e0c003e08004204000804003200 7 1 2 11 1 5 (.R 32 0x1c040e2405002404121e05121a05002434001e04122e350f2805140c05002e34002818122e3d172c35171e35141819140a19002e3c00283c002c3400283000281417303d14303d161835143031160c15140215141605000a04000c14001604 14 1 15 13 1 15 (.LM 7 0x2c18002c14160219160215002c04161a05001a04 6))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R9_pos3 : ckA 12 1025 2 9 7 15 0xb940a9409840983079307830693068309530943093201930093008320833 [] [(7, 0, 20), (0, 9, 23)] [(8, 0, 20, 10, 0, 23)] (.R 18 0xe210a1201001828001a30001628001420001018000c14000a1000080c001c3700040e00182c00142400101c000404001c00001200 8 0 20 10 0 23 (.L 8 0xb12010016240016000b00250b18010018000c1401001400 0 11)) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R9_pos1 : ckA 13 2177 2 10 7 16 0xca40ba40a940a9308a30893079306a306930a530a430a3201a300a3009320933 [] [(7, 0, 20), (0, 9, 23)] [(8, 0, 20, 11, 0, 26)] (.R 19 0xe210a1201001a2c00182c00102e001c34001018000c14000a1000080c001e3b00040e001a3000162800142400101c000404001e00001200 8 0 20 11 0 26 (.L 10 0xc12010018240018000c00250c1a01001a000d16010016000b1401001400 0 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R9_pos2 : ckA 13 2113 2 10 7 16 0xca40ba40a940a9308a30893079306a306930a530a430a3201a300a3009320933 [] [(9, 0, 23), (0, 10, 26)] [(8, 0, 20, 11, 0, 26)] (.R 21 0xe2100121d0b1401001a2c00182c00102e001c34001018000c14000a1000080c001e3b00040e001a3000162800121c00101c000404001e00001400001200 8 0 20 11 0 26 (.L 8 0xc14010018280018000c00290c1a01001a000d1601001600 0 12)) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R9_pos0 : ckA 14 4417 2 11 7 17 0xdb40cb40ba40ba309b309a308a307a306b306a30b530b430b3201b300b300a320a33 [] [(9, 0, 23), (0, 10, 26)] [(8, 0, 20, 12, 0, 29)] (.R 22 0xe2100121d0b1401001c30001a30001032001e38001018000c14000a1000080c00203f00040e001c3400182c00162800121c00101c000404002000001400001200 8 0 20 12 0 29 (.L 10 0xd1401001a28001a000d00290d1c01001c000e18010018000c1601001600 0 13)) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R10_pos3 : ckA 12 65 2 9 7 14 0xb940a940b830a8309830793069309530943093201930093008320833 [] [(0, 10, 0), (11, 0, 0)] [] (.L 19 0xd18290d1629001a2c0018280d002d0c1229001628001824001424001220000e22000e18000c14000a1000080c00040e001a30000404001a00 10 13) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R10_pos1 : ckA 13 2113 2 9 7 15 0xc940b940a940b830a8309830793069309530943093201930093008320833 [] [(0, 10, 0), (11, 0, 0)] [] (.L 21 0xd18290d1629001a2c0018280d002d0c1229001628001824001424001220000e22001a30000e18000c14000a1000080c001c3700040e000404001c00001a00 10 13) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R10_pos2 : ckA 13 1089 2 9 7 15 0xc940c930a930c830b8309830793069309530943093201930093008320833 [] [(0, 10, 0), (11, 0, 0)] [] (.L 25 0xa1c010a1a01001c28001a280e16290d0029001c2c0014000e002d0a1601001a0000183600122a001824001220000e22000e18000c14000a1000080c00040e001628000404001c00001600 0 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R10_pos0 : ckA 14 5185 2 9 7 46 0xd940a94098407940694068409540d930a930c830b830a830983079307830693068309530d430943054309520852065209420842054209320532019401840154019301530152014201320094005400930053005200832083304220423 [] [(2, 35, 0), (36, 2, 0)] [(2, 32, 23, 2, 30, 20), (2, 31, 23, 2, 29, 20), (1, 13, 30, 1, 6, 30), (3, 44, 12, 3, 45, 12), (6, 1, 2, 13, 1, 5)] (.R 376 0x4e4c003844003044002e4400202c001e2c001a2c003828003028004e2400160c004008003e0809229d27224d1c4e45184e45174e451c4e2d184e2d10342d0f342d0d342d1a262d1c4e29184e290b340d2056091f560900505c00344c004e44004e2c00342c004e28004e2400120c005608003e08003a080b229d0a229d09229d28525d294e5d284e5d27224d1a224d2734450b1e410b343d1a222d09240d2c44092b42092942092842092742092042091f42091e42091d420900588800508400525c00505c004e5c002e5000284800384400344400382c0058240024240022240044080042080240ad0238a502349d2c42892858852956852856852756850242812b407d275279024279294e710242710b22710242690b2269294e6129305d29285d27285d294e51293451273451272a5129245127245127344d1a284d27224d1434490916492734451a32451726451c24451a24451a283d1a243512222d101c2d0f1c2d1116292c42252734251234251232251116251a240d2248092148092048091e48091c48091a4809224609080e05060a05004e20002020001e0c00100c001004002023002a4000284000283c00303400302c00386000345c00345400345000384800344800344000343400340c004e70004e68004e60004e54004e4c004e2000529c00427c00427400527000526000101c000e14004c08004208000e04000a040054a7004a9a001c1f0018170056a80056a40056a000569c004888004688005884005084004a8400488400448400568000488000428000345c00305c003450002a5000304400284000263800223000262c00222c003c82002c62002c5e0026560026520058ac00589c005270003c70005268004e6800386800346400526000345c004e5400305400345000344c00324c002e4c002c4c003848003448003248002a4800284800324400264400343c002038001e38002434001c3000262c00222c00182c005824003424003224005ab300366b003667000c3600082e0058ac0056a80056a40058a00056a00052a000589c00569c00529c00509c005a98005888004888004688005684005284005084004e84004a8400488400448400568000488000428000427c00407c005278004e78004878004278005074004274005270004e70004870004270003c70005268004e68004868004268003868003464005260004e6000386000505c004e5c00345c00305c004e54003454003054003450002e50002a5000344c00324c002e4c002c4c00284c005248004e48003848003448003248002a48002848003244003044002e44002644002444003440002a4000284000343c00283c00203c002638002038001e38003434003034002434002034002230001c3000262c00222c00202c001e2c001c2c001a2c00182c005228004e28001628005824004e24004224003424003224001624004e2000202000101c000e14000c14004e0c00340c00240c001e0c00160c00120c00100c000c0c005a08005808005608005208005008004e08004c08004808004608001604000e04000a04000804003600 2 32 23 2 30 20 (.R 0 0x0 2 31 23 2 29 20 (.R 26 0x312b10b22a50a22a52c129d0a16710a1661294e45293845292e45272645022645294e2d27262d1c222d18222d031625094e0d0b1e0d134e09293c09273c09283a091016050d1605003c08003a08 1 13 30 1 6 30 (.R 10 0x589c00522c00382c00522800382800580c005208005008002208000c04 3 44 12 3 45 12 (.R 0 0x0 6 1 2 13 1 5 (.LM 37 0x1008084e09080609080209004e08000608001004000404034c09272e0902300508200518160500302c004c0c003008002e0800300400200418382d1c142d18142d1c5229185229183829265a0d275809185209175009182209172209025205181a05101a05291605005a0c001a04 2)))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R11_pos3 : ckA 12 1025 2 9 7 31 0x78316831b940a9409840794069409540b4309430843074306430543084207420642054209320832073206320532019301520093005200832083304220423 [] [(29, 1, 36), (1, 30, 36)] [] (.LM 59 0x262813282913122900282800262414162913242500282c002424142a2d121025002a2c00242015202d15182d141e29131c25122221121a21002a30002e5400305c003263003464003668002a4000283c00203c002638001e38002434001c34002220001a2000181c00101800386f002c57002c53002c4f002c4b002c47000a1e00081a002a5000284c00264800244400202c00182c001e28001628001c24001424001220000a0c003808000804002c00 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R11_pos1 : ckA 13 2177 2 10 7 59 0xca31ba31a9318a3179316a316931a5319531b431a43194315431c521b521a521952175216521b42194218421642154216321532143211a41194114310a4105410431ca40ba40a9408a406a40a540c430b430a4305430a42094205420a320932053201a30153015200a30053005200932093304220423 [] [(52, 1, 39), (1, 54, 39)] [(1, 9, 33, 1, 6, 33), (6, 1, 2, 9, 1, 5), (1, 36, 39, 1, 37, 39)] (.R 327 0xf44910f3a910f3a892b587d2b027d24223d22223d0f0e05090e0500587c004844004444003a3c001e1c00121c003e041150911150892c4e7d0f467523183d23163d0f221d09221d111a1d1f4e05004e7c00629c00504400223400463000462c001e2c00221c006204004e041146a107143d11143523243123223123222d0f222d0f222911141d316005276005275e05275a05005a9c00587c00467400464400463c00243000222c002228006604006404006204006004005e04003e041e4ccd2760bd2760b53002b51f02b13356a93302a91136a13356993254950c008d0b008d01607d2b4c7923427524407523407528466d2300492328451b284507144524004523004523283d111c35122231121e31111c2d0f1c2d11182d1120290f1a291118291118250f1a1d3368053268053168053068052f68053058052f5605255405245205060a052440012340010b1801001e24001e1c00609c00607c00223c0022380022300022240066c00066bc00284400283c006acc004274002a50000a04006ed7002c570010170070dc0062c00066bc0060bc0060b0005eac00609c005e9c005698005494004888004684004880004680002e5800243c002238001e38001420001a1c00141c006204006004005e04004a04004804001800005cc6005cc2005cbe00469a004696001a3e001a3a0072e00058ac0056a800529000509000508c00488c005088004484005c8000488000468000428000607c004e7c00427400407400305c00284400224000283c00243c002238002234002034001e34002230001e30002028001a28001824001a1c00141c00101c0074e7005ab3005aaf005aab005aa7005aa300387e00347600326300264b002647002643000c2600081e0072e00070dc006acc0068cc0068c80068c40068c00066c00062c00068bc0066bc0064bc0060bc0060b00066ac005eac0058ac0066a80064a80056a800629c00609c005e9c005a9c00589c005698006094005e9400549400529000509000508c00488c00508800488800468400448400488000468000428000607c00567c004e7c005e78005478004c78003e7800447400427400407400466c00305c002e58004650003650002a50004444002844002444002240003a3c00283c00243c00223c002238001e38002234002034001e34001c34002230001e30001e2c001c2c00182c002028001e28001a28001828002224001e24001824001420001a1c00141c00121c00101c000c1400740c000c0c003808003208006804006604006404006204006004005e04005a04005804005604005404005204004e04004a04004804000e04000a04000804004000003400002600002400002200 1 9 33 1 6 33 (.R 3 0x567c00483c000c04 6 1 2 9 1 5 (.R 6 0x56780048042b3e79241e050f1205001204 1 36 39 1 37 39 (.L 20 0x3354790066a8006678334aa9335e790066bc006694005e942f64953360950066940064940060940054783302953202953002952f02952a5679004a04 30 51)))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R11_pos2 : ckA 13 2113 2 10 7 52 0xca31ba31a9318a3189317931c521952165215421532143211431132105410431ca40ba40a9408a406a40a540c430b430a430943084305430b420a4209420842074205420a3209320832053201a40194015401a301930153015200a30053005200932093304220423 [] [(46, 1, 39), (1, 47, 39)] [(1, 10, 33, 1, 6, 33), (6, 1, 2, 10, 1, 5)] (.R 428 0x1a4cbd1754ad1654ad1554ad1454ad0954ad1752ad0952ad1752a90952a92f1e692f1e651b343d19343d15343d2e023d1738252a2c25292c252a2a25292a252922251c20250f34051a1805160e050d0e050c0e050a0e05004c6800545c00525c00545800525800545400525400545000524400384000343c002a24002c1c001a1c00181c00141c1952ad1754a51654a51554a51154a51a54992b225d2a225d2936592b22592a22592b20592a20592934552b22552a22552b20552a20552b22512a22512b1e512a1e512b36411c2c411a203d1c2c25172c25152c25142c2516361d0d361d0c361d0a361d1b241d1b0e0500549800566c00526c005268005664005264003648005644005444002e44005640005440003440002c4000563c00543c002c2400361c2e58ad1b54ad1954ad1154ad1054ad0f54ad0f20a91b54a51a54a51954a51154a52a4e99071c592b2a512a2a511b1c492a38452938451738452a36452a36411c36411a36411636411636390718350736311636251b20251b1c1d005cb0005cac00549c00546c005468005464005658005458005654005454003844002a44003640003638195cbd0f60b92e02b11b4aad194aad164aad154aad144aad2e02ad1100a91000a90f00a92a529d2a509d2b54952a00712a3c6d253c6d071c6d2a006d2a3c691e36692f28692622692a00692600692a3c65253c651e36652e26652a006509145d2a3c59253c592a3c55253c551a36551e2c552a3c51253c511e2c511b2a491c36451a36451536451c2c451a20451714451c36411a36411b2a41162a411b22411a283d15283d1b223d1b30391624391b22391a36311b2a31172c291b22291b2a25142a2516142511142516241d0d161d0c161d060a052a50011022010f2201002c34002a34002a30002c28002a24002c1c003658003654003644003634003628003c6c003c580060b800529c003e78005244000a0400407f0010170062c00054a40054a0004280003858002e58003654002c54003450002c50002a5000324c002a34001c2000241c001c1c00220000245e00245a00245600245200244e0064c40058ac0056a80056a40054a00052a000529c00509c004484003c6c003668003664003464003660003c5800385800365400345000324c003648003048002c48003644003444002c44002a44002844003038002438003630001a2c00182c00222800162000241c001c1c00101c0066cb005ab3005aaf00489e00468b003a73003a6f003a6b003a67003a63000c2a00081e0064c40062c00060b8005eb8005cb00058ac0056a80056a40054a40054a00052a000529c00509c005e98004e98005494004484004280005478004a78003e7800527000526c003c6c00386c005268004c68003668005e6400526400366400346400366000385c003c58003858003658002e58003654003454002c54005e50003450003250002c50002a50005c4c00324c003648003048002c48002a48004c44003644003444002e44002c44002a44002844003440002c40002a4000224000603c005e3c005c3c00323c002a3c00283c00223c00203c003038002c38002438002238003634002c34002a34003630003430002a30001a30001a2c00182c003628002c28002228001a28002a24002824002224002024001424001c2000162000241c001c1c001a1c00181c00161c00141c00101c000c1400660c000c0c004608005c04005a04005804005604000e04000a04000804005000004c00004800003a00003800003600003400003200 1 10 33 1 6 33 (.R 10 0x5e6800565c00565800565400565000323c002a3c005624002e24000c04 6 1 2 10 1 5 (.LM 22 0x5c3c2e323d2e023d0f36051b2c051b1a05005c6400363c002c04001a04195eb91956b92f34652b28652b12511b2a3d2b2e252b2c252b2a251614050d1405001404 15))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R11_pos0 : ckA 14 4417 2 11 7 67 0x7a416a41a541db31cb31ba319b318a317a316b316a31b531a531c431b431a4315431d521c521b521a5216521c421a4219421642154216321532143211b411a41153114310b41054105310431db40cb40ba409b406b40b540d430c430b4305430d420b420a4205420b320a320532015401b301530152005400b30053005200a320a3304220423 [] [(58, 1, 42), (1, 59, 42)] [(0, 32, 15, 0, 36, 15), (1, 10, 36, 1, 6, 36), (6, 1, 2, 10, 1, 5), (1, 41, 42, 1, 42, 42)] (.R 322 0x2356dd2c68cd2c68c53402c52402c1375eb93702b9143eb5375ead365ca90e00a10d00a10168912f568d245085284c85294a85284a852d507d280055282e511f2e51081851290051280051282e4514203d152839152239142035112035141c35142631111e31141c31141c29111e210018213a0221380221370221370a1d08081d427405387405377405367405357405347405337405346005335e052a5c05420e05060a052c5001294a01284a01203c010c26010724010d1c010c1c010022280022200068b0006890002844002840002838002828006ed0006ecc004078002e50002e44003c0000447b0072dc004c88004c8400305c00841c006e1c006e14000e14000e04000a040078e700326300161f001217007af0006ad0006ecc0068cc0068c00066bc0068b00066b0005eac005ca800529c005098005294005094005090003464002a44002840002240001e2c001824001e20001820006a04006804006604005404005204002400001c000064d60064d20064ce0050ae0050aa001e4a001e46001e42007cf40060bc005eb8005aa4005aa00058a00052a0005a9c004e98006494005294005094004c94006890005890004c84004a84003668002e5000284c002e44002a4400284000283c00263c00223c002838002238002630001e30001c28001624001e20001820001220007efb0062c30062bf0062bb0062b7004092003a8600386f002c57002c53002c4f000c2a000822008300007cf4007af00084e80082e00074e00074dc0072dc0080d80074d80074d40074d0006ed0006ad00074cc006ecc006ccc0068cc0068c0006ebc0066bc0060bc006eb8006cb8005eb8006ab00068b00066b00062b00060b0005eac0068a80066a8005ca8005aa4005aa00058a00052a0005a9c00529c005098004e98005294005094004c94006890005e9000589000509000668c005c8c00568c00488c004c88004e84004c84004a8400488400507c00407800366800346400505c003e5c00305c004e50002e50002a5000284c004244002e44002a4400284400284000224000283c00263c00223c00203c002838002238002234002034001c34002630002230001e30001c30001e2c002828002228001c28001824001624007420007020006e20001e2000182000142000122000841c006e1c00241c00101c006e14000e14000c14001010000e10007e0c000c0c004008003808008404007404007004006e04006c04006a04006804006604006204006004005e04005c04005804005404005204001004000e04000a04000804008400004a00004200003c00003a00002c00002a00002800002600002400000e00 0 32 15 0 36 15 (.R 97 0x114ea51142a511429d2f60912f02912928452728451110050a1005076e014202013a0201380201070201006090005250004e50004244002220001420006e1c004804007400007000006e00000200145aa5145a9d305891115085281c45281a451128210a2821141e2137681d2458050158012c48012442013a1001381001371001071001011001005890006ab0004884005a5000283c00503800503400223400282000681c006a040058040010001450b524508524008508184514183d282a3928283928283511283511283114182134021d3568052c68052c66052c620508180100830a0083000082e00080d80062b0006090005084005050005044002a38002834002830007020007004006e04006c04006a04006804006604004804004800001800 1 10 36 1 6 36 (.R 7 0x5e90005244000c04008400007400007000000e00 6 1 2 10 1 5 (.R 11 0x5e8c0052042f488d292205111405290005018401017401017001010e01001404 1 41 42 1 42 42 (.L 20 0x375c8d006eb8006e8c3754b937668d006ecc006ea80066a8336ca93768a9006ea8006ca80068a8005c8c3702a93602a93402a93302a92e5e8d005404 35 55))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R12_pos3 : ckA 12 1025 2 9 7 31 0xb940a940984079406940954078306830b4309430843074306430543084207420642054209320832073206320532019301520093005200832083304220423 [] [(23, 1, 0), (1, 24, 0)] [] (.LM 59 0x262813282913122900282800262414162913242500282c002424142a2d121025002a2c00242015202d15182d141e29131c25122221121a21002a3000325400346400366b00386c003a70002a4000283c00203c002638001e38002434001c34002220001a2000181c001018003c77002c57002c53002c4f002c4b002c47000a1e00081a002a5000284c00264800244400202c00182c001e28001628001c24001424001220000a0c003c08000804002c00 10) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R12_pos1 : ckA 13 2177 2 10 7 52 0xca40ba40a9408a407a406a40a5407a3079306a306930a5309530c430a43094308430743064305430a52095206520a42094208420742064205420a320932083207320632053204320194015401a30153014301520094005400a300530043005200932093304220423 [] [(41, 1, 0), (1, 43, 0)] [] (.L 564 0x2f5279005e78005278295e792f2679005ea4003c4c2f56a52f02a52f564d1e4e4d2f1e4d13443d2f123d22123d2f023d2258252f56252f02252f5605005eac005888004e4c2f26ad2c24891e5a4d27464d27444d23324d2c5e492c424913343d004e88005884004664005e4c005a4c00344c005e4800584800263c2b0cbd2724892c0a892c0c852c0a852326652f544d2d464d1a464d2a444d2b244d2f0a4d2f54492b44492f0a492c0a492a0a4913463d2c5e192c0a192c5e152a5e1500568800548800464c005448004e48005e18005e142c26892b26892a24892d444d23444d23284d2a5c492a5a492f54492748492a42492742492430492f54192f5415005484004e8400486000465000444c005c48005a480054180054142b32892a0c85270c852a0a852b36652424612348512c564d22244d2d48492e42492e0a492a5c192a0a192a5c15222415005c8400566c00485000564c004848004448005824005624005c18004e18005c142e0c852b026d242a512b2a4d272a4d2b224d2d4249244249224249272a49242a492b22492c02252b02252e5019272a192e50152c5e051b1005005654004e54004854004248005644003620005018002a18005014005e04003604001e040012042f5c792f5a792e5a79274a55244a552b02552b144d2122492b14492b14451b02212f02192e02192a0219280219270219150219210c152f02152e02152a02152802152f52052e4e051b4a05154a050f4a05094a05005a9c005e78005c78005a78005278003c6c003658004a5400584c005448004244005628005e18005c18005618005418005018004e18004218005414005014005404005204005004004e04004a04003604001e04132ab12d5ca9132aa9122aa92f54a52e509d2d489d2d4a912d4a8d2d4a892d4a852e3e792f36792e36792d36792f5a6d2e5a6d2f4a6d2e4a6d2d4a6d2b4a6d014a6d2d386d2f2c6d2e2c6d2d2c6d2434611b4a592c4a552b4a552a4a55274a55244a55253655252c552434511e324d1a324d223049212249214045212e45234a3d224a3d014a3d25363d1a363d23343d22323d13323d1322291222292b02292c4a252b4a25224a252536252232252140192110192f02192e02192b02192a0219280219270219224015214015200c152a02152802152c56052a56052956052856052756052556052f54052e52052a5205285205275205255205091005001e24001204001e2700363c003624004a78004a6c004a58005aa0005a94005a70005cb4005ea8005ca0005c7c004220001220004018001018001004000c04000a040060bf0060bb001c2300181b0016170062c0005888005884005484004a78003e78004a6c00386c00486800366800343c00323c002e3800223000202c002228003224003a7e003a7a002e72002e6e002e6a0064c4005ea80058a80056a8005ca00056a00054a00052a0005e94005c94005a94005894005694005494005294005094004e94004a90004a8c00488c005888005688004a88004688005884005484004a84004884004484004480004280005c7c004a78005a70003e70004a6c004868004664003c6400366400346400486000446000326000425c00405c003a5c00305c004a58003858003658004044002e44004040004a3c002c34001c30002228001828004a240042200040180066cb004c97004c93004c8f004c8b004c87004c83000e3600082a0064c40062c0005eb8005eb4005cb4005eb0005eac0058ac005ea8005ca8005aa80058a80056a8005ca40056a40054a4005ca0005aa00056a00054a00052a0005a9c00569c00529c00509c005e94005c94005a94005894005694005494005294005094004e94004e90004a90004e8c004a8c00488c005888005688005488004e88004a88004688005884005484004e84004a84004884004484004480004280005c7c005a78005278004e78004a78003e78005a70003e7000566c004a6c003c6c00386c004868004668003668004664004464003c6400366400346400486000446000346000326000425c00405c003a5c00305c005e58005c58005a58004a58003858003658005654004e54004854003654002c54004650003450002a5000444c003c4c00344c00324c002a4c00284c004248003048002a48002648004044002e44002644002444004a3c00463c00443c00363c00343c00323c00263c002e38002c34002230001c3000202c002228001828005624004a24004424003624003224001e24004220003620001220004018002a18001018005e14005c14002614002414000c1400120c000e0c006608005604005204001404001004000c04000a04000804004c00 30 47) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R12_pos2 : ckA 13 2113 2 10 7 69 0xc521a52195216521842154219321532143211a41153114310a4105310431ca40ba40a9408a406a406940b540a5406540c930b930a9308a3089307a3079306a306930a530c430b430a430943064305430a52095206520a42094205420a3209320532043201a40194015401a3015301430152013200a40094005400a300530043005200932093304220423 [] [(38, 1, 0), (1, 40, 0)] [(0, 56, 15, 0, 59, 15), (2, 43, 0, 2, 44, 0), (3, 52, 12, 3, 53, 12), (2, 40, 26, 2, 36, 20)] (.R 409 0x2681093b7ee53f7ae53f78e52e5ed53568bd013eb92854b10154b13504b13454ad0154ad3068a92d68a93066a92c54a52e3ea1406499324e994202994002993e02992c56852d5c813454812e407d31386d31306d2e306d315c613140612e40612e3261312c612e2c612c54592b54592b42592c40592b40592a4059214059184059014059213259203055202c552e4051203a511b2e51202c5128023134542d2e402d14182d2e40252940252840251640252030252e14251606252030212e4019203a191e3a191e10192e02192802192002192b420d21320d202c0d191e0d3e86054084052c50052b50052a50052950052650052050050b5005324e052e4c05274c05244c05204c051f4c050a1005091005386e01005c2800140c00120c00140400120400242b00222700324800304800304400323c00302400320c00406c00406400406000405800402800400c0070dc005c80005c64005c28006e000074df007ae8007ae40062b8007cb00054a000649c006270003c20001420001220003a18001018005808005408001004000c04000a040064c70054b2002023001c1b001a170085000086f8007ef4007ef0007eec0066c80066c00058ac0068a80060a8005aa80058a80056a80054a400649c007c9800406c00386c004264004060003260003048002e40002838002634002830002818007c08008004007c04002c00007f020078fa004aa6004a9e00347200346e002e66002e620082fc007ef0007af0007ae40078e40068cc0068bc0068b8004a8c006280005c80005a80005480005280005080004c8000468000407c004074003c7400627000406c005c64004264003864004060003a5c00365c00345c004058003258003058003a50002e50003a4c002c3c002038002830001c3000682c00402c004024004020003c20003a1800890f00890b0089070070ee006ce6006ad300448700448300447f00447b004477000e3e0008320085000082fc0086f80084f8007ef4007ef0007af0007eec007ae8007ae40078e40076e40070dc006ad00068cc0080c80066c80068c00066c00062c0006abc0068bc006ab80068b80062b80060b8005eb8006ab40068b4005cb4007cb0006ab00068ac0058ac0066a80060a8005aa80058a80056a80064a40058a40054a4005ca00058a00056a00054a00052a000649c007c98005c98005098004e98006090004c90004a8c005884005684006280005c80005a80005880005680005480005280005080004c8000468000428000507c004c7c00407c005a78004074003c7400627000606c005c6c00406c00386c005c64004264004064003864004060003660003260003a5c00365c00345c006258005c58004058003258003058003054002c54003a50003650002e50002c50003248003048003044002e4000323c002c3c002838002038002634002830001c3000682c005c2c00542c00502c00402c00182c005c28004028005024004024003024002c24001424004020003c20003020001420001220003a18002818001018006a14002814005c0c00400c00320c002c0c001e0c00160c00140c00120c000e0c007c08007608007008006a08006808006008005c08005a08005808000a08008804008604008404008004007c04005004004c04001804001604001004000c04000a04000804000604007200006e00006c00004400004200000400 0 56 15 0 59 15 (.R 51 0x2684f93b7ee53b00e50b288130626d315c6d305c6d2c42592e40512818512e0c512e022d20022d2002212d3c192e02192002192b2c0d0b020d2b6809324c052e40050a4005094005034005164201007ee40068ac0060a8005aa800849800626c00606c005c6c00366000565800425800305800405400405000503000682c00282c005018003c18005804005604004c04004004001604007600 2 43 0 2 44 0 (.R 85 0x68b80058a000688000581800581400680c005008000c08006a040058040004000158d50316d13416b92c02a1355a81345a81341681024059022a59024055205c2d2c52252c02191b28152c02150b5c0d2c560d2c520d29120d205a092802090602092c7c05027c05027601006ab0005ca0005a80003650005c2c00522400502400541800580c00560c007c040076002828b90b28b93504b12e02a12d0c811b5c512e022d2c02252902252802252a5a192010192c020d2b020d0b020d2a58092964053e4c052e12052012051612053b72010076e4007c9800606c005c5000505000402c004020005a1800401800160c005808006404001404001204000604 3 52 12 3 53 12 (.R 60 0x6ab8006a80005408005008002c080014083514b90214b9351481350a6d0a6a091658092a0c09280c091b0a091606090a0609005858006a28006a14001408000c08000a080006083502b93502812c06593502293558150658090558090358092e02092402091602090a0209030209006a2800581800581400580c006a040004043540b93568812c12593506292c50252c02193502152c02152c6a0d2e6809280209060209050209160009355805025805006a0c 2 40 26 2 36 20 (.LM 18 0x36081b6a091b60091b5c09006a6c006008005c08355c6d35306d355c613540613504613054092e5009304809182c092e1409004808 2))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_R12_pos0 : ckA 14 4417 2 11 7 101 0xdb31cb31ba319b319a316b316a31b531b431a4315431d521b521a5216521a421942164215421a3216321532143211b411a411a311531143113210b410a410a31053104316ba05ba0db40cb40da40ca40ba409b408b406b406a40b540a5406540da30ca30ba309b309a308b308a307b307a306b306a30b530a5306530d430c430b430a43064305430b520a5206520b420a420942064205420b320a32093206320532043201b401a4015401b3015301430152013200b400a4005400b300530043005200a320a3304220423 [] [(44, 1, 0), (1, 46, 0)] [(0, 71, 15, 0, 77, 15), (2, 51, 0, 2, 52, 0), (22, 1, 15, 21, 1, 15), (1, 83, 42, 1, 84, 42), (3, 63, 12, 3, 64, 12), (1, 96, 42, 1, 94, 42), (97, 1, 18, 95, 1, 18), (43, 2, 20, 49, 2, 29), (42, 2, 20, 46, 2, 26), (42, 2, 20, 48, 2, 29)] (.R 758 0x15bf6d06bb6d3ba95d2aa14d2c652d22652d01652d4da525529f25529d252c65152265150165155b78ed5578e94c78e94678e93e78e95476e90146dd2c64d12264d10164d14004d13f64cd0164cd3d7ec9357ec93464bd5e02b94202b94102b94274b54174b53b74b55164b54b64b54564b53464b53a5ab15702b15502b15402b15102b1396ea5356ea53f64a55372a13952a13746a1346695526e91356e913f649148309162129152009137488d61368d62128d37488939407d39387d37387d396e71394871374871373a71393071373071366e6d37486d36466d373a6d24386d233669346461336461334a613448613348613248612548611c4861253a6128485d23485d24385d24305d2846592336591f34551b34552228553748512442512242512232512430511528313002312e02312a02313f642d37482d14182d3748252f48252348252438253714252438212336213748192442192342192242192210193a02193802193702192e02192c02192a0219290219280219240219230219224215210c152c0215334a0d253a0d24300d1d1e0d5bb8095bb00555b00551b00554ae054b5c05455c05345c05335c05325c05305c052f5c052d5c052c5c052a5c05295c05285c05245c050b5c053a5a053858053758052d58052a5805295805285805245805235805091005529c01478801006e2800c42400120c00120400242b002227003a48003848003844003a3c003824003a0c00487c00487400487000486000480c00b80800bb7000bb6c008f10006ea4009090006e90006e74006e2800880000951300bf7400bf6c009f28009f240076e80072dc00a2d00096d0008ad00064c00064b80074b40064b000a0a80064a80072a400648800728000442000122000bc1800ba1800421800101800bc14006808006408001004000c04000a0400c37f0076eb0076e70064d2002023001c1b001a1700c58400bf6c00bb6c00b96c00b76000b15400af5000b14400a74000a53c00a53800a53400a93000a91800a8f800a8f400a8f00078ec0078e800a2cc0096cc008acc0068cc00a2c80096c8008ac8007ec8006ac80068c80066c80078c40064c40078bc0076bc0064bc0084b40082b40076b40074b4005cb400a2b000a288006288005e88005e8400487c00407c004a74004870003a7000466c003a6c00b65400384800324000283800263400283000b61800281800b60800aa0800b60400aa0400a80400a60400a20400300000b57200b56e00a55600a552009d460056c60056be0056b6003c82003c7e00327600327200326e00c78800ad4c00ad4800a74800a13c00b53800a538009f38009f24009d24007ef4007ef0007edc0072a40064a4005ca40058a40056a4007290006e90006a90006490005e90005c9000589000529000509000488c00a288009688008a88006888006488006288005e88004888004688005e8400488400468400448400728000487c006e74004a7400407400487000486c00466c004668003e68003668004464004264003c64003464004860003a6000386000425000325000424c00303c002038002830001c30007e2c00482c00482400482000462000442000421800c98f00b36300b35f00b35b008f360087260080ff004c97004c93004c8f004c8b004c87000e3e00083200c78800c58400bf7800bf7400bb7000bf6c00bb6c00b96c00b76000b75400b15400af5400af5000ad4c00ad4800a74800b14400af4400ab4400a74000a53c00a13c00a538009f3800a53400b73000af3000ab3000a93000af2c00992c009f28009f24009d24009b2400c52000932000b71800af1800a91800af14008d14008f1000bd0800af0400aef800a8f80082f800a8f4007ef400b6f000aaf000a8f00098f0008cf0007ef0007cf000b6ec00a8ec0084ec0082ec0078ec00aae800a8e80098e8008ce80084e80082e8007ce80078e80076e800a6e40072e000a4dc007edc0072dc0070dc0070d8006ed8007ed40078d4006ed400bcd000aed000a2d00096d0008ad00080d0007cd000a2cc0096cc008acc007ecc0068cc00a2c80096c8008ac80084c80082c8007ac80078c8006ac80068c80066c80078c40076c40064c40076c00064c00062c00078bc0076bc0074bc0068bc0064bc0096b8008ab80074b80068b80066b80064b80060b8005eb800a2b40096b4008ab40084b40082b40076b40074b40068b40064b4005eb4005cb400a2b00096b0008ab00070b0006eb00068b00064b0005cb0005ab00072ac00a6a800a0a80070a8006aa80064a80062a8005ca80058a80072a4006ea4006aa40064a4005ca40058a40056a4006ea0006ca0005ca00058a00054a00052a0006894006694009090007290006e90006a90006890006690006490005e90005c90005890005290005090004a9000c48c006c8c00588c00508c00488c00a288009688008a88008488006a88006888006488006288005e88005088004e88004888004688005e8400488400468400448400728000707c006e7c00507c00487c00407c006a78005078006e74004a74004874004074004870003e70003a7000c26c00486c00466c003a6c00386c004668003e68003c68003668004464004264003c64003464009060007260006e60004860003a6000386000c45c00505c00465c00385c00305c00c25800c058003658002e5800be5400bc5400b654008454006a54004454003e54003c54003654003454002e54004250003250003050002a50003a48003848003844003240003a3c00303c002838002038002634002830001c30007e2c006e2c00642c005c2c00482c00182c006e2800c42400482400462400382400142400482000462000442000382000362000122000bc1800ba1800b618004218002e1800281800101800bc14007414002a14000c1400c80c006e0c00480c003a0c00300c001e0c00160c00140c00120c000e0c00b80800b60800aa08009a08008e08008c08008a08008408008008007e08007c08007a08007808007608007208006e08006a0800680800c20400c00400be0400bc0400b60400b20400b00400ae0400aa0400a80400a60400a204008404008204005c04005804001804001604001004000c04000a04000804000604009c00009200008800008600004c00004a00004800000400 0 71 15 0 77 15 (.R 111 0x2e0d792caf552caf454da5254d01255293213d64bd622e910b2891622e8d38727d396e7d386e7d344a6128485d23485d326a552228553018552e18553748513544513818513018512e18512a1851380c51370c512a0c513802312a023137022d24022d2402212302213544193a02193802193702192c02192a0219290219280219240219230219170219220c153a02152c021533300d0b020d337e093a5805535405385405535005235005165005374805174805094805034805184a0100a524007ecc007ac8006ac80084b80082b800aeb000a8b0006ea000a49000727c00707c006e7c003e70006c6c006660004a6000386000485c004850004450006030005c30007e2c00282c007418007018005c18005818005418005218005018004418005814009604008a04006804006604006404005a04005804005404005204005004004804004604001604009a00 2 51 0 2 52 0 (.R 27 0x9b2400a52000bcd000707c00505c00465c004454007050006e50006a50006050005c5000545000482c004820006a18005218004818002e1800160c00680800a604007404004604002c04001204000604 22 1 15 21 1 15 (.R 0 0x0 1 83 42 1 84 42 (.R 88 0x7edc007ea400c490007e90005088004668006e54003654004620007e0c00520800c20400c004000400249189012d85012d810316fd3f16dd3f6aa53f6a913f1691612c8d280c89232a69024861022e6102485d3746551b4655322855246e2d230c210b6e0d34660d345e0d2f120d296a09246a09164605029a010080d0006aa4009090006a90004658004654006450006e2c005e2400641800501800461800680c00660c008a08009a0024a5210b28dd4004d15402b9350ca5350c91232e59374455234455282e55232e553028552e2855326a5137022d2f0225326a19282e19232e1924101934020d33020d0b020d4568093268092f74052d74053712054d920100a804002a04 3 63 12 3 64 12 (.R 0 0x0 1 96 42 1 94 42 (.R 31 0x283479282a793406613650551f505561460500c28c00506800505400680c23c5850252e55e02b962488d284669282a691f6e552846552844553636552334555e02195e021534800d377e09297e09247e0918000923100500800c00bc04 97 1 18 95 1 18 (.R 38 0x2b72090062a80072083178a93952090078a80052083c6aa93c64a9296e09006aa80064a8006e083528a93228a9374809006aa80054500048083528a92a7051382a512430090070540030082cbf7901bf795f02b1353ca92a5079386c55383e55186809005078006860006c54003e5400be04 43 2 20 49 2 29 (.R 2 0x262a9006208 42 2 20 46 2 26 (.R 0 0x0 42 2 20 48 2 29 (.L 449 0x5baa1900b61800aa1800b75400ab30008d3200a93000a91800b6045403315403195baa055b98055b8c05547c05547a055b76055476055b440500aa04009804008c04007c04007a040076040044045544195544054c44054644053e44053d44053b4405220c05004418004e8800509f0054a00060ab0076c03b04c10060085b04ed3b840930640900a8f80084ec0076c00064c0008408007c08007608006408025d09025cf9025ced422aed025cc93b5cc1325cc13e82b93b82b93282b90084b80082b8007688008454007654008408024509022b09425ab9415ab93b5ab93b78895b2a89422a893b2a89022a895baa555b98555b8c55028c553b78554274553b5e553a5c555b045522aa0915aa09157c09157a091578093b5e050076bc0074b8005cb400aa88009888008c88007c88007a8800788800aa54009854008c54007c54007a540078540178ed3ba8bd3b0cbd3aa8b92ea8b5552a894c2a89462a893e2a893d2a893c2a89555c554c5c55465c553e5c553d5c553c5c552f5c5500a8bc00aab800a8b8007654005c54007618009804008c04007c04007a040078042e5f552e5f512e5f31015f312e5f19015f192e5ef9015ef92e5ec9547abd5578bd5478bd4c78bd4678bd3e78bd3278bd555eb94c5eb9465eb93e5eb93d5eb93c5eb93b62892e60553b28553b62513144513b62193144194c5e05465e053e5e053d5e053c5e0500aabc0098bc008cbc007cbc007abc0078bc006288006054005e04550cbd4c0cbd460cbd3e0cbd3d0cbd3c0cbd312a893062553128552f0c05006254005e54006250006218005e182f44553128553178513178192f421900aabc00a8bc0098bc008cbc007cbc005e88005e8400aa54009854008c54007c54007a5400785400785000aa18009818008c18007c18007a18007818005e185574bd5474bd4c74bd4674bd3e74bd555abd545abd4c5abd465abd3e5abd550cbd4c0cbd460cbd3e0cbd3abcb95574b55474b54c74b54674b53e74b555a2894c9689468a893e68893d64893c64892f0c892f0a892f0c852f74553164552f64555528554c28554628553e28553d28553c28552f0a5555a2514c9651468a513e68513d64513c64515144514b445145445134445132445155a2194c9619468a192f74193e68193d64193c64195144194b44194544193444193244192f0a192f741522680900bce800aae800a8e80098e8008ce80084e8007ce800a8b40098b4008cb40084b40082b4007cb40076b400a288009688008a880068880064880074540064540074180074145e58e95558e95458e94c58e94658e94258e93e58e91558e90658e90558e955a2b54c96b5468ab55558b55458b54c58b54658b54258b54158b53e58b53b58b542bcb115bcb155aeb154aeb14caeb146aeb141aeb13eaeb13baeb155a2b14c96b1468ab1512a894b2a89452a89342a89322a893268552cbc192cbc1500a2b40096b4008ab400bcb000aeb000a2b00096b0008ab000a254009654008a5400685400a218009618008a1815694515692d15691515bcd15102b54b02b54502b515bcb14baeb145aeb15e68b15768b15102b14b02b14502b15102554b02554502555102194b021945021900af2c00af1400bcd000aed000a204009604008a0457032d5703155e02d15702d13e68b53e58b55102b54b02b54502b53e68b14264b14164b15102b14b02b14502b15168054b68054568055166054b66054566055164054b64054564050068b40068b00064b0006804006604006404340d793402b53402b13202b1342855322855326851326819336805326805340c05006854006850006818340455340451340419002a08002808000c08022855025c51025c19006008005c08 6 91))))))))))) = true := by decide +kernel
private theorem cert_L2_R2_pm1232_BASE : ckA 12 1089 2 9 7 48 0xb940a9409840794069406840954085409830793078306930683095308530b43094308430643054309520852065209420842074206420542093208320732063205320432019401840154019301830153015200930053005200832083304220423 [] [] [(1, 10, 30, 1, 6, 30), (6, 1, 2, 10, 1, 5), (17, 1, 15, 16, 1, 15), (36, 1, 20, 38, 1, 23), (35, 1, 0, 37, 1, 0)] (.R 439 0x2b20551e20552b52512b1e511f3c45173c452b4441293c41163c41223a412b523d24523d2b443d2b343d2a343d29283d2b44392b3439221e391a1e392134211a2e212124211a1e211716211a1221113c051e1805180e050d0e050c0e050a0e05004474005250003c44003c4000443c00343c004438002e2c003424002e2000242000301c001a1c00181c00141c221e75291e511e2445293a411e3a412324412124411e244122523d1a523d225239170e2d1a3025123c21171e21170e21120e21183e1d173e1d123e1d0d3e1d0c3e1d0a3e1d1f281d1f0e05005468003e50004648004248003c48003a4000523c002e3c005238003024003e1c2a56692b52692a5269071e61071e5d291e511f1e51233e49213e491e3e491d1e41293e3d183e3d173e3d293e391d1e39071835073e31183e251f24251f1e1d00528400566800546800526800345c005058002e4c003e4800484000443c003e3c003a3c003e38003a202d4c952956911024912b5289293c85071e7d293e79293e752b36692b2e69292e692b525d2b3e5d293e5d1e3e5d29305d2b265d29265d285259293e59283c592930591f2e591e2c55293e511f2e51291e51173e4d243e49233e49213e491e3e491f2e491f26491e2c45172c451f26451a2a41162a412226411d1e41293e3d1f383d1d383d1d283d1a283d18283d17283d22263d1f263d293e391f38391d38391f26391c1e391e3e311f2e311f26291f2e251a2e251814251e38211d38211d162118281d17281d121e1d0d161d0c161d060a05003034002e34002e30003028002e2400301c002e1c003e68003e60003e5c00444c003e4c003e34003e2800528800527c0052600052500056a4004e9400568800566c000a040058af001017005ab0005c9c005a98004e98004874003e68003668003e5c00305c003c58003058002e58002e3400282c001e2000281c001e1c00489a00326e00326a00286200285e00285a005cb400568800488800567c00527c00487c00467c00447c00427c003e78004874004674003e74003c74003e70003c70003a7000566c003e68005260003660003460003e5c003e58003c58003c54003454002c54003e50003a50003850003450003250003050002e50002a5000444c003e4c00304c002e4c00383c00283c003838003e30003a2c001a2c00182c00262800382000162000281c001e1c00161c00101c005ebb00407f00407b004077004073000c2a00081e005cb4005ab00056a80056a40054a40054a00052a0005a9c005a98004e98004e94004c9400569000529000548c00568800528800488800528400508400567c00527c00487c00467c00447c00427c005078004678004478004278003e78004874004674004474004274003e74003c74003e70003c70003a7000566c005468005268004268003e68003668005260003e60003660003460003e5c003c5c00345c00305c003e58003c58003058002e58003c54003454002c54003e50003a50003850003450003250003050002e50002a5000564c00524c00444c003e4c00304c002e4c004648004248003c48002e48002648002e44002c44002644002444003a40003440002c40002a4000264000244000383c00343c00303c002e3c00283c00263c00243c00203c005638005238002638002038001e38003e34003034002e34003e30003c30002e30001a30003a2c002e2c00282c001a2c00182c003e28003028002628001a28003424002e24002424001424003820002420001e2000162000122000281c001e1c001a1c00181c00161c00141c00101c000c14000c0c005e08000e04000a04000804004000 1 10 30 1 6 30 (.R 12 0x3c54005650002e44005240004440002c4000563c00483c005638004220002204000c04 6 1 2 10 1 5 (.R 40 0x4840004240002204245641243a41213a412b2a41113e051f30051f1a05004874004274005654003e44005640003004001a04232075212075241e75241c752110752b28552b20551f2e452b52412452411a52412b4441233c41223c41213c41282c411e2a412b1c4124563d2456391814050d1405001404 17 1 15 16 1 15 (.R 7 0x50400034400048040120912842411a4241002004 36 1 20 38 1 23 (.R 15 0x460401208d004640233a4100467400460401208d231e7523544123543d2a203d0054402a50412a3441004c04 35 1 0 37 1 0 (.L 17 0x2e4e05005c04004e042e4e05274a05004e94275a95005a94004e042d0295275a05005a042d4c05004c042d4a05264a05004a04 1 46)))))) = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private lemma branch_L2_R2_pm1232 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hpm : PmAt 1 2 3 2 a e (b x) (b y) (b x') (b y')) : False := by
  have hpmF : PmFor 7 a e (b x) (b y) (b x') (b y') := hpm
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k → Wc n (b p₂) true (a + 2) (e) (k + 1) →
      p₁ ≠ x → p₂ ≠ x → Zo (2 * n - 1) (d x p₁) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x) (2 * (a + 2) + 3) = true := by
      rw [Zo_rev (rev x p₂ hne2.symm) (bd x p₂ hne2.symm) (bd p₂ x hne2)]
      cases h : Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 9) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 5) (v := 10) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 5) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 5) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 5) (v := 10) (k := 2) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 6) (v := 11) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 6) (v := 11) (k := 2) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 2) (e) k₁ → Wc n (b p₂) true (a + 2) (e) k₂ →
      Zo (2 * n - 1) (d x p₁) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d x p₂) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.1, hxy.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR1_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k → Wc n (b p₂) false (a + 1) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * (e) + 3) = true → Zo (2 * n - 1) (d p₂ y) (2 * (e) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (e) + 3) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (e) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1088) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R1_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2178) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R1_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 3) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R1_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 10) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 4357) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 4) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R1_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 5) (v := 11) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 5) (v := 11) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR1 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * (e) + 3) = true → Zo (2 * n - 1) (d p₂ y) (2 * (e) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR1_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR2_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 2) (e) k → Wc n (b p₂) false (a + 2) (e) (k + 1) →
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R2_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R2_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R2_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R2_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
  have hR2 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 2) (e) k₁ → Wc n (b p₂) false (a + 2) (e) k₂ →
      Zo (2 * n - 1) (d y' p₁) (2 * (a + 1) + 3) = true → Zo (2 * n - 1) (d y' p₂) (2 * (a + 1) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 2) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R3_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R3_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R3_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R3_pos0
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
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 5) (v := 11) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 5) (v := 11) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (k) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 6) (v := 11) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 6) (v := 11) (k := 3) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 6) (v := 11) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 6) (v := 11) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR3 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := 0) (hi := a - 1) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR3_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR4_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R4_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R4_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R4_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R4_pos0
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
  have hR4 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a) (a + 1) k₁ → Wc n (b p₂) false (a) (a + 1) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 2) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a) (a + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR4_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R5_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R5_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R5_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R5_pos0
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R6_pos3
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R6_pos1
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R6_pos2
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R6_pos0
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
  have hR6 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e) k₁ → Wc n (b p₂) false (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR6_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR7_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k → Wc n (b p₂) true (a) (a + 2) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R7_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R7_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R7_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR5 (a + 4) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (a + 4) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R7_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR5 (a + 4) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (a + 4) (k) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR7 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a) (a + 2) k₁ → Wc n (b p₂) true (a) (a + 2) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a) (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR7_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR8_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k → Wc n (b p₂) true (a + 1) (e) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d y p₁) (2 * (a + 3) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 3) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ y) (2 * (a + 3) + 3) = true := by
      rw [Zo_rev (rev y p₂ hne2.symm) (bd y p₂ hne2.symm) (bd p₂ y hne2)]
      cases h : Zo (2 * n - 1) (d y p₂) (2 * (a + 3) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R8_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R8_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R8_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_y (by decide) hc4
        rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R8_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 11) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 11) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  have hR8 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e) k₁ → Wc n (b p₂) true (a + 1) (e) k₂ →
      Zo (2 * n - 1) (d y p₁) (2 * (a + 3) + 3) = true → Zo (2 * n - 1) (d y p₂) (2 * (a + 3) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR8_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR9_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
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
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R9_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_x' (by decide) hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R9_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_x' (by decide) hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R9_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_x' (by decide) hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R9_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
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
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have e_hc4 := hc_x' (by decide) hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        subst e_hc2 e_hc4; exact hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR9 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ x') (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ x') (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR9_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR10_step : ∀ k, e + 1 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ x' → p₂ ≠ x' → Zo (2 * n - 1) (d x' p₁) (0) = true → Zo (2 * n - 1) (d x' p₂) (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d p₂ x') (0) = true := by
      rw [Zo_rev (rev x' p₂ hne2.symm) (bd x' p₂ hne2.symm) (bd p₂ x' hne2)]
      cases h : Zo (2 * n - 1) (d x' p₂) (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨
                 (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 65) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R10_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, e + 2, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R10_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R10_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_x' (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
        subst e_hc1 e2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_x' (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
        subst e1 e_hc2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 14) (f := 5185) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R10_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp1
          subst e_hc1 e2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 12) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp2
          subst e1 e_hc2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR9 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 9) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR10 : ∀ k₁ k₂, e + 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d x' p₁) (0) = true → Zo (2 * n - 1) (d x' p₂) (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const_qp (lo := e + 1) (hi := n - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR10_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy'.1, hxy'.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR11_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e - 1) k → Wc n (b p₂) true (a + 1) (e - 1) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y) (2 * (n - 2) + 3) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (n - 2) + 3) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (n - 2) + 3) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R11_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R11_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR7 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R11_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 9) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 12) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 10) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R11_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 11) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 11) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 11) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR7 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
  have hR11 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true (a + 1) (e - 1) k₁ → Wc n (b p₂) true (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * (n - 2) + 3) = true → Zo (2 * n - 1) (d p₂ y) (2 * (n - 2) + 3) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full true (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (fun h => by have hk : k ∈ ({a, a + 2, e} : Finset ℕ) := (by rw [← h.2]; simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR11_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have hR12_step : ∀ k, a + 4 ≤ k → k < e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k → Wc n (b p₂) false (a + 1) (e - 1) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (0) = true → Zo (2 * n - 1) (d p₂ y) (0) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (0) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (0) <;> [rfl; exact absurd h hz2]
    rcases (show (k = a + 4 ∧ k + 1 = e - 2) ∨ (k = a + 4 ∧ k + 1 < e - 2) ∨
                 (a + 4 < k ∧ k + 1 = e - 2) ∨ (a + 4 < k ∧ k + 1 < e - 2) by omega) with
      ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩ | ⟨hkL, hkR⟩
    · have Y := lay_of (n := n) (Z := 12) (f := 1025) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R12_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2177) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_R2_pm1232_R12_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
        subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
        subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
    · have Y := lay_of (n := n) (Z := 13) (f := 2113) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 10)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R12_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 10) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 10) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact hR10 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 10) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 10) (k := 12) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR9 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 14) (f := 4417) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 11)
        (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_R12_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit (by convert w_hc1 using 1 <;> omega) hp1
          subst e1 e_hc2; rw [ps_0]; convert hz1 using 2 <;> omega
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit (by convert w_hc2 using 1 <;> omega) hp2
          subst e_hc1 e2; rw [ps_0]; convert hz2' using 2 <;> omega
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 4) (v := 11) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 4) (v := 11) (k := 1) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR0 (0) (a - 1) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_x' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 10) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_x' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 3) (v := 10) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_0] at hz; rw [ps_0]
          subst e_hc1 e_hc3; exact hR10 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 6) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR7 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 11) (k := 12) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y' (by decide) hc3
          have w_hc4 := hc_std (s := false) (u := 4) (v := 11) (k := 13) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 3) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact hR2 (e + 1) (n - 2) (by omega) (by omega) (by omega) z₂ z₄ w_hc2 w_hc4 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 3) (v := 10) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e_hc3 := hc_y (by decide) hc3
          have w_hc4 := hc_std (s := true) (u := 3) (v := 10) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 13) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR11 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := true) (u := 3) (v := 11) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have w_hc3 := hc_std (s := true) (u := 3) (v := 11) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_y (by decide) hc4
          rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 5) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR8 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 11) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 11) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR6 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 8) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 8) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR9 (a + 4) (k + 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 3) (v := 10) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_x' (by decide) hc2
          have w_hc3 := hc_std (s := false) (u := 3) (v := 10) (k := 9) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have e_hc4 := hc_x' (by decide) hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          subst e_hc2 e_hc4; exact hR9 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  have hR12 : ∀ k₁ k₂, a + 4 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ e - 2 → ∀ p₁ p₂,
      Wc n (b p₁) false (a + 1) (e - 1) k₁ → Wc n (b p₂) false (a + 1) (e - 1) k₂ →
      Zo (2 * n - 1) (d p₁ y) (0) = true → Zo (2 * n - 1) (d p₂ y) (0) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const (lo := a + 4) (hi := e - 2) bd rev anti fit
      (fun k hk1 hk2 => full false (a + 1) (e - 1) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR12_step (fun k p hk1 hk2 hp => ne_wc_pair (by omega) hp (by rw [hxy.2.2.1, hxy.2.2.2.1]; decide)) h1 h12 h2 hp1 hp2 hz
  have Yb := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  refine close Yb bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 7) hpmF
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_R2_pm1232_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y (by decide) hc1
    have w_hc2 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y (by decide) hc3
    have w_hc4 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 9) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (0) (a - 1) (by omega) (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR3 (0) (a - 1) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 3) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 3) (k := 6) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 4) (r := 2) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact rule_bwd bd rev hne34.symm hne12.symm (hR4 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₃ z₁ w_hc3 w_hc1) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 9) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 9) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 7) (r := 1) (by decide) (by decide) (by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR5 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 3) (v := 8) (k := 7) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc2 e_hc4; exact hR12 (a + 4) (e - 2) (by omega) (by omega) (by omega) z₁ z₃ w_hc1 w_hc3 hz
set_option maxHeartbeats 2400000 in
private lemma solve_H4 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (hbit : b x' (2 * e + 1) = b x' (2 * e)) (hbit2 : b x (2 * a + 3) = b x (2 * a + 2))
    (hbit3 : b y' (2 * e + 1) = b y' (2 * e)) : False := by
  have Y := lay_of (n := n) (Z := 12) (f := 1089) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, e - 2, e - 1, e, e + 1, n - 2]) rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
  have mx_lt : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b x) (2 * a + 2); have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have my_lt : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) < 4 := by have := lt_lt (b y) (2 * a + 2); have := lt_lt (b y) (2 * (a + 2) + 2); omega
  have mx'_lt : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b x') (2 * (a + 1) + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by have := lt_lt (b y') (2 * (a + 1) + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hlt_e : lt (b x') (2 * (e - 1) + 2) = 1 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega, hbit]
    cases b x' (2 * e) <;> rfl
  have hlt_a : lt (b x) (2 * a + 2) = 1 := by
    unfold lt; rw [show 2 * a + 2 + 1 = 2 * a + 3 by omega, hbit2]
    cases b x (2 * a + 2) <;> rfl
  have hlt_ye : lt (b y') (2 * (e - 1) + 2) = 1 := by
    unfold lt; rw [show 2 * (e - 1) + 2 = 2 * e by omega, hbit3]
    cases b y' (2 * e) <;> rfl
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
  have hm2_3 : lt (b x') (2 * (a + 1) + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 3 := by omega
  have hm3 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 0 ∨ lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_3_c3_02
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 4 ≠ 2 ∧ b1 (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 0 = false := by decide
      have heq8 : ei (cd 0xb8419841794178416941684195418541b5316531b431943184315431b5216521b421a421842154215321432119411531143115210941053104310521b940a94098407940694095409530b430943084305430b52095206520b4209420842074205420532043201940184015301430152014200940084005300430052004200832083304220423 3) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm3_2 : lt (b y') (2 * (a + 1) + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by have := lt_lt (b y') (2 * (a + 1) + 2); omega
  have hm0 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 1 ∨ lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_3_c0_12
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 0) 1 = true ∧ ei (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 0) 4 = 2 ∧ b1 (cd 0xb8419841794178416941684195418541b931a931b83198317931783169316831b531953185316531b431943184315431b52195216521b421a4218421542153211941153109410531b940a94098407940694095409430b420942054205320432019401530143015201420094005300430052004200832083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne mx_lt; generalize lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = v; intro hne hv; interval_cases v <;> first | exact False.elim (hne (Or.inl rfl)) | exact False.elim (hne (Or.inr rfl)) | omega | decide
  have hm0_1 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 2) + 2) = 1 := by have := lt_lt (b x) (2 * (a + 2) + 2); omega
  have hm1 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit (by omega) (by omega) full hxy hxy' (A := 2) (E := 9)
      (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (pmCode := 0) trivial (fun p mask hm => ?_)
      (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) cert_pm_L2_R2_31_c1_2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 2) 1 = true ∧ ei (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 2) 4 ≠ 2 ∧ b1 (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 2) 0 = true := by decide
      have heq8 : ei (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 2) 8 = 9 - 1 := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, heq8, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm2_3]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 0) 1 = true ∧ ei (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 0) 4 = 2 ∧ b1 (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 0) 0 = true := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; rw [hm0_1]; decide
    · refine ⟨by decide, by decide, fun z m hc => ?_⟩
      have hcd : b1 (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 1) 1 = true ∧ ei (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 1) 4 = 2 ∧ b1 (cd 0xb931a931b8319831793178316931683195318531b4319431843154319521b421a4218421542143211941143109410431b940a9409840794069409540b4309430543094208420542053204320194018401530142009400840053004200832083304220423 1) 0 = false := by decide
      simp only [HasCode, hcd.1, hcd.2.1, hcd.2.2, ↓reduceIte, Bool.false_eq_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc
      rw [hc.2]; revert hne my_lt; generalize lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 2) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
  exact branch_L2_R2_pm1232 hn d b bd rev tri anti isl fit ha2 hce hr2 full hxy hxy' ⟨hm0_1, hm1, hm2_3, hm3_2⟩
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a e ha2 hce hr2 hem full x y x' y' hxy hbit hbit2 hbit3 hxy'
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
  exact solve_H4 hn d b bd rev tri anti isl fit ha2 hce hr2 hfull hxy hxy'' hbit hbit2 hbit3
