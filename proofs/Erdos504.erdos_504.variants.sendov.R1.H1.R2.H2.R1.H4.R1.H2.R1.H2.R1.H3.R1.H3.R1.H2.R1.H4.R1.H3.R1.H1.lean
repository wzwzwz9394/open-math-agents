import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
Separated center-position opposite pairs (a, a + 2) and (a + 1, e - 1) cannot coexist when
a <= 1, c = a + 2, c + 4 < e, n - 3 <= e < n - 1, and only (true, a, a + 2, e) is empty,
for all n >= 10.

Uniform in n via four 2-endpoint contracted layouts (L0_R0, L0_R1, L1_R0, L1_R1),
each refuted by a compact kernel-checked propagation and SAC-chain certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1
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

def ckA (Z f A E P Q : ℕ) (T : Tr) : Bool :=
  Nat.ble P 128 && (allb P (fun p => okc Z A E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A E Q) (fun _ _ _ _ _ _ => false) T 0 rm)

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
    {a e : ℕ} (hae : a + 4 < e) (he : e < n - 1)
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
    {P Q : ℕ} {T : Tr} (h : ckA Z f A E P Q T = true) : False := by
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
  have ex : ∀ r, okc Z A E r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x, mm_x Y (i := a) (j := a + 2) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)⟩
        | false =>
          exact ⟨y, mm_x Y (i := a) (j := a + 2) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x', mm_x Y (i := a + 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kA.2.1)
            (by rw [hr1]; exact kA.2.2.1) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).1
              simp only [show a + 2 - 1 = a + 1 by omega] at h'
              rw [t0, h']; simp) (isl x') (anti x' 0)⟩
        | false =>
          exact ⟨y', mm_x Y (i := a + 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kA.2.1)
            (by rw [hr1]; exact kA.2.2.1) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).2
              simp only [show a + 2 - 1 = a + 1 by omega] at h'
              rw [t0, h']; simp) (isl y') (anti y' 0)⟩
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hAE hE kA kE h7 h1 h2 h3 h4 h5)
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


def Q_G23_L0_R0 : ℕ := 0x762157214721732176115711561147114611731163117211621132117301630143016201520132017101610131012101762057204720732076105710561047104610731063104310721062103210730043007200620032007100310021000612061302020203
def T_G23_L0_R0 : Tr := (.M 0 0 0 254 (.LM 7 0xa04000804000e14000e1000101f001220001200 1) (.M 0 0 1 247 (.LM 11 0x2200001c00001600001e4600183a00142e001e3000141c001814000e14000a04 0) (.M 0 0 2 254 (.LM 22 0x120c00100c000c0c001c24001a20001c18002238002034005c0c005cb00026440024400054b2002a4f00284b0054a0005098004c74002c54002c50003a08002c08 3) (.M 0 0 3 254 (.LM 19 0x3800003600003e70003e6c00407f004280004208003c08004c84004e7800529c0050980056a40054a0005aaf0058ab005cb4005cb0005c0c 0) (.M 0 0 37 254 (.LM 40 0x2220111c21111a21111621001c20002238002234002644002a4f002c54002c08004208004e84005e9c0060bc0062c30064c4001a2000640c00100c000c0c001620001218000e26000e22000e10000804004e04004804001600001200004492003e8600447c003e70003800003600004a70004a6c00222c 8) (.M 0 0 39 239 (.LM 38 0x5284294e85294c852948850052980056a4005aaf005cb4004e84004c84004884005c0c00100c003e86003e6c001c20003600001c00002e38003800003e7000305c00326300447c00346400340800468b000e2200488c000e14004208003c08004804000a0400529c005290004e78004e04 33) (.LM 12 0x640c005c0c0064c4005cb40060c60056b60060bc0056a4005e9c00529c004e04004a9e 3)))))))
private lemma ok_G23_L0_R0 : ckA 8 16 0 7 51 Q_G23_L0_R0 T_G23_L0_R0 = true := by decide +kernel


def Q_G23_L0_R1 : ℕ := 0x862176215621462163218711861176115711561147114611831173116311431182117211621132118301730143018201620152013201810171016101310121018720862076205720472073208710861076105710561047104610831073106310821072106210830073008200720062005200320071006100310021000612061302020203
def T_G23_L0_R1 : Tr := (.M 0 0 2 254 (.LM 24 0x160c00140c000e0c00202c001e2800201c00264000243c002c4c002a4800760c00305b002e570076e80074e000326000325c006ce2006ccc0066bc005e90003464004808003408 3) (.M 0 0 3 254 (.LM 20 0x4600004400004e8c004e8800509f0052a0005208004a08005ea40060940068c00066bc006ed0006ccc0072df0070db0074e40074e00076e800760c 0) (.M 0 0 16 254 (.LM 10 0xa0400080400101400101000122300142400140c000e0c00202800201c 1) (.M 0 0 31 191 (.LM 56 0x1010000804001423002628006a040064d60064b8005c8c00284c004600002800001c00001c34001a280d2629002628132029131e290d06290d160d00263c002028001e2800140c005a040056b600569c004e8c00160c00460000180000163200202c002200002046002640002c4c00160c00305b00326000780c0078e80074e4003664003608006ee6006ed00068c0006094004a0800420800427c002634001a2c004008003e82 4) (.M 0 0 39 254 (.LM 4 0x4600004400004e8c004e88 0) (.M 0 0 2 251 (.LM 52 0x1010000804001423002628006a040064d60064b8005c8c00284c004600002800001c00001c34001a280d2629002628132029131e290d06290d160d00263c002028001e2800140c005a040056b600569c004e8c00160c00460000180000163200202c00220000204600264000160c002c4c00780c00305b0078e80074e4003260006ee6006ed00068c0006094003664002634001a2c004a08003608 4) (.M 0 0 31 127 (.LM 4 0x427c004208004008003e82 31) (.M 0 0 39 253 (.LM 4 0x4600004400004e8c004e88 0) (.L 342 0x2a360500546c0036042a3e6d2a2e6d2a3e5d2a3c5d1b60051b3e0500547c00547800606c00546c003e6c00365c003608003e041b40c11b6a812a307d01307d2a30791f306d1b58611b6a09185405006a80006080006a6c005860005460006a081b4ad51834b13558953534813030812c48692c54612a4061353409184005006ab0005890005480006a680060600040041854c13554b13502b12c68913034812a3481350481350281355469305469350269303e61355409350209203405006aa800689000607c003e6c005468005460003c5c006a040034041f4cc1184cc11834c13568a91834a93454912c04913034812a3481262e7d2a02791f2e6d3568693454693054692a48692a04692004691e3e5d3558093568053454051a48051e3e051a0405003e6c003e5c004004003e04006a8000607c00547c004c7c00407c0040600040080034080068a80060980054900058080054080048042662c13562a93462a92004a92a629130027d2a04690104692a58092c54092c520924620534600534540530540524540502540500305c002a5e002a4800243c001e1800081a0060a80058a8005480005408005404004004003e04003c04000804000404006ac40068c4006298006290006204006004005a04005ab00058a42c68a52c68910168913160912a6091345291005a04005804005404006a80006a04006804006ad00068a40060900048082004d52a60d12c68a53460a5345ea52c68913460913160913052912c52912a52910152912c4a6d1f306d203e611b32611a32611f305d356809345e092f5209245209004a6c0062c00060a80060a400609800609400607c00606c0062040060040060c60068c00068bc003608003408006804006ed0004a6c004868003664003464003e600032600072df002c620074e4002c4c00264000201c000e0c000c0c0078e800780c00160c00202c00201c00780c00160c000e0c00384c00384000820c0083000080fc0078e80074e00072e0003a70005204007cfe006ce2003c770083000080fc007cf40078e80074e40074e00072e0006ed0006ad0006ccc006ac40068c40068c00062c0007abc0068bc0066bc006ab00068b0005ab0006aa80068a80062a80060a80058a80060a4005ea40058a40054a400629800609800609400589400589000549000529000608000548000607c00547c004c7c00407c005478003e78003a7000606c00586c004a6c00406c003e6c004868004068003664003464004c60003e60003c60003660003460003260004c5c003c5c00365c00305c00384c002c4c002a4800384000264000243c00202c00201c001e1800820c00780c00160c000e0c000c0c005e08005408005208004a08004808004008003608003408006a04006804006204006004005a04005804005404000804004ea6 1 42)))))))))
private lemma ok_G23_L0_R1 : ckA 9 16 0 7 66 Q_G23_L0_R1 T_G23_L0_R1 = true := by decide +kernel


def Q_G23_L1_R0 : ℕ := 0x8731683158318431872168216721582157218421742183217321432184117411541143118211721142113211043108210721042103210411873068305830843087206820672058205720842074205420832073204320841054108310731043108210721042103210083007300820072004200320041003100722072303120313
def T_G23_L1_R0 : Tr := (.M 0 0 0 254 (.LM 13 0xe04000c04000a04000804001a1c001818001a14001810002034002030002243002444002400 1) (.M 0 0 1 247 (.LM 12 0x3400002e0000280000306a002a5e002652003054002640002a34002034001a1c000e04 0) (.M 0 0 2 254 (.LM 26 0x160c00140c00120c00242c002228001e24002e48002c44002e3c00345c00325800760c0076e4003868003664006ee6003c73003a6f006ed4006acc0066b000589c003e78003e74004e08003e08 3) (.M 0 0 35 127 (.LM 54 0xc040008040018180018100020300022430028441434450034441a2e451a2c45006204005ec6005eb8005cac005690004800002800003458002e44002c4400222800140c004c00004a0000569800549400160c0064ac0064a800242c0068cb0078d0002e48007af000345c007cf7007ef8003868007e0c00760c003c730076e8003e78003e080070ea0070d8006cd00068b4005aa0003450005008004608006804 1) (.M 0 0 16 254 (.LM 8 0xc04000a04000804001818001a14001810002034002030 1) (.M 0 0 51 254 (.L 36 0x264049004c480040482052492634490052480034482900492600491a004900240000204a002a40003054003263003464003400005298004c80004068005200004c00004a00005ca40056980054940042800044870064b80064ac0064a8004688005280004c680046080066cb 18 38) (.M 0 0 0 251 (.LM 49 0x66d2006cd0006acc0070d8006ed40074e30072df0076e80076e400760c00140c002228002c440040582034590034581a22591a24450034481a004900120c001e2400244400243c00160c00240000204a002046002a4000242c003054002e4800340000346300406800405c004280006804006204005ec6004487005eb8005cac005690004688002c44004608004800003400 52) (.M 0 0 3 254 (.LM 76 0x4a48125c952552492e1c49005294005248005c38002438295c95294049122e392e2c39005c94005c58004048002e38002c382e56952e54952e40592e0059290049200049162e391722392e5401294c01005ca8005694005494002e44004a00002e00002400005400004c00005698005cac005eb80060bf00204a0020460062c0002034001a14006204000a040068040066d2006cd0006acc00405c0040580070d8006ed40042800074e30072df0044870076e80076e4005ca4005298004688005c80005280002e58002e48002c38002238001c2000760c00100c004608004000002c00 18) (.M 0 0 37 254 (.LM 20 0x7e0c00760c007ef80076e8007afa0070ea007af00070d80078d0006cd00068040062040064d2005ec6005eb80064ac005cac005698004c00004a00 3) (.M 0 0 52 239 (.LM 60 0x4a48255249251e49255c3d005294005c3c295c952e2e3d005c94005c5c0052482e56952e54952e405d2e005d2940492900492e5401294c0100405c004048002e3c00243c001e2400120c00140c002228002e44002e0000160c004c0000569800569400242c005cac005ca8002e48005eb800405c0024000060bf00204a0020460062c0004280002034001a14006204000a04005400004487005ca4005298005494004688005c80005280004608006804004a00 18) (.LM 15 0x7e0c00760c007ef80076e8007afa0070ea007af00070d80078d0006cd00064d20064a8005494006804004a00 3)))))))))))
private lemma ok_G23_L1_R0 : ckA 9 32 1 8 64 Q_G23_L1_R0 T_G23_L1_R0 = true := by decide +kernel


def Q_G23_L1_R1 : ℕ := 0x9871687197318731683167315831573184317431982197218721682167215821572194218421742154219321832173214321941184115411931173116311431192118211721162114211321108310731043108210721042103210411031198309730873068306730583057308430743098209720872068206720582057209420842074205420932083207320432018709410841074106410541093108310731063104310921082107210621042103210087008300730043008200720042003200410031002100722072303120313
def T_G23_L1_R1 : Tr := (.M 0 0 0 253 (.M 0 0 3 254 (.LM 102 0x7c4c3e444d3e004d133201007c8800324c007c003e008919464d3e7401007ce800464c00444c3e8ee93e608923244d22244d234449008ee80060880044484784e94782e923304d222e493e76010076000084ec0084e8006088008f08008f040064c000466000445c0032000068cb002a66002a62002a5e00971c006ad0002a40002018000c0400992f009b30006ed4006e08009a04009404009500008008007e08007a080093000092fc008af400a128009f2400a11400a94000a73c00100400af5000ad4c002020005a0800b35f00b15b00b56400b560005ab00058a800404000a204009d46009d42008f260050aa00448300b768009d04008f04008ef8007cec0082e8007cc0005094004688004a8400466400304c004248002e4800264800242400b60c00120c007400004600004400 19) (.M 0 0 21 254 (.LM 13 0x1004000c04000a04002020002018001e1400a204009d46009d040082e8002a40002a3c007400 1) (.M 0 0 34 247 (.LM 16 0x6e08006c08005c08005a08006ed4006cd4006ad0005cb0005ab00058ac0064d20052ae0064c0005298006088004c88 2) (.M 0 0 33 254 (.L 60 0x3a12010074240012003a24250932010074480032241282e9194625008248004624414249233025231425091401004248004628003024001400214449234429222429002429184425222425124401004448222e4922264900444c00262800242800140c001a0c00303400180c00466000446000445c002e30002424003200002a66002a62002a5e0082e800468800828400448400466400425c004054004248002e48002648001424007400004600004400004283 0 58) (.M 0 0 61 247 (.LM 674 0x787c3c8c7d3c0a7d008c7c005a7c003e140078081f89192d087d3c7a151f58151f1e112d0a113c8a093c020900887c007a14005a14005814001e10008a080004041fa1111f03111f02f12c6e153d5a15375a152c5a152d10152c02150f0e114502092c8005025a050080b0006eb000a07c005a20000e10005a04003e041f0341406cb1375ab14056b1406cad46567d2d6c21078c112da2051f6a050080d800a2b4006eb4008cac006c20008c1c006a040058042b95190894d9405ad94a56d93780b5516cb54a9a213602212d022146a21d365c05355c052d5c052c5c05025c05009b2800951400a13400a31800a31400a2d80080b40094ac009a20005c0450993550ab31518b195103154699111f95112c5b01405ad95156d94078b54a6aad4a6a7d360a212d0a214d02214a02212e8c0500ab4000ab3000a314009910008af00080f00094d4008cb800a2ac001014008a04001004550341559531550331355d2951a1155103154ca9114594f14094f14694b9516aad4d022108201508021508aa0545a005082005100a0500ab2800a11400a91000a1100094f0008cf000a2d40094b800a2ac0094ac006c2000201400aa04002004355d452b5b4545a34155a9292b91292b5b295495115095114695114694f14a88f1057af14602f14a5ad94a02b94602b94a88b5515cb54a02b5365a212d402110401555a80554940510400500a92800a31400951000a2b80090ac005a8000407c004040004020008c1c007a14007814005a14004014001e10008804007804005c04005a042e814550953550033555a32954a3292ba1214a99214c95195195154aa3115195014a7ef1057ef1017ef15104d94a04d95102d54a7ab92d0481201e7d201e41200e2146021d1f1e15101e15200e153f02153d02153c02152d02150802150f0a115194090192094a800954a0053da0053ca0052ea0052da005499a055494055094054594053f9405440e050080dc00a1280099280095200095140095000094fc0094f40094b800403c00203c00881c00401c00101c006e14006c14002014001e14000e14000e10009408009404008a04006c04006a04000e04000a0400ab4400a94400a31800a31000a20400a004009a04009b30009b2400992400992000a0ac0040080092044da9254ca9250111254ca9214ca91101a91151a1114aa11107a1115493114004f1515ad9517ab5507ab54004b5506aad4a800920800902800500a92400a92000a11000a0d4006ab8007ab4006eb0006cac009220008008005c08007e044aa15155a941355d412b5b4150993550a9314da9254ca92508a92554a12508a125549f254ca92154a121549f215093214f93214ca91154a11151a11107a11150931151a0f5507af14004f13d04f151a0b9507ab9407ab93556b93554b951a0b5507ab54004b53d04b53704b53604b52004b5376cb1366aad20587d457a09407a092e7a09207a093f800502800500a12800a12400a11400a0f400a0b800ab5000a94000a93c00a93400588000aa2000a820005c0800a80400a95600af50007ab8005cb0006cac006aac0058ac00b35f0052ae00b56400b56000b360006ab8006aa8005298004c8800444c00262800140c000a0400ad6200b96800ad4c00a93c00a73c00a124009f240094fc0092fc00a2d80094d800a2d400a0d40094d4006cd4006cb0006cac007e14006c1400b80c001a0c00180c00a208009408009208008008007e08006e08006c08005a08009a04009804009404009204008c04008a04008804004004001004000e040088b4007ab40078b4005cb0005ab0005cac005aac0058a80056a8003034002e34002e3000aa2000a820009a2000202000a21c00a01c001e1c001e140050aa002a62002a5e00ab4000a34000a93c00a13400a128009b24009924009920009520009320009514008d1400991000951000a2d800a2d400a0d4008cb8008cac005094004a84008080007a80005a8000588000407c00446000445c00405400444c00404000403c00a02000402000a21c00a01c008c10007808006c08005a0800a20400a004008c04008004004004009d46009d42009d3e008f26008f2200831a00831600831200448700448300b96800b56400b56000b36000af5000ab5000ad4c00ab4400a94400ab4000a94000a34000a93c00a73c00a93400a13400ab3000a93000a130009b3000ab2800a92800a32800a128009b2800992800a124009f24009b2400992400a120009f2000992000952000932000a31800991800951800a114009514008d14009910009510009310008d10009d04008f0400a3000095000094fc0092fc0080fc00a0f4008af40080f4008cf0008af00088f00080f0007ef0007af00082e80080dc00a2d80094d80080d8006ed800a2d400a0d40094d4006cd400a0b8008cb80080b8007ab8006cb8006ab80088b4007ab40078b4006eb4006cb4005cb4006cb0005cb0005ab00090ac008cac006aac005cac005aac0058ac005ca80058a80056a8005298005094004c88004688004a84007a80005a8000588000887c00787c006a7c005a7c00587c00567c00407c00446000445c00405400444c004040003e3c00203c003034002e34002e3000262800aa2000a82000a020009a2000402000202000a21c00a01c001e1c00101c007e14006e14006c14001e14001014000e14008c10005a10000e10000a1000b80c001a0c00180c00140c009208008a08008008007e08007a08007808006e08006c08005c08005a0800aa0400a80400a20400a004009a04009804009404001004000e04000a04007400004600 31) (.M 0 0 1 254 (.LM 470 0x883800863844a03943a0394494394394394a78395002394402394302390e780500a038008838008638003e3b0088f000787c00407c00a038009438007838001c044a99114a990d3c0a7d200a7d3c0a395002394a02390e3e15449a05439a050e3e051f0a05009a0400a134009b30009928009b10009910009510009b0c00990c00950c003e14003e0450ab354da9114ca9114a79114da90d4ca90d4a790d4a0e394a8c1d1f6a151f6a05000a1000ab4000a91000a11000a90c00a10c0094f0008c1c007814006a14004014007a10007804006a04550341548b3554a1114da1114ca11150931154a10d4da10d4ca10d50930d4a7ef1017ef10554d546a21d3c7e153f7a153c7a152a7a15207a153f02153d0a113f94053f8a0535540500a934006aa8006a1400aa04007e04006a0400ab5000a93c00a92400a124009f240094fc0092fc008afc006cd4007e08007808006c08009b28009928009b1400951400800800a92400a31800a91400a31400a91000a90c0095000094f0007a1400aa04005404548925518b1954a31551031554a311518b1154a30d518b0d4a03014a02fd4a02f13f7a153c7a153d0e153d0a11407a053f7a053c7a052a5c0555100500a314007a1c007a14007814008a04008804008604007a04005c0400100454a11551a11551031551a111508b11018b11510f11508b0d018b0d057af1017af1448a1d45021d3d021d3d021545a0053da0052ea005082005100a0500a11400a0f400a0b8002014007a04005c0400200445a15145a3413da3412ea34151cb0d517ab9017ab91040153da20510400500cb4400a31400a2f400a2b800407c004040008c1c00401445955165a1453d8b452e8b4555a94150993550953550a93154a32954a1295195154d951520587d201e7d201e414a021d46021d1f1e15101e15200e155094054594050e0e05007ab8007a10009500008af4008ab800a12800a11400a0f400a0b800a00400a94400cb4000a94000a93c005880008008007e08006c08005c0800af50008ab8007ab8005cb00058ac00b35f0052ae00b564005298004c8800444c00262800140c00b96800b80c001a0c00180c005a08001004000e04005cb0005ab00058a80056a8003034002e34002e3000aa2000202000a21c001e1c002014001e140050aa00ab4400a94400ab4000a34000a93c00a13400a12800a318009b14009514008d14009b10009910009510008b10009b0c00990c00950c00930c008b0c0086f0005094004a84007a8000588000407c00446000445c00444c00404000403c002e3400a21c00401c00a20400a004008c04008a04008804008604004004009d46009d42009d3e008f2600831a00831600831200830e004487004483002a62002a5e001e4e00b96800b56400af5000ab5000cb4400ab4400a94400cb4000ab4000a94000a34000a93c00ab3400a93400a13400a93000a130009b3000a92800a32800a128009b2800992800a124009f2400a31800951800a91400a114009b14009514008d14009b10009910009510009310008b1000cb0c009b0c00990c00950c00930c008b0c009d04008f040095000094fc0092fc008afc00a0f4008af40080f4007ef40088f00086f0007ef0007af00082e8006cd400a0b8008ab8007ab8005cb0005ab00058ac007aa8005ca80058a80056a8005298005094004c88004688004a84007a8000588000787c006a7c00587c00407c00446000445c00444c004040003e3c002a3c00203c008838008638007838003e38003034002e34002e3000262800aa2000202000a21c001e1c001c1c00101c007e14006a14001e14001c14000e14007a10000a1000b80c001a0c00180c00140c008008007e08007a08007808006c08005c08005a0800aa0400a20400a004009a04009404008c04008a04008804008604008004007e04006a04001004000e04000a04007400004600 14) (.LM 82 0x6e08006c08006ed4006cd4006ad00064d20064c0006088307c89007c883e2689007c4c3e004d007c003e00893e7401133201007ce800324c3e8ee919464d008ee800464c4784e94782e923444d23304d3e76010076000084ec0084e8005c08008f08008f04005cb00058ac0052ae00971c005298004c8800444c00262800140c00992f009b30001a0c00180c005a08009a04001004005ab00058a8004660003034002e300020200032000050aa002a66002a62002a5e005094004a8400446000445c00405400404000a204009d46004487004483009d04008ef8007cec0082e8007cc000468800466400304c007400004600004400 2))))))) (.M 0 0 1 251 (.LM 15 0x971c008f080084ec007600003c0000320000992f00347a002a66009b30003454002a40002018009a04000c04 71) (.M 0 0 2 254 (.LM 28 0x1a0c00180c00140c003034002e3000262800446000425c00444c004c88004a8400529800509400b60c0056a70054a300b76800b5600058ac0058a800ad6200ad4c00a73c009f100088f0005ab0007808005a08 3) (.M 0 0 3 247 (.LM 17 0x6e08006c08005c08006ed4006cd4006ad0005cb00058ac0064d20052ae0064c0005298006088004c88004460003034001a0c 2) (.M 0 0 15 254 (.LM 16 0x4e00003c0000320000489e00347a002a66004880003454004040002a40002020001004000e04000a04001e1c001e14 0) (.M 0 0 16 127 (.LM 10 0x4e00003c0000320000489e00347a002a66004880003454004040002a40 0) (.M 0 0 66 254 (.LM 7 0x76000072000070000084ec0084e40082e0008507 0) (.M 0 0 84 247 (.LM 13 0xc80c00b80c00b60c00c98c00c78800b96800b76800b56400c18a00af6600c17800bd5000af50 3) (.M 0 0 15 239 (.LM 7 0x1004000e04000a04002020001e1c001e14001e42 1) (.M 0 0 66 239 (.LM 7 0x7600007200003200002a660084ec0084e4002a3c 0) (.M 0 0 53 191 (.L 40 0x263a5d003a5c003c74003c00004e00004e98004c5c26445d26425d00445c004c88004c8400529800425c002e3000180c0056a70058ac00b80c00b60c00b96800b76800b564005cb0005c0800af6600af5000a94000a114008af4007a08006e08003200002a66002a5e006ed4004c74002a3c006c08006ada 23 38) (.M 0 0 28 127 (.L 46 0x26445d26425d00445c004c88004c8400529800425c002e3000180c0056a70058ac00b80c00b60c00b96800b76800b564005cb0005c0800af6600af5000a94000a114008af4007a08006e08006ed4006ad0006c080064d2006cd4006acc0064c0006098004e98004e000032000062ce002a66002a5e0062bc005e94004c70004a70002a3c003c0000387a 23 38) (.M 0 0 73 223 (.LM 930 0x762400422400420c2144253b22253b002521002521440d22120d22000d21000d0312010076440044240012003b84454200453b00453b44252214250014253b00250a44014222010914010084440044280022000014004200453b004522242922002922002521002521240d12140d00140d21000d114201113c010a240109240103240100222400120c00242800242400240c00424800424400420c004a840050940054a3006aa8003c443502a9424e453b4e451e4e45212445114e01004248004e44006a040054040156d5214449210049273a452200252100252b94052b80052a5c052b40050924010094ac0080ac005680004448003a44005c040040040024004a6cad406cad206cad369a813602812b0281220049424c453b4c45274c451e4c451d4c45220025209a052e8c052b6c05114c01123c01093c01009ad80094d80080d8008cb8005ca8009a80006c80003c48004c44003c24005c08006c04208b354d5ad94a5ad9405ad9205ad92002d94694b92094b52002b5360e812d0e812d04811e4e492638451e4e252724252d041d36021d2d021d2e0e09200e09365a05124e010a2601032601009b140095140094b8009ab40094b40080b4004e48003844008a1c005c1c000e08005a040026002b5b01405ad94a02b94602b94078b54d04b54a04b54d02b5273a49424a453b4a45274a45264a451e4a451d4a451c4a45002629273a251e3a2545941d2e6e1d45101d2e101d45021d0778092d0405114a01133c010a3c01033c01001e1c0080f0008a80003c4c003a48004a4400403c003c28003a24008a20005c2000941c00781c006e1c005c1c00401c003c0c009a08009408004008008a04005c040004044d95154d03152003154094f11e4e4d274c491e4c491d4c49252445200a3d1e4e292726291d4c252624254594212e80214502212e02213c941d37801d3c7e1d4a101d40101d02101d45021d3c021d2e021d20021d1e4e0d27260d2094090880094d78094a780920020907020945a0052ea005459405027805134e01124c01008a80008c04008a04008b1a00a114009514009314009af00094f000a0b8006cac006aa8009480004e4c004c48004a48009420008020007e1c00401400780400400445ab412eab412e7b2945ab251101090895014a80f54a98f14c88f14d7ef14a7ef1017ef14004f11100ed4a98b54c88b54004b53604b5366aad3658ad3556a911249d3b00894a1081263a7925387927007913007912007911007925387527444d274c49254c492626492226490026492626450026451e30292726292226292624251e14251d14254a9a213f881d3f021d20101527260d21260d4d78094a78093f94053f8805027805201005134401003a28003028004c78004a78004c74004a74004c70004a70004460004c4c00444c00424c004c48004a48004248004a4400442800422400420c006098005e94006088005e840064c00062bc0068cb0066c7006ad0006acc006aac00403c00402000401c007e04006c04006a04009afc0094fc0088fc009ad8006cd4006cb0004c94004880004c70004c48004a44007e08007808006c08005a08004c97004c930084ec0080dc005098004e98009a80004e74003c74003c70003a70004e4c003c28008008008400007600004e00004c00004a00004400004200003c0000347a00347600347200a13400ab1400991000950000890000aab8003454002a40009a20005a1c002014001e142e8b5550993550ab315599154ca91144a1014d88f10188f14d88b5400a214d02214a02214002213c881d3c0a1d4a021d44021d40021d3f021d3c021d2d021d1010150f1015080209070209449a0500ab4000ab3000a91000a110009b10009ad80094ac004020007814001014005a04001004000e045503413605355595315503312b5b293605294dab115495115095110703114a98fd4d92fd4c92fd0192fd4a88f14a5ad94a88b54d02214a02213c02150802154a98094d92094c920901920908aa0507aa054998053c88052d880500ab28009b2400992400ab1000951000781c00aa0400880455a92908a92907a9294da9254ca9254da9114ca9114aa31155931154931108a9015495010788f155a80544a20554940500aa2000a82000a81c00a80400ab5000a92800ab2400a92400a31000881c00100855a94154993550993550953550033550a93155a32954a32954a12955a9254da9254ca92555a12554a125549f254d991555a9114da9114ca91155a11154a11151a11107a1115093114c93114a93114093114d0311447f0107a8fd549efd4492fd407ab92058b52d58ad2226291d26291826290f202155101d54101d4a0a1d370a1d360a1d3f041d08021508a809549e094f9209070a0954a0054c9a05509405449205214401122601112601007ab800a1280099280095000094fc008af40094d8008ab800aa1c00a81c00101c008014006e14006c14002014001e14000e14009408000a08009a04009804009404008c04008a04008804000a0400ab4400a94400a34000a13400a12800a12400a11800a11400a10000a0b800a01c00a20400a00400a14600ab4000a94000a93c000e08000a0800a80400040400af50005880009e08009408008008007e08006e08006c08005c08005a0800b35f00b564008cb8008ab8007ab80088b40078b4005cb0005ab0006aac0058ac0056800044000026000052ae00b968005298005098006088004c88003c60003a60004c4c00444c00424c003a4c00304c00262800b80c00260c00240c00140c00120c0078b400c80c00b60c000e04000a0400c98c00c78400b96800b76800b56000b360009b300088f00088b4003c6000a20400a004009a04009404009204008004007e04006c04006a04001004008400007600004e00004c00004a00003c0000320000bf8600ad62009736009732002a66002a6200c98c00c78400bf7400b96800b76800b56400b56000b36000af5000ab5000ad4c00ab4400a94400ab4000a94000a34000bb3c00a93c00a73c00ab3400a93400a13400ab3000a93000a130009b3000ab2800a92800a32800a128009b2800992800a124009f24009b2400992400952400971c00a11800951800a114009b14009914009514009314009b10009910009510009310008f0800a100009500009300008900009efc0094fc0092fc0088fc0080fc008af40080f40088f00080f0007ef00084ec0080dc0094d80080d8006cd4006ad0006acc0064c00062bc00a0b8008cb8008ab80080b8007ab8006eb80088b40078b4006cb4006cb0005cb0005ab0006aac005aac0058ac005ca80056a800849c00769c008498007698006098005298005098004e98008494007694005e94005094004e94004c94007688006088004e88004c88005e84004a84004484009a80008a80005a80005880005680004880004e78004c78004a78004e74004c74004a74003c74004c70004a70003c70003a70004460003c60003a60003454004c4c00444c00424c003c4c003a4c00304c004a48004248003c48003a48002648003c44003a44003844002644002444002a40002a3c00203c004428003a2800302800262800242800422400242400222400142400aa2000a820009a20004020002020001e2000aa1c00a81c00a01c00941c007e1c006e1c006c1c001e1c00101c009414008014006e14006c14001e14001014000e1400c80c00b80c00b60c00420c00260c00240c00140c00120c009e08009208008008007e08007a08007808006e08006c08005c08005a0800aa0400a80400a20400a004009a04009804009404009204001004000e04000a04007600004e00004c00004a00004400004200003c00003200001e4e001e4a001e46001e42 9) (.M 0 0 84 127 (.LM 13 0xc80c00b80c00b60c00c98c00c78800b96800b76800b56400c18a00af6600c17800bd5000af50 3) (.M 0 0 2 251 (.L 36 0x263a5d003a5c003c74003c00004e00004e98004c5c26445d26425d00445c004c88004c8400425c002e3000180c00529800b80c00b60c0056a700b96800b76800b5640058ac00320000af66002a66002a5e00af5000a94000a114008af4005cb0004c74002a3c007a08005c08 23 38) (.M 0 0 23 223 (.L 28 0x26425d263a5d003a5c003c74003c00004e00004e98004c84266085262e85004c74004c5c0060980060840064c00068cb006ad0006ed4006e08006c08006cd4006acc0062ce0062bc005e8400425c003200002e66 23 38) (.M 0 0 53 127 (.LM 4 0x6ed4006e08006c08006ada 53) (.M 0 0 33 254 (.L 304 0x984010942014222010084440084240042240022004242452124450024452112454200452100452144254200252100251242010042480044240022000012002100494244252214250014252200250a4401123c01113c01093c01120601003c48003c44004428003c240006001e4e491e12491e06494212451e1245001245220029424e251e4e25424c2500120d124e01094e01094c01031401004e48004e24004c24003c0c001400090109090079273a494212451e1245002629273a251e3a254214252714252614251e3a0d1e140d1d120d0a4e01133c010a3c01033c01111401091401003c4c003a48008428004e28004c28003c28003a24003c0c001400123a792700791300791200791100791e4e4d274c491e4c491d4c491e4e29424c29274c292726292624290024292612291d4c252624251e4e0d27260d27140d134e01124c01004c480084ec004e98004e74003c74004e4c004e28008400007600004e00003c0000347a003476003454002a4000201411270942444d10401500848800848400406800844c004e4c00404000401411270912269d426089420089426085304485420085091479202a69201e6942444d27444d2626490026490026451e1445201e411e30292626292226291112291d1425101e15200e1512140d214401134401122601112601003a28003028004400002600006088004c88004c78004c74004460003c60003a60004c4c00444c00304c004c28004428002628002428002228002224002014001e14000e1400140c00120c000a04004c0000609800608800401c00260c00240c00180c00120c000e04000a040084c00064c0003c60002e30002c30002428002228002424002224001e1c001e14001004008400007600004e00004c00003c000032000068cb002a66002a62002a5e002a5a0084ec006ad00084c00064c000849c008498006098004e98008488006088004e88004c88008484004484004e78004c78004e74004c74003c74004068004460003c60003a6000425c004258004054003454004c4c00444c003c4c00304c004248003c48003a48002648004244003c44002644002444004040002a4000403c00343c002a3c00203c002e30002c30004c28004428003a28003028002628002428002228004224002424002224001424002020001e1c001e14000e1400260c00240c00180c00140c00120c001004000e04000a04007600004e00004c00004400004200003c00003200004283001e4e001e4a001e46001e42 0 9) (.M 0 0 38 254 (.LM 17 0x445c224c5d22245d004c5c004448002e4800242400120c00140c00262800180c00444c002e30002a5e004c88004c5c002a3c 23) (.M 0 0 84 251 (.LM 32 0x4c84266085262e85263a5d003a5c003c74003c00006084004c7400425c002e3000180c0076000084ec00609800b80c00b60c00b96800b76800b564009d080064c000320000af660068cb002a66002a5e00af5000a538006ad0002a3c00a94b 33) (.M 0 0 23 239 (.LM 48 0x4e00003c00004e98003c74004c5c003a5c26125d1d125d2660251d6025006024304425004424222625002624133025003024002e24181425220625180625170625222e0d182e0d00302800446000444c00608800444c00262800140c00120c0064c000242400180c0068cb006ad000609800607400445c00305c00304c002e48002e30001424002e0c003200002e66 0) (.M 0 0 38 239 (.L 24 0x222e4900444800242400120c00180c002e3000445c224c5d263a5d00140c003a5c002628003c7400444c003c00003200002a66002a5e004c88004c74002e48002a3c004e00004c9e 18 34) (.M 0 0 64 223 (.LM 41 0x99244ca92554a1254c81254c950100992800950000940400a12800a12400a20400a14600a94000af5000b35f00b56400b96800b80c00c80c00b60c00c98c00c78400b76800b56000bf8600ad6200bf7400ad4c00bb3c00a73c00a124009f24009300001004009732008f2600a93000971c008f08002020001e42 73) (.M 0 0 84 191 (.L 31 0x26425d263a5d003a5c003c74003c00004e00004e98004c84266085262e85006084004c74004c5c00425c002e3000180c00609800b80c00b60c00b96800b76800b5640064c000320000af660068cb002a66002a5e00af50006ad0002a3c 23 38) (.M 0 0 25 191 (.L 643 0x1f8c051f7805008c7c00787c00407c0078081f8919440a7d3c0a7d200a7d3c7a15207a15205a15443e153c8a093c02091f0a0500887c007a14005a14003e14008a080004041fa1111f03111f02f13d80152d8015405a151f58152d02154502092d8005025a050080b400a07c005a14005814005a04003e041f03414078b546567d2c5a152d0e151f6a052d0e05008af00080f0008cac005a1c006a042b95194594f14094f12d6c1d355c052d5c05025c050094f00094ac006c1c005c044699114695111f95114a98f14c88f14a88f14a6aad4a6a7d36561d2e8c050099100095100094d4008cb800561c355d294ca1114aa1114c11114a0f114694b94602b92b6a1d459405008cac008c04008a04009928009514008d1400a110008b100094b8006ab80094ac00882000881c006a1c00561c0078140078042e7b292b59294ca1115093110893110793114511114a80f54a7ef1057ef1017ef14004f10708d54694b93554b94004b54a5ab149a021449221448a21490e2149a01d448a1d048a1d2d5c1d2b5c1d45101d2e101d36041d3f02153554110780093f94053f8a05006cac006aa80056a80050aa005094004a84007a80005a80004487004483005e94004688005e8400464c00444c00262800140c0062bc00b60c0066c700b76800b560006acc006ab8006aa8006a1c006a10007e04006a0400ad6200ad4c00a73c00a72400a124009f240094fc0092fc008afc0094d4006cd4006cac007e08007808006c08005a0800801c008008009500008b000094b80094b4008a20005c20057b010578fd057af14a02b94a02b54598212e982145022144022144021d025c0500407c009820005c2000941c005c1c005a1c008814007a14007814008a04008804005c04005a04508b11058b11018b11057af1017af1015cb5201e7d4c9421448a214502212e022140941d36941d448a1d2d5c1d4a101d02101d45021d2e021d4502153d0215089409017a0945a0053da0052ea005001e1c00a11400a0f400a0b800403c00942045ab413dab412eab41200a3d4a9a211f1e1500a13000ab1400aaf400aab8009a20004014001e143d8b552e8b5550ab315599155002214d02214c02214a022149022150021d4a021d49021d40021d2010150f101500ab4000ab3000a020004020001014001004000e0455034107034155953155033123304d5002214d02214c02214a022149022108021508aa0507aa0500140c00b60c00180c002e3000ab28004660004c5c00100800aa0455a92908a92907a92908a92507a92507a901234e61264e5d27305d08a80955a80554940500a92800a92400a900004e60004e5c00a80855a94108a94150a93155a32954a32954a12954a3255195254c95194c93114a931154a30154a1015195014c8ab93556b92058b5366aad2e58ad3556a920587d27006127005d0f202155101d54101d4a0a1d490a1d400a1d360a1d350a1d440215080215350a1154a209519409457a0954a0054c9a05509405449205183201173201005880005c08005a08008cb8008ab8007ab80078b4005cb0005ab0006aac0058ac0052ae007ab8005298005098004460004c5c00444c000e10007a0800a1280099280095240095000094fc008af40094d8008ab800609800608800403c00402000aa1c00a81c00101c008014007e14006c14006a14001e14000e14009408009a04009804009404009204008c04008a04008804000e04000a0400040400ab5000ab4400a94400ab4000a12800992400952400a11800a11400a10000a0f40064c000a0b8004880004e60003260004c5c00aa2000a82000a02000a01c00921400a80400a20400a004009a04009404009204008004007e04006a04001004002e0000a55600a55200a54e009d46009d42009d3e009736009732008f260068cb004c97004c93002a62002a5e00b76800b56000ab5000ad4c00ab4400a94400ab4000a94000a73c00a53800ab3000a93000a130009b3000ab2800a92800a32800a128009b2800992800a72400a32400a124009f2400992400952400971c00a11800991800951800a114009914009514008d14009910009510009310008d10008b10009d08008f0800a90000a30000a100009500008b000094fc0092fc008afc00a0f4008af40080f4008af00088f00080f0007ef0007af00084ec0094d80094d4006cd4006ad0006acc0064c00062bc00a0b80098b8008cb8008ab8007ab8006ab80078b4006cb4005cb4005cb0005ab0008cac006aac005cac0058ac005ca80056a8006098005298005098004e98005e94005094004e8c006088004688005e84004a84007a80005a8000588000488000887c00787c006a7c00587c00567c00407c00466000446000326000325c00305c00444c00304c003e3c002a3c00203c002e3000262800aa2000a82000a020009a20009820004020002020001e2000aa1c00a81c00a01c00941c00921c00801c006c1c006a1c001e1c00101c009414009214008a14008814008014007e14006c14006a14001e14001014000e14008a10006a10005410000e10000a1000b60c00180c00140c00a208009408008a08008008007e08007a08007808006c08005c08005a08000e0800aa0400a80400a20400a004009a04009804009404001004000e04000a04007600004e00004600003200001e4e001e42 1 31) (.M 0 0 28 191 (.L 306 0xd4e010d3c010d3a01004e34003c34003a34003a00001a001d4e352732351e00351d32010d3201004e640032002726650026652714651e3235272629134e01003234004664004e4c00464c0032282730651d306527444d23444d23324d191435193029192829272629192629134401004400002600004e60003a60004e4c00464c00444c00324c00304c004e34003a34003028002828002628001a0c00140c00c80c00b60c00c98c00c78400b76800b56000bf8600ad6200bf7400ad4c00bb3c00a73c00a724009f240092fc007e08008008008b00008a20459821450221009820008a044c942145022145a00500a114009420001a0045ab414a9a210d760100a13000ab14007634009a2050ab315599153b30354d02214c02214a022100ab4000ab300076600010045503415595315503311884ed4d02214c02214a022108aa0500ab2800846000aa0455a92908a92942606155a80554940500a92800606055a94150a93155a32954a32954a129270065302e61304c5d27303527262954a0054c9a055094051d3c01001a0c003a3400303400302800a128009928009500004c74004460004c5c00444c00101c000e14009a04009804009404008a04000a0400ab5000ab4400a94400ab4000a12800609800608800606000605c004c5c00aa2000a82000a80400a20400a004000e04000a0400a55600a55200a54e009d46009d42009d3e00a53800a12800a114009d080084ec0084c00064c0004e98004e74004e6000326000305c003250004e4c00324c00a20400a004009a04009404001004007600004e00004600003c00003200009736009732008f260068cb002a66002a62002a5e00c98c00c78400bf7400b76800b56000ab5000ad4c00ab4400a94400ab4000a94000bb3c00a73c00a53800ab3000a93000a130009b3000ab2800a92800a32800a128009b2800992800a724009f2400971c00a114009914009d08008f08009500008b000092fc0084ec006ad00084c00064c0006098004e98006088004e88004688004e74004c74003c74004e64004664003c64003a64006060004460003a6000326000305c00325000444c00324c00304c002a3c003a34003234003034003028002828002628001a2800aa2000a820009a2000982000202000101c000e1400c80c00b60c001a0c00140c008008007e0800aa0400a80400a20400a004009a04009804009404001004000e04000a04007600004e00004600004400003c00003a0000320000387a003876001e52001e4e001e42 0 13) (.M 0 0 73 127 (.LM 33 0xaa0455a805549405551005080a0500ab5000a92800a92400101454a32954a125082015002014002a40003454009404000a0400366b00a94400a12400386c00385c00a20400100400a146002a5e00a94000a32800a124002a3c00aa20002020001e42 1) (.M 0 0 7 247 (.L 22 0x51a11500a31400a11451811550811551950150950100a32800a128009500008b00008008007e0800a1140093000092fc008f2600a94000a340008f08009404000e04 69 81) (.M 0 0 11 247 (.LM 78 0x804042a05002a10002a04155a11150e05000e10000e04005a5400201c2d0e552d6e1d15341d10341d006e1c00341c37161d1a161d006e2c00161c040a55371e2d37082d0b2a1d150e15006eb4001e2c002a1c006e10155cb53758b52e1e550f342d15201d151e1d375811005c3c006eb0005cb00058ac0052ae005298002a3c006e08005c0800609800345400344000342c00201c001e1c007e08000e0400366b0092fc0064c000386c00385c001004008f260068cb002a5e008f08006ad0005cb4005ab0002a40006e3c00343c002a3c002a2c002020000e14005a10005810001610000a10001e42 1) (.M 0 0 1 254 (.L 21 0x51a11500a31400a11451811550811551950150950100a32800a128009500008b00008008007e0800a1140093000092fc008f2600a94000a340008f08009404 69 81) (.M 0 0 38 191 (.LM 357 0x140c00120c00262800242800242400222400444c00444800444422844d228449423a4942264922844542264500847400844c13b909423075422e7542305d224e4500b90800846000844c004e440044445c33095c1b094200895c4c65423c61423c4d22244d224e49224e45273845423c3500b898004e8c008488004e88008478004e70008400004600004400260771422e89272e89423279423079420079423275422e75420075272e71272c7142326142006142325d42005d272e59222e49423235420035264e0d423201233001222e01004c70008464004e5c00445c004e48004e0c003000262e71262c71424e65422865420061224c5d273a5d262e59273a49273a0d27320d184c010d4c0100140c00120c00b80c00180c002e30004e74004e64004c60004660004c5c004c58008450004c34273075272e75273071272c71273065264e61234e61264e5d27305d264e59273059427251264e35004e60007250004e345c4e9942606127606139765127603500b89c004c64006060007650006034424cc1304c9d5c3c9d4200995c30795c2679420079273c75420075270075273c71263a712700711d3c65262e65260065304e61273c611c3a61302e61262e6127605d303a5d263a5d42005d27005d276059302e592700593b0051390051304e35273c351e3035301835261835303a31263a31302e311d2e31263a0d427201263c01223c01183c01173a01163801162e0100b8340030340076000084ec0084e40084c000849c008498008488004e8800447800b86000446000444c00840000460000440000408e00408a009d0800609c006098006088006074003a7000606000605c003a5c003858003a4800384400403c006034001e1c003a0c000e0400a13b00a3400084e40076e40084c00064c0008478004c78003c74003c70003c60003260003a5c00385c00325c00305c003858002e58003250003c4c00320c00a204001004008400007600007200004e00004c00003c00003a00003800003200003000002e00002c000028000068cb002a66002a62002a5e002a5a00a94000a340009d080084ec0084e40076e4006ad00084c00064c000849c00609c00b898008498006098004e98004e8c008488006088004e88004c88008478004e78004c78004478008474006074004e74004c74003c74004e70004c70003c70003a70004e64004c64003c64003a6400b860006060004c60004660004460003c60003a6000386000326000445c003a5c00385c00325c00305c003858003058002e5800725000325000b84c00444c003c4c003a48002e48002648003844002644002a3c00b834006034004c34003234003034002e30001a30002628002428002424002224002020001e1c00b80c001a0c00180c00140c00120c00a204001004000e04007600007200004e00004c00004600004400003c00003a00003800003200002800004c9e001e52001e4e001e4a001e46001e42 3) (.M 0 0 81 254 (.L 475 0x5594d900ab2800aad80094d8006c0836a9555511294a5ad95510d95410d9546c21361621360c21364019361619363e09006c2c00aad800a8d80094b4006c80006c7c006c2c009420003e084a0ab5365881360e7d360a7d363e2d1f2a2d1f1e2d360e2d1f022d4a0a211f1e1d085a151f1e151f1e091f1e05005880003e54003e3c006c1c006c14005a14050ed9361e812c1e811f1e552c6e3d1f6e3d2c6c3d361e21365a1d2d0e15006e3c006c3c001e20005a1c375a3d365a3d0f5a212d1e1d005a3c2d043d2d041d2d0415001e08000e08000a08020e3d077809057809005a2000781c0078140588f1075af10880b50780b5400e212d0e213c7e1d2d7e1d00801c007e1c0088140789010788fd2d0c21440e1500881c005a1855a2d944021d2d9a1944a80544a60500a91000a71000aad800a2d8009ab42d893554ab1153ab114dab11555ad95158d955a2b55588b5515ab100ab1000a2b4558d115102b500ab18005a045511192d7805008c200078040779010f80b54608213c0e0500803c00781c001010558111055b110f89014480fd0788f1055af14d80b54a80b50680b50580b50820110089000080f00080b400881c0020104405014004f14d7eb54a7eb5407eb51f4855441e1d2d0a192d7e151048114478091f5a09007eb400485400484000883c007808005a080016040fcd11025af15504b55104b54004b53f04b5241e55241e412d6e090b0e050078b40088f00088b400a110006eb4006cb0006c7c00cc3c00483c00161c002010449351367f5144934d36054555032954a12553a1255581195093110581110f5b1155a3014d950144930154a0fd4d94fd5092fd4a80fd0780fd0580fd0580f1510ad94a0ad90f5cb53758b53704b5366eb15104b1366e7d37587d24587d244055040a41366e3d24403d66023d0f2a2d0f20214a02214602210b2a1d151e1d360a1d3f041d40021d0b021d519415409415366e15100e153f041508021555a2094492095180094980091f580953a80566a205469405409405008018004018001018001014001010001e2c00162000161c001618001604005890005880005c3c002a2c002a1c005a080058080088b40078b4006eb0005cb0005ab00058ac00405400403c009a180020180052ae0094d8006ed800529800589000488000487c004854004840002a40006e3c002a3c009414006e14001e14004810006e08005c08001e08009404008004004c93009500009300008d00007ed8007eb400609800488000345400803c006e3c006c3c00403c00801c007e1c006c1c00201c001e1c008014007e14008008007e08000e08000e04000a0400366b00a12400a11000a3000093000092fc0064c000386c00385c009a1800920800cc0400a204009404008004001004009736008f260068cb002a5e00ab5000ab4c00a94c00cd4400ab4400a94000a74000ab3400ab2800a328009b2800a72400a124009d1c00971c00ab1800a31800951800cd1000a710009310008d10008f0800a300009500009300008d0000890000a0fc0094fc0092fc0088fc0080fc0088f00080f0007ef000a2d80094d8007ed8006ed8006ad00064c00088b4007eb40078b4006eb4006cb4005cb4006cb0005cb0005ab00058ac006098005298005890005880004880006c7c005a7c00587c00487c00386c00385c004054003e54003454002a4000cc3c00803c006e3c006c3c003e3c002a3c00203c002a2c001e2c00aa2000a820002020001e2000162000801c007e1c006c1c00201c001e1c00161c00101c009a1800401800201800161800101800a214009414008814008014007e14006e14006c14001e14001014000e14000c14008c10004810001010000a1000a208009208008008007e08007808006e08006c08005c08005a08001e08000e08000a0800cc0400aa0400a80400a60400a204009a04009404001e04001004000e04000c04000a0400a34300a33b001e42 54 85) (.L 395 0x37161d006e2c006e1c375a2d2d2a2d2d082d375a1d2d2a1d2d021d2d92112d2a05005a54005a1c009210005a10157eb52d7e1d3f201d2d7e11492a113f2a11009254007e54007e40491e553f1e553f1e4100923c007e3c0f7f250f0cfd007e180690fd009018481019009020480821009010482a110092b40090540016100010104980b54978b5481e55498011488011405a110b2a110820110092f00080b400903c002a100020101581250f87211581214904f1407eb52d485504022d3f201d154811104811151605007eb4008054007e54004854007e4000484000863c006e2c002a1000780800160415a925157f2515a92108a921088121157f21087f210fcb0d15a90108a90115a8fd10a8fd08a8fd5480fd0804fd025af14904b54004b53f04b5241e55040a55241e4137082d150e1508a8092d6e090b0e050078b40088f000a92400a92000a11000a90000a8fc006eb400a85400ca3c00483c002a1c00161c001e18006e1000201000a80854a125548125047b25548121067f21047b215093110f5b0d54a301489301048b01547f01487f01045d0154a0fd5492fd5092fd4892fd048afd4580fd0680fd0480fd5404fd4892f54980f54904f54804f5407ab9155cb50f5cb53758b52458b53704b52440552e1e55540255040a4124403d49043d48043d3f043d65023d0b2a1d151e1d3f041d0b021d0f4019150e15100e153758113f041154a20954a009489209518009498009487e09045c0965a005151e05008018004018001e1800101800101000162000161c001604005890005c3c002a2c002a1c005c08005a08007ab80078b4006eb0005cb0005ab00058ac00a85400405400403c0020180052ae007ab8005298005a90005890004880004854004840002a40002a3c006e1c001e18007a10006e10004810007a08006e08005c08001e08004c9300a92400a12400a110009300008b0000a0fc0090fc008af4007eb400609800488000345400923c00903c007e3c00403c007e1c006e1c00201c001e1c008010007e1000a80800a008008008007e08000e08000e0400366b00a94400a34000932000a11400a3000093000091000092fc0090fc0092f40092f00064c00092b400386c00385c00923c00901800a20800920800900800ca0400a20400a004001004008f26008f220068cb002a5e00a94400cb4000a94000a34000a12400932000a11400931000cb0c00910c008f0800a90000a300009300009100008b0000a0fc0092fc0090fc008afc0080fc0092f40090f4008af40080f40092f00088f0006ad00064c00080b8007ab80092b40086b4007eb40078b4006eb4005cb4005cb0005ab00058ac006098005298005a9000589000488000386c00385c00a85400405400345400a840002a4000ca3c00923c00903c007e3c002a3c00203c002a2c00a820002020001620007e1c006e1c00201c001e1c00161c009018004018002018001e18001018000e14009210009010008a10008010007e10007a10006e10005c10005a10005810004810001610001010000a1000a20800a008009208009008008008007e08007a08007808006e08005c08005a08001e08000e0800080800ca0400a80400a20400a004001e04001004000e04000c04000a04000804001e42 7 55)))))))))))))))))))))))))))))))))
private lemma ok_G23_L1_R1 : ckA 10 32 1 8 103 Q_G23_L1_R1 T_G23_L1_R1 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e ha1 hc hce hre hen hem full x y x' y' hxy hxy'
  subst hc
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rcases (show e = n - 2 ∨ e = n - 3 by omega) with hr0 | hr1
    · have Y := lay_of (n := n) (Z := 8) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (E := 7) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G23_L0_R0
    · have Y := lay_of (n := n) (Z := 9) (f := 16) (l := [0, 1, 2, 3, 4, e - 2, e - 1, e, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (E := 7) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G23_L0_R1
  · rcases (show e = n - 2 ∨ e = n - 3 by omega) with hr0 | hr1
    · have Y := lay_of (n := n) (Z := 9) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (E := 8) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G23_L1_R0
    · have Y := lay_of (n := n) (Z := 10) (f := 32) (l := [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (E := 8) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G23_L1_R1
