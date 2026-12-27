import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
The opposite pairs (a, a + 3) and (a + 2, e - 1) cannot coexist for a <= 1 and a + 7 < e < n - 1,
for all n >= 10. Each layout of cells is refuted by kernel-checked propagation certificates; the wide
gap between a + 4 and e - 1 is closed by monotone rules along the gap, each proved by one-cell steps.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1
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

def pidx (A q : ℕ) : ℕ := 2 * (bif Nat.beq (ei q 4) A then 0 else 1) + (bif b1 q 0 then 0 else 1)

def bad (S A pmCode q c : ℕ) : Bool :=
  bif b1 q 1 then
    Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) ||
    !b1 pmCode (4 * pidx A q + c)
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

def addRm : List (ℕ × ℕ) → ℕ → ℕ
  | [], rm => rm
  | (p, mask) :: rest, rm => addRm rest (aw rm p mask)

def addSt : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], st => st
  | (a, b, t) :: rest, st => addSt rest (wr st a b (Nat.shiftLeft 1 t))

structure Rr where
  dir : Bool
  s : Bool
  u : ℕ
  v : ℕ
  g1 : ℕ
  g2 : ℕ
  t : ℕ
  sh : Bool
  qi : ℕ

def tk (r : Rr) (k : ℕ) : ℕ := bif r.sh then 3 * k + 2 else r.t

def sc (r : Rr) (q : ℕ) : Bool := !b1 q 1 && (!Bool.xor (b1 q 0) r.s && (Nat.beq (ei q 4) r.u && Nat.beq (ei q 8) r.v))
def fx (A : ℕ) (r : Rr) (q : ℕ) : Bool := b1 q 1 && Nat.beq (pidx A q) r.qi
def mv (r : Rr) (le : Bool) (q q' t t' : ℕ) : Bool :=
  sc r q && (sc r q' && (Nat.beq t (tk r (ei q 12)) && (Nat.beq t' (tk r (ei q' 12)) &&
    (bif le then Nat.ble r.g1 (ei q 12) && (Nat.ble (ei q 12) (ei q' 12) && Nat.ble (ei q' 12) r.g2)
      else Nat.ble r.g1 (ei q' 12) && (Nat.ble (ei q' 12) (ei q 12) && Nat.ble (ei q 12) r.g2)))))

def exR (Z A Q : ℕ) (r : Rr) (a b t p q s : ℕ) : Bool :=
  Nat.blt r.g2 Z && ((Nat.beq b q && (fx A r (cd Q b) && mv r r.dir (cd Q a) (cd Q p) t s)) ||
    (Nat.beq a p && (fx A r (cd Q a) && mv r (!r.dir) (cd Q b) (cd Q q) t s)))

def exList (Z A Q : ℕ) (rl : List Rr) (a b t p q s : ℕ) : Bool := rl.any fun r => exR Z A Q r a b t p q s

def ckA (Z f A C E pmCode P Q : ℕ)
    (rmX : List (ℕ × ℕ)) (stX : List (ℕ × ℕ × ℕ)) (rlX : List Rr) (T : Tr) : Bool :=
  Nat.ble P 128 && (allb P (fun p => okc Z A C E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S A pmCode (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A C E Q) (exList Z A Q rlX) T (addSt stX 0) (addRm rmX rm))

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


def PmFor (M a c e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  b1 M (4 * 0 + (lt fx (2 * a + 2) + 2 * lt fx (2 * c + 2))) = true ∧
  b1 M (4 * 1 + (lt fy (2 * a + 2) + 2 * lt fy (2 * c + 2))) = true ∧
  b1 M (4 * 2 + (lt fx' (2 * (c - 1) + 2) + 2 * lt fx' (2 * (e - 1) + 2))) = true ∧
  b1 M (4 * 3 + (lt fy' (2 * (c - 1) + 2) + 2 * lt fy' (2 * (e - 1) + 2))) = true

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
    (hfix : b1 pmCode (4 * pidx A q + (lt g (2 * i + 2) + 2 * lt g (2 * j + 2))) = true) :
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
    · rw [hfix]; rfl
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
    (kE : κ (E - 1) = e - 1 ∧ κ E = e)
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

def HasCode {N : ℕ} (n : ℕ) (b : Fin N → ℕ → Bool) (κ : ℕ → ℕ) (A C : ℕ) (x y x' y' : Fin N) (q : ℕ) (z : Fin N) (m : ℕ) : Prop :=
  if b1 q 1 then
    if ei q 4 = A then
      if b1 q 0 then z = x ∧ m = lt (b x) (2 * κ A + 2) + 2 * lt (b x) (2 * κ C + 2)
      else z = y ∧ m = lt (b y) (2 * κ A + 2) + 2 * lt (b y) (2 * κ C + 2)
    else
      if b1 q 0 then z = x' ∧ m = lt (b x') (2 * κ (C - 1) + 2) + 2 * lt (b x') (2 * κ (ei q 8) + 2)
      else z = y' ∧ m = lt (b y') (2 * κ (C - 1) + 2) + 2 * lt (b y') (2 * κ (ei q 8) + 2)
  else
    Wc n (b z) (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)) ∧
    m = lt (b z) (2 * κ (ei q 4) + 1) + 2 * lt (b z) (2 * κ (ei q 8) + 1) + 4 * lt (b z) (2 * κ (ei q 12) + 1)

lemma ps_val {n Z : ℕ} {κ : ℕ → ℕ} {t e r : ℕ} (ht : t = 3 * e + 1 + r) (hr : r < 3) (he : e < Z) :
    ps n Z κ t = 2 * κ e + 1 + r := by
  subst ht; exact ps_c e r hr he

lemma hc_std {N n A C q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    {s : Bool} {u v k : ℕ}
    (h : b1 q 1 = false ∧ b1 q 0 = s ∧ ei q 4 = u ∧ ei q 8 = v ∧ ei q 12 = k)
    (hc : HasCode n b κ A C x y x' y' q z m) : Wc n (b z) s (κ u) (κ v) (κ k) := by
  simp only [HasCode, h.1, Bool.false_eq_true, ↓reduceIte, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] at hc
  exact hc.1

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


def Zd (K : ℕ) (d : Fin N → Fin N → ℕ) (dir : Bool) (p q : Fin N) (t : ℕ) : Bool :=
  if dir then Zo K (d p q) t else Zo K (d q p) t

def tv (T : ℕ) (sh : Bool) (k : ℕ) : ℕ := if sh then 2 * k + 2 else T

/-- Monotone rule along a gap `lo .. hi` of the free cell of a class. -/
def Ru (n : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (dir s : Bool) (U V lo hi T : ℕ) (sh : Bool) (q : Fin N) : Prop :=
  ∀ k₁ k₂ p₁ p₂, lo ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ hi → Wc n (b p₁) s U V k₁ → Wc n (b p₂) s U V k₂ → p₁ ≠ q → p₂ ≠ q →
    Zd (2 * n - 1) d dir p₁ q (tv T sh k₁) = true → Zd (2 * n - 1) d dir p₂ q (tv T sh k₂) = true

def pq (x y x' y' : Fin N) (i : ℕ) : Fin N := if i = 0 then x else if i = 1 then y else if i = 2 then x' else y'

def RuOK (n : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (κ : ℕ → ℕ) (Z : ℕ) (x y x' y' : Fin N) (r : Rr) : Prop :=
  Ru n d b r.dir r.s (κ r.u) (κ r.v) (κ r.g1) (κ r.g2) (ps n Z κ r.t) r.sh (pq x y x' y' r.qi)

lemma Zd_rev (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    {p q : Fin N} (h : p ≠ q) (dir : Bool) (t : ℕ) :
    Zd (2 * n - 1) d (!dir) p q t = !(Zd (2 * n - 1) d dir p q t) := by
  cases dir
  · simp only [Zd, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    exact Zo_rev (rev q p h.symm) (bd _ _ h.symm) (bd _ _ h)
  · simp only [Zd, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    exact Zo_rev (rev p q h) (bd _ _ h) (bd _ _ h.symm)

lemma hc_pq {A C q m : ℕ} {κ : ℕ → ℕ} {x y x' y' z : Fin N} (h : b1 q 1 = true)
    (hc : HasCode n b κ A C x y x' y' q z m) : z = pq x y x' y' (pidx A q) := by
  unfold HasCode at hc
  rw [if_pos h] at hc
  unfold pidx
  by_cases h4 : ei q 4 = A
  · rw [if_pos h4] at hc
    rw [show Nat.beq (ei q 4) A = true by rw [h4]; exact Nat.beq_refl A]
    cases h0 : b1 q 0 <;> simp [h0] at hc <;> simp [pq, hc.1]
  · rw [if_neg h4] at hc
    rw [show Nat.beq (ei q 4) A = false from beqf.mpr h4]
    cases h0 : b1 q 0 <;> simp [h0] at hc <;> simp [pq, hc.1]

lemma Lay.mono {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {i j : ℕ} (h : i ≤ j) (hj : j < Z) : κ i ≤ κ j := by
  rcases Nat.eq_or_lt_of_le h with e | l
  · rw [e]
  · exact (Y.inj l hj).le

lemma mv_ok {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    {A C : ℕ} {x y x' y' : Fin N} {r : Rr} (hr : RuOK n d b κ Z x y x' y' r) (hg : r.g2 < Z) {q q' t t' m m' : ℕ}
    (D : Bool) (h : mv r (!Bool.xor D r.dir) q q' t t' = true) {z z' w : Fin N} (hw : w = pq x y x' y' r.qi)
    (h1 : z ≠ w) (h2 : z' ≠ w) (c : HasCode n b κ A C x y x' y' q z m) (c' : HasCode n b κ A C x y x' y' q' z' m')
    (hz : Zd (2 * n - 1) d D z w (ps n Z κ t) = true) : Zd (2 * n - 1) d D z' w (ps n Z κ t') = true := by
  subst hw
  simp only [mv, sc, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1', b2, b3, b4⟩, t1, t2, hk⟩ := h
  have s1 : b1 q 0 = r.s := by revert a2; cases b1 q 0 <;> cases r.s <;> decide
  have s2 : b1 q' 0 = r.s := by revert b2; cases b1 q' 0 <;> cases r.s <;> decide
  have w1 := hc_std ⟨a1, s1, a3, a4, rfl⟩ c
  have w2 := hc_std ⟨b1', s2, b3, b4, rfl⟩ c'
  have tt : ∀ k, k ≤ r.g2 → ps n Z κ (tk r k) = tv (ps n Z κ r.t) r.sh (κ k) := by
    intro k hk
    unfold tk tv
    cases r.sh
    · rfl
    · have := ps_c (n := n) (Z := Z) (κ := κ) k 1 (by omega) (by omega)
      simpa using this
  have rl : ∀ D : Bool, Zd (2 * n - 1) d (!D) z (pq x y x' y' r.qi) (ps n Z κ t) = !(Zd (2 * n - 1) d D z (pq x y x' y' r.qi) (ps n Z κ t)) :=
    fun D => Zd_rev bd rev h1 D _
  have rl' : ∀ D : Bool, Zd (2 * n - 1) d (!D) z' (pq x y x' y' r.qi) (ps n Z κ t') = !(Zd (2 * n - 1) d D z' (pq x y x' y' r.qi) (ps n Z κ t')) :=
    fun D => Zd_rev bd rev h2 D _
  by_cases hD : D = r.dir
  · subst hD
    rw [Bool.xor_self, Bool.not_false, cond_true] at hk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    rw [t1, tt _ (by omega)] at hz
    rw [t2, tt _ k3]
    exact hr _ _ _ _ (Y.mono k1 (by omega)) (Y.mono k2 (by omega)) (Y.mono k3 hg) w1 w2 h1 h2 hz
  · have hD' : D = !r.dir := by revert hD; cases D <;> cases r.dir <;> decide
    subst hD'
    rw [show (!Bool.xor (!r.dir) r.dir) = false by cases r.dir <;> rfl, cond_false] at hk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    rw [rl, Bool.not_eq_true'] at hz
    rw [rl', Bool.not_eq_true']
    by_contra g
    rw [Bool.not_eq_false, t2, tt _ (by omega)] at g
    rw [t1, tt _ k3] at hz
    have := hr _ _ _ _ (Y.mono k1 (by omega)) (Y.mono k2 (by omega)) (Y.mono k3 hg) w2 w1 h2 h1 g
    rw [this] at hz; cases hz

lemma exR_ok {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    {A C Q u v t p q s : ℕ} {x y x' y' : Fin N} {r : Rr} (hr : RuOK n d b κ Z x y x' y' r)
    (h : exR Z A Q r u v t p q s = true) {z₁ z₂ z₃ z₄ : Fin N} {m₁ m₂ m₃ m₄ : ℕ} (n1 : z₁ ≠ z₂) (n2 : z₃ ≠ z₄)
    (e1 : u = p → z₁ = z₃) (e2 : v = q → z₂ = z₄)
    (c1 : HasCode n b κ A C x y x' y' (cd Q u) z₁ m₁) (c2 : HasCode n b κ A C x y x' y' (cd Q v) z₂ m₂)
    (c3 : HasCode n b κ A C x y x' y' (cd Q p) z₃ m₃) (c4 : HasCode n b κ A C x y x' y' (cd Q q) z₄ m₄)
    (hz : Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true) : Zo (2 * n - 1) (d z₃ z₄) (ps n Z κ s) = true := by
  simp only [exR, fx, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨hg, ⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩⟩ := h
  · have e := e2 h1
    subst e
    have hw := hc_pq h2 c2
    rw [h3] at hw
    have := mv_ok Y bd rev hr hg true (by simpa using h4) hw n1 n2 c1 c3 (by simpa [Zd] using hz)
    simpa [Zd] using this
  · have e := e1 h1
    subst e
    have hw := hc_pq h2 c1
    rw [h3] at hw
    have := mv_ok Y bd rev hr hg false (by simpa using h4) hw n1.symm n2.symm c2 c4 (by simpa [Zd] using hz)
    simpa [Zd] using this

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
    {a c e : ℕ} (hae : a + 2 < c ∧ c + 2 < e) (hen : e < n - 1)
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
    {pmCode : ℕ} (hpm : PmFor pmCode a c e (b x) (b y) (b x') (b y'))
    {P Q : ℕ} {rmX : List (ℕ × ℕ)} {stX : List (ℕ × ℕ × ℕ)} {rlX : List Rr} {T : Tr}
    (hrmX : ∀ p mask, (p, mask) ∈ rmX → p < P ∧ mask < 256 ∧
      ∀ z m, HasCode n b κ A C x y x' y' (cd Q p) z m → mask.testBit m = false)
    (hstX : ∀ u v t, (u, v, t) ∈ stX → u < P ∧ v < P ∧ t < 43 ∧
      ∀ z₁ m₁ z₂ m₂, z₁ ≠ z₂ → HasCode n b κ A C x y x' y' (cd Q u) z₁ m₁ →
        HasCode n b κ A C x y x' y' (cd Q v) z₂ m₂ → Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true)
    (hrlX : ∀ r ∈ rlX, RuOK n d b κ Z x y x' y' r)
    (h : ckA Z f A C E pmCode P Q rmX stX rlX T = true) : False := by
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
  have ex : ∀ r, okc Z A C E r = true → ∃ z m, Mm n Z (SL Z f) A pmCode κ r (b z) m ∧ HasCode n b κ A C x y x' y' r z m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x, _, mm_x Y (i := a) (j := c) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)
            (by rw [pidx, hr1, t0, Nat.beq_refl]; exact hpm.1), ?_⟩
          simp [HasCode, t1, hr1, hr2, t0, kA.1, kA.2.2.1]
        | false =>
          refine ⟨y, _, mm_x Y (i := a) (j := c) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)
            (by rw [pidx, hr1, t0, Nat.beq_refl]; exact hpm.2.1), ?_⟩
          simp [HasCode, t1, hr1, hr2, t0, kA.1, kA.2.2.1]
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        have hne : ei r 4 ≠ A := by omega
        have kE1 : κ (ei r 8 + 1) = e - 1 + 1 := by
          rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x', _, mm_x Y (i := c - 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kC)
            (by rw [hr1, show C - 1 + 1 = C by omega, kA.2.2.1]; omega) (by rw [hr2]; exact kE.1) kE1
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).1
              rw [t0, h']; simp) (isl x') (anti x' 0)
            (by
              rw [pidx, show Nat.beq (ei r 4) A = false from beqf.mpr hne, t0]
              exact hpm.2.2.1), ?_⟩
          simp [HasCode, t1, hr1, hr2, show C - 1 ≠ A by omega, t0, kC, kE.1]
        | false =>
          refine ⟨y', _, mm_x Y (i := c - 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kC)
            (by rw [hr1, show C - 1 + 1 = C by omega, kA.2.2.1]; omega) (by rw [hr2]; exact kE.1) kE1
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).2
              rw [t0, h']; simp) (isl y') (anti y' 0)
            (by
              rw [pidx, show Nat.beq (ei r 4) A = false from beqf.mpr hne, t0]
              exact hpm.2.2.2), ?_⟩
          simp [HasCode, t1, hr1, hr2, show C - 1 ≠ A by omega, t0, kC, kE.1]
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
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) A pmCode κ (cd Q u) (b z) m ∧ HasCode n b κ A C x y x' y' (cd Q u) z m) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M, hc⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => ⟨M, hc⟩⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 Mhc using pick
  have M : ∀ u, u < P → Mm n Z (SL Z f) A pmCode κ (cd Q u) (b (pt u)) (m u) := fun u hu => (Mhc u hu).1
  have HC : ∀ u, u < P → HasCode n b κ A C x y x' y' (cd Q u) (pt u) (m u) := fun u hu => (Mhc u hu).2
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
    · intro u v t p q s hu hv hp hq _ _ huv hpq hex hz
      rw [exList, List.any_eq_true] at hex
      obtain ⟨r, hr, heq⟩ := hex
      exact exR_ok Y bd rev (hrlX r hr) heq huv hpq (fun h => by rw [h]) (fun h => by rw [h]) (HC u hu) (HC v hv) (HC p hp) (HC q hq) hz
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

lemma ne_wc_pair {n N : ℕ} {b : Fin N → ℕ → Bool} {s : Bool} {u v k : ℕ} {p q : Fin N}
    (hn : 1 ≤ n) (hp : Wc n (b p) s u v k) (hq : b q 0 ≠ b q 1) : p ≠ q := by
  rintro rfl
  have h0 := hp.1
  have h1 := hp.2 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.not_lt_zero, decide_false, Bool.xor_false] at h1
  exact hq (h0.trans h1.symm)


structure Cx (n N : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (a c e : ℕ) (x y x' y' : Fin N) : Prop where
  bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)
  rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))
  anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t)
  isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)
  fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true
  hac : a + 2 < c ∧ c + 4 < e
  hen : e < n - 1
  full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨ ({u, v} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, Wc n (b x) s u v k
  hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))
  hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m))

section wrap
variable {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {a c e : ℕ} {x y x' y' : Fin N}

lemma Ru.sub {dir s : Bool} {U V lo hi lo' hi' T T' : ℕ} {sh : Bool} {q : Fin N} (h : Ru n d b dir s U V lo hi T sh q)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) (hT : T' = T) : Ru n d b dir s U V lo' hi' T' sh q := by
  subst hT
  exact fun k₁ k₂ p₁ p₂ a1 a2 a3 => h k₁ k₂ p₁ p₂ (h1.trans a1) a2 (a3.trans h2)

/-- A rule follows from its one-cell steps. -/
theorem mkRu (X : Cx n N d b a c e x y x' y') (hn : 10 ≤ n) {dir s : Bool} {U V lo hi T : ℕ} {sh : Bool} {q : Fin N} (hq : b q 0 ≠ b q 1)
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s U V k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s U V k → Wc n (b p₂) s U V (k + 1) → p₁ ≠ q → p₂ ≠ q →
      Zd (2 * n - 1) d dir p₁ q (tv T sh k) = true → Zd (2 * n - 1) d (!dir) p₂ q (tv T sh (k + 1)) = true → False) :
    Ru n d b dir s U V lo hi T sh q := by
  intro k₁ k₂ p₁ p₂ hk1 hk12 hk2 w1 w2 n1 n2 hz
  have key : ∀ j : ℕ, k₁ + j ≤ hi → ∀ p₂, Wc n (b p₂) s U V (k₁ + j) → p₂ ≠ q →
      Zd (2 * n - 1) d dir p₂ q (tv T sh (k₁ + j)) = true := by
    intro j
    induction j with
    | zero =>
      intro _ p₂ w2 _
      have := wc_uniq X.bd X.rev X.anti X.fit w1 w2
      subst this; exact hz
    | succ j ih =>
      intro hj p₂ w2 n2
      obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
      have npm : pm ≠ q := ne_wc_pair (by omega) hpm hq
      have hprev := ih (by omega) pm hpm npm
      by_contra g
      refine step (k₁ + j) (by omega) (by omega) pm p₂ hpm w2 npm n2 hprev ?_
      rw [Zd_rev X.bd X.rev n2, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr g
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  exact key j hk2 p₂ w2 n2

/-- Initial orders of a step certificate: points 0, 1 are the moving points, point 2 is the pair point. -/
def ini (r : Rr) (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  bif r.dir then [(0, 2, tk r k), (2, 1, tk r (k + 1))] else [(2, 0, tk r k), (1, 2, tk r (k + 1))]

def iniOk (Z A P Q : ℕ) (r : Rr) (k : ℕ) : Bool :=
  Nat.blt 2 P && (Nat.blt (k + 1) Z && (sc r (cd Q 0) && (sc r (cd Q 1) && (Nat.beq (ei (cd Q 0) 12) k &&
    (Nat.beq (ei (cd Q 1) 12) (k + 1) && (fx A r (cd Q 2) && (Nat.blt (tk r k) 43 && Nat.blt (tk r (k + 1)) 43)))))))

def AllR (P : Rr → Prop) : List Rr → Prop
  | [] => True
  | r :: t => P r ∧ AllR P t

lemma AllR.nl {P : Rr → Prop} : AllR P [] := trivial
lemma AllR.cs {P : Rr → Prop} {r : Rr} {t : List Rr} (h : P r) (h' : AllR P t) : AllR P (r :: t) := ⟨h, h'⟩

lemma AllR.mem {P : Rr → Prop} : ∀ {l : List Rr}, AllR P l → ∀ r ∈ l, P r
  | [], _, r, h => by simp at h
  | a :: t, h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | h'
    · exact h.1
    · exact h.2.mem r h'

theorem closeB (X : Cx n N d b a c e x y x' y') {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {A C E : ℕ}
    (hAE : A + 2 < C ∧ C + 2 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ C = c ∧ κ (C + 1) = c + 1)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e) (kC : κ (C - 1) = c - 1) {M : ℕ} (hpm : PmFor M a c e (b x) (b y) (b x') (b y'))
    {P Q : ℕ} {rl : List Rr} {T : Tr} (hrl : AllR (RuOK n d b κ Z x y x' y') rl)
    (h : ckA Z f A C E M P Q [] [] rl T = true) : False :=
  close Y X.bd X.rev X.tri X.anti X.isl X.fit ⟨X.hac.1, by have := X.hac.2; omega⟩ X.hen X.full X.hxy X.hxy' ⟨hAE.1, hAE.2.1⟩ hAE.2.2
    kA kE kC hpm (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) hrl.mem h

theorem closeS (X : Cx n N d b a c e x y x' y') {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {A C E : ℕ}
    (hAE : A + 2 < C ∧ C + 2 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ C = c ∧ κ (C + 1) = c + 1)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e) (kC : κ (C - 1) = c - 1) {M : ℕ} (hpm : PmFor M a c e (b x) (b y) (b x') (b y'))
    {P Q : ℕ} {rl : List Rr} {T : Tr} (r : Rr) (k : ℕ) (hrl : AllR (RuOK n d b κ Z x y x' y') rl)
    (h : (iniOk Z A P Q r k && ckA Z f A C E M P Q [] (ini r k) rl T) = true)
    {p₁ p₂ q : Fin N} (hq : q = pq x y x' y' r.qi)
    (w1 : Wc n (b p₁) r.s (κ r.u) (κ r.v) (κ k)) (w2 : Wc n (b p₂) r.s (κ r.u) (κ r.v) (κ (k + 1))) (n1 : p₁ ≠ q) (n2 : p₂ ≠ q)
    (z1 : Zd (2 * n - 1) d r.dir p₁ q (tv (ps n Z κ r.t) r.sh (κ k)) = true)
    (z2 : Zd (2 * n - 1) d (!r.dir) p₂ q (tv (ps n Z κ r.t) r.sh (κ (k + 1))) = true) : False := by
  rw [Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  simp only [iniOk, fx, sc, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hi
  obtain ⟨hP, hk, ⟨a1, a2, a3, a4⟩, ⟨b1', b2, b3, b4⟩, i1, i2, ⟨f1, f2⟩, t1, t2⟩ := hi
  have s1 : b1 (cd Q 0) 0 = r.s := by revert a2; cases b1 (cd Q 0) 0 <;> cases r.s <;> decide
  have s2 : b1 (cd Q 1) 0 = r.s := by revert b2; cases b1 (cd Q 1) 0 <;> cases r.s <;> decide
  have tt : ∀ j, j < Z → ps n Z κ (tk r j) = tv (ps n Z κ r.t) r.sh (κ j) := by
    intro j hj
    unfold tk tv
    cases r.sh
    · rfl
    · have := ps_c (n := n) (Z := Z) (κ := κ) j 1 (by omega) hj
      simpa using this
  have g0 : ∀ z m, HasCode n b κ A C x y x' y' (cd Q 0) z m → z = p₁ := fun z m hc =>
    wc_uniq X.bd X.rev X.anti X.fit (hc_std ⟨a1, s1, a3, a4, i1⟩ hc) w1
  have g1 : ∀ z m, HasCode n b κ A C x y x' y' (cd Q 1) z m → z = p₂ := fun z m hc =>
    wc_uniq X.bd X.rev X.anti X.fit (hc_std ⟨b1', s2, b3, b4, i2⟩ hc) w2
  have g2 : ∀ z m, HasCode n b κ A C x y x' y' (cd Q 2) z m → z = q := fun z m hc => by
    rw [hq, ← f2]; exact hc_pq f1 hc
  rw [← tt _ (by omega)] at z1
  rw [← tt _ hk] at z2
  refine close Y X.bd X.rev X.tri X.anti X.isl X.fit ⟨X.hac.1, by have := X.hac.2; omega⟩ X.hen X.full X.hxy X.hxy' ⟨hAE.1, hAE.2.1⟩ hAE.2.2
    kA kE kC hpm (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) hrl.mem h
  unfold ini at hm
  cases hd : r.dir with
  | true =>
    rw [hd] at hm z1 z2
    simp only [cond_true, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨by omega, hP, t1, fun z₁ m₁ z₂ m₂ _ c1 c2 => ?_⟩
      rw [g0 _ _ c1, g2 _ _ c2]; simpa [Zd] using z1
    · refine ⟨hP, by omega, t2, fun z₁ m₁ z₂ m₂ _ c1 c2 => ?_⟩
      rw [g2 _ _ c1, g1 _ _ c2]; simpa [Zd] using z2
  | false =>
    rw [hd] at hm z1 z2
    simp only [cond_false, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨hP, by omega, t1, fun z₁ m₁ z₂ m₂ _ c1 c2 => ?_⟩
      rw [g2 _ _ c1, g0 _ _ c2]; simpa [Zd] using z1
    · refine ⟨by omega, hP, t2, fun z₁ m₁ z₂ m₂ _ c1 c2 => ?_⟩
      rw [g1 _ _ c1, g2 _ _ c2]; simpa [Zd] using z2

end wrap

/-- Some point has the class (s, U, V, k) for each k of a wide gap. -/
lemma Cx.gp {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {a c e : ℕ} {x y x' y' : Fin N} (X : Cx n N d b a c e x y x' y')
    (s : Bool) {U V lo hi : ℕ} (h : U < V ∧ V < n - 1 ∧ hi < n - 1 ∧ (U < lo ∨ hi < U) ∧ (V < lo ∨ hi < V) ∧ c < lo ∧ (hi < e ∨ e < lo))
    (h' : ((U = a ∨ U = a + 1 ∨ U = c ∨ U = c + 1) ∧ (V = a ∨ V = a + 1 ∨ V = c ∨ V = c + 1)) ∨
      ((U = c - 1 ∨ U = c - 1 + 1 ∨ U = e - 1 ∨ U = e - 1 + 1) ∧ (V = c - 1 ∨ V = c - 1 + 1 ∨ V = e - 1 ∨ V = e - 1 + 1))) :
    ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s U V k := by
  intro k h1 h2
  have hac := X.hac
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  refine X.full s U V k g1 g2 (by omega) (by omega) (by omega) ?_ ?_
  · rcases h' with h' | h'
    · left
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact h'.1
      · exact h'.2
    · right
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact h'.1
      · exact h'.2
  · intro h
    have hk : k ∈ ({a, c, e} : Finset ℕ) := (by rw [← h.2]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega

theorem cB {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {a c e : ℕ} {x y x' y' : Fin N} (X : Cx n N d b a c e x y x' y')
    {Z f A C E M P Q : ℕ} {rl : List Rr} {T : Tr} (hpm : PmFor M a c e (b x) (b y) (b x') (b y'))
    (h : ckA Z f A C E M P Q [] [] rl T = true) (l : List ℕ)
    (hrl : AllR (RuOK n d b (fun e => l.getD e 0) Z x y x' y') rl)
    (hl : l.length = Z := by rfl) (hZ : 0 < Z ∧ Z ≤ 14 := by omega) (g : Gd l f := by simp [Gd] <;> omega)
    (h0 : l.getD 0 0 = 0 := by rfl) (h1 : l.getD (Z - 1) 0 + 2 = n := by simp <;> omega)
    (hAE : A + 2 < C ∧ C + 2 < E ∧ E < Z := by omega)
    (kA : l.getD A 0 = a ∧ l.getD (A + 1) 0 = a + 1 ∧ l.getD C 0 = c ∧ l.getD (C + 1) 0 = c + 1 := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (kE : l.getD (E - 1) 0 = e - 1 ∧ l.getD E 0 = e := by exact ⟨rfl, rfl⟩) (kC : l.getD (C - 1) 0 = c - 1 := by rfl) : False :=
  closeB X (lay_of hl hZ g h0 h1) hAE kA kE kC hpm hrl h

theorem cS {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {a c e : ℕ} {x y x' y' : Fin N} (X : Cx n N d b a c e x y x' y')
    {Z f A C E M P Q : ℕ} {rl : List Rr} {T : Tr} {r : Rr} {k : ℕ} (hpm : PmFor M a c e (b x) (b y) (b x') (b y'))
    (h : (iniOk Z A P Q r k && ckA Z f A C E M P Q [] (ini r k) rl T) = true) (l : List ℕ)
    (hrl : AllR (RuOK n d b (fun e => l.getD e 0) Z x y x' y') rl) {p₁ p₂ : Fin N}
    (w1 : Wc n (b p₁) r.s (l.getD r.u 0) (l.getD r.v 0) (l.getD k 0))
    (w2 : Wc n (b p₂) r.s (l.getD r.u 0) (l.getD r.v 0) (l.getD (k + 1) 0)) (n1 : p₁ ≠ pq x y x' y' r.qi) (n2 : p₂ ≠ pq x y x' y' r.qi)
    (z1 : Zd (2 * n - 1) d r.dir p₁ (pq x y x' y' r.qi) (tv (ps n Z (fun e => l.getD e 0) r.t) r.sh (l.getD k 0)) = true)
    (z2 : Zd (2 * n - 1) d (!r.dir) p₂ (pq x y x' y' r.qi) (tv (ps n Z (fun e => l.getD e 0) r.t) r.sh (l.getD (k + 1) 0)) = true)
    (hl : l.length = Z := by rfl) (hZ : 0 < Z ∧ Z ≤ 14 := by omega) (g : Gd l f := by simp [Gd] <;> omega)
    (h0 : l.getD 0 0 = 0 := by rfl) (h1 : l.getD (Z - 1) 0 + 2 = n := by simp <;> omega)
    (hAE : A + 2 < C ∧ C + 2 < E ∧ E < Z := by omega)
    (kA : l.getD A 0 = a ∧ l.getD (A + 1) 0 = a + 1 ∧ l.getD C 0 = c ∧ l.getD (C + 1) 0 = c + 1 := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (kE : l.getD (E - 1) 0 = e - 1 ∧ l.getD E 0 = e := by exact ⟨rfl, rfl⟩) (kC : l.getD (C - 1) 0 = c - 1 := by rfl) : False :=
  closeS X (lay_of hl hZ g h0 h1) hAE kA kE kC hpm r k hrl h rfl w1 w2 n1 n2 z1 z2

/-- The boxes in the list cover all modes of the four pair points. -/
def cvL (L : List ℕ) : Bool :=
  allb 4 fun i => allb 4 fun j => allb 4 fun k => allb 4 fun l =>
    L.any fun M => b1 M (4 * 0 + i) && (b1 M (4 * 1 + j) && (b1 M (4 * 2 + k) && b1 M (4 * 3 + l)))

lemma cvL_ok {L : List ℕ} (h : cvL L = true) {i j k l : ℕ} (hi : i < 4) (hj : j < 4) (hk : k < 4) (hl : l < 4) :
    ∃ M ∈ L, b1 M (4 * 0 + i) = true ∧ b1 M (4 * 1 + j) = true ∧ b1 M (4 * 2 + k) = true ∧ b1 M (4 * 3 + l) = true := by
  have h := allb_spec (allb_spec (allb_spec (allb_spec h i hi) j hj) k hk) l hl
  obtain ⟨M, hM, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  exact ⟨M, hM, h⟩

variable {n N e : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y x' y' : Fin N}

lemma lt_lt2 (f : ℕ → Bool) (s t : ℕ) : lt f s + 2 * lt f t < 4 := by
  have := lt_lt f s
  have := lt_lt f t
  omega

private theorem ok_a0r0_all :
    ckA 9 32 0 3 8 65535 51 0x873167315731743187216821672148214721832173218411831173111821172184017301430108210721240123014101310187306830583084308720682048208320732084108310731018208400830073004300082024002300410031000722072303020303 [] [] [] (.M 0 0 3 1 (.M 0 0 9 15 (.M 0 0 19 15 (.M 0 0 26 85 (.LM 48 0x4e84274a85274485004484004404004e04004e942756950056942b52952b5095274295274c85004c84004c040052980052940056a40056a0005aaf005cb4005c0c00160c001e2c00243c002c4800640c0064c4002e580060c600305f0060bc005ea0005094004c84004a84003260004208003208002a0800408600569c004e98004e88004070003868002a50002652 33) (.L 40 0x1a162100342c0034201a002d1a1e211a0621001e2000100c00340c00160c003400001600001e2c00243c00160c002c4800640c0064c4002e580060c600305f0060bc005ea0005094004a84003260004208003208002a08004086004074003a6c002a5000343c00162000360000340000160000265200122e 8 26)) (.LM 29 0x2028101c29101829001828001800002000002038102639002638132439132239101439101e29001e00002644002438002238001e28001c2800140c00100c001a2300243c00243400264800264000203c00203000122a 10)) (.LM 6 0xa04000804000e14000c1000121c001218 1)) (.LM 23 0x3600003400003a6c003868004074004070004283004a84004208003e08003c0800487f00467b00509400529000508c0056a40054a0005aaf0058ab005cb4005cb0005c0c 0)) = true := by decide +kernel

private lemma bx_a0r0_all (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e = n - 2) (hpm : PmFor 65535 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r0_all [0, 1, 2, 3, 4, 5, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a0r1_all :
    ckA 10 32 0 3 8 65535 72 0x973187316731573174319821972187216821672148214721832173218411931183117311182117219401840193017301430108210721240123014101310121019830973087306830583084309820972087206820672048204720832073209410841093108310731043101820172024109400840093008300730043000820072024002300410031000722072303020303 [] [] [] (.M 0 0 3 1 (.M 0 0 10 15 (.M 0 0 12 170 (.M 0 0 28 15 (.M 0 0 41 85 (.L 579 0x2b32210056200032202b522119522100522029002100520000520c192ca5197c5929822129820d0082a4007c58412ca5412aa53e82590082580082544106a54106594100593e0059410655410055007c6400520c002c0c002a0c008200007c003e24654100593e005941005529100d16100d15100d16000d15000d4110013e1001031001008220007c2000100c002223003258003248003244003220007c64005264003664003a6f004a741d4295256285004274006294006284004a8400427c313c95253c8521647d21647900647c0064780062781f40c91e40c9325a8132627d314c7d323c7d313c7d326279314c790064b40062980062781e3ec5320ab531409931407d2d0215006284006280005a14005a043102853102812d02152d4005004204004004216e05206e05006e84006e803770853770813842810070843876853876813b4281007684210ced004218384e85210819214e1100709c004e1038089d270a11006484006ec8004e14210aed370ac9276415216415006414326215276215276211310a114110013e1001006214001000316615411a01081a01008234001a20007614006614004e144110593e10593e0059411035292c210d2c213b6e15370215330215320215310215270215082c013e1a01007c34002c20006e14000a044110593e10594118353e18353e8031161821312015370215310215310211052005000804004c78004a740062400082300080300018200020140070100020100020043204b5310481264a79263e79253c75411055310841411031401031292a21162a210d2a210c2a21100815100c11100c05200405082a01004a84004a78006294004c94004c7c004c08004008000c04002a200076180020180064080062082762e12604c50402c50104b538029d310481010481411055160035151621102619316409326209376205026205002618002010000c100008040076e0006ec40064c400629c006298006210006208007004006e04006604006404006204004e04000a04006614006414002014002640002c30002a2c002c00002a4f002c54002c4816124916120d002c240812a50800a5081259292a25162a2529002515122100122115000d092a01031201002a24001200316699150035161a25150025161a0d15000d091a01031a01005200002c00002a00001a00006698001a24001a0c2604cd4016310d06250d840d3360093260093266050260050066040066c80066c00064c000843400802c0060043372c13272c10172c13272b50172b53960b50560b542183540163140842d0072c000843400843000842c006014396cc1056cc142163541163542163141163142822d40822d0072cc0072d800822c006c14397ad9057ad941062d007ad800160c005a080572ed056eed3b7ae53b6ee1397ad9057ad93d76d93d74d93960d90560d9396ec1056ec1396eb5056eb53760b53260b50160b5253e85203e793e16651518354106354206314106313e102d42062d1524250d06253e82210d16210c16210d180d0b180d2d60090812010070dc006ec4006ec000709c006e84006e14007010007004006e04006ee20076e00076dc0076d8007684007aec007ae8007ef70080fc0080f8002a000012000085040085000082f8003248002a4800242400840c00820c002a0c00180c00120c00100c008220008020008e0c00820c008f18008d140085000083000082f80080f8007ef8007c200060040089160078fa00890c0086e80078e80076d80074d8006ec0006cc00066c00064c0006208006008004e08004c08004208004008005ec2008f18008d1400890c0085040085000083000080fc0082f80080f8007ef8007aec0086e8007ae80078e8007ae40076e40076e00076dc0072dc0070dc0076d80074d80072d80072cc0072c8006ec80066c80070c4006ec40066c40064c4006ec0006cc00066c00064c00064b40060b4005eac0056a400709c00649c00629c006298006294004c94007684006e84006484004e84004a84005a80004c80004280004c7c004a7c00427c00407c004a78004078003e78004274003c74005664005264003664005258003258005254002c54007c48003248002c48002a48003244002640002c34002a34008430002c30002a30001a3000842c00822c00802c00322c002a2c001a2c00182c002a24002424001a24008220008020007c20003220001a20001820001620001220007618002018007a14007614007214006e14006c14006614006414002014007010006210004e10000c10000a10008e0c00840c00820c00180c00160c00120c00100c006008005a08004e08004c08004208004008007204007004006e04006604006404006204000c04000a04000804005200002c00002a00001a0000387a00143600143200142e 8 43) (.L 59 0x291a250052340052240950a52900352906250050240052a000520c005200001a00001a24001a0c0d06250d840d00843442183500843042163142822d00822c41062d00160c0b180d00850400840c00180c00120c008e0c00820c008f18008d140083000080f80089160078fa00890c0086e80078e80074d8006cc0006008004208004008005ec2005eb00058a800427c00407c003e78001a3000182c00180c005400005200001a0000387a00143600142e 9 41)) (.LM 34 0x2e2c17282d171c2d001c2c001e38001e0000300000305c002e501738510038501c34511c3251171651172a2d002c00003864002c54003450003250002a2c00282c00160c00120c00242700345400344800386800385c002e54002e38001a0000143600142e 11)) (.LM 17 0x4e08004c08004208004008004e94004c94004a9000427c00407c003e7800469200387a004688004468003868003454002a30 2)) (.LM 6 0xa04000804000e14000c1000141c001418 1)) (.LM 24 0x54000052000058a80056a4005eb0005eac0060bf006cc0006008005c08005a08006abb0068b70074d80076d40074d0007aec0078e8007ef7007cf30080fc0080f800830000820c 0)) = true := by decide +kernel

private lemma bx_a0r1_all (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e = n - 3) (hpm : PmFor 65535 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r1_all [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a0r2_1012 :
    (iniOk 9 0 9 0x731143112311310103020303052283017301 ⟨true, true, 0, 3, 7, 8, 0, false, 3⟩ 7 && ckA 9 80 0 3 6 16914 9 0x731143112311310103020303052283017301 [] (ini ⟨true, true, 0, 3, 7, 8, 0, false, 3⟩ 7) [] (.L 14 0x80009001008000008080209000209001004000e22000e18001000000200000c14000208000210000a0c 2 8)) = true ∧
    (iniOk 10 0 10 0x7311431123119301310103020303052283017301 ⟨true, true, 0, 3, 7, 9, 0, false, 3⟩ 7 && ckA 10 336 0 3 6 16914 10 0x7311431123119301310103020303052283017301 [] (ini ⟨true, true, 0, 3, 7, 9, 0, false, 3⟩ 7) [] (.L 15 0x90009001208000008090209000209001204001026000c0700101c001200000200000e14000208000c10000a0c 2 9)) = true ∧
    (iniOk 11 0 11 0xa7308730683048208320182008200722072368205820 ⟨true, false, 2, 8, 5, 6, 0, true, 2⟩ 5 && ckA 11 528 0 3 8 16914 11 0xa7308730683048208320182008200722072368205820 [] (ini ⟨true, false, 2, 8, 5, 6, 0, true, 2⟩ 5) [] (.L 16 0x80009001008000008080209000209001000001220001427000e02001004000200000e18000c14000a1000080c001408 2 8)) = true ∧
    (iniOk 12 0 12 0xb83098307930693049209320192009200822082369205920 ⟨true, false, 2, 9, 5, 7, 0, true, 2⟩ 5 && ckA 12 1104 0 3 9 16914 12 0xb83098307930693049209320192009200822082369205920 [] (ini ⟨true, false, 2, 9, 5, 7, 0, true, 2⟩ 5) [] (.L 17 0x8000900100800000808020900020900100000122300142400162b000e02001004000200000e18000c14000a1000080c001608 2 8)) = true ∧
    (iniOk 11 0 22 0xa721872167214721732173117301a31063104310172023105300430023003100072203020303072361005100 ⟨false, false, 0, 1, 5, 6, 9, false, 2⟩ 5 && ckA 11 528 0 3 8 16914 22 0xa721872167214721732173117301a31063104310172023105300430023003100072203020303072361005100 [] (ini ⟨false, false, 0, 1, 5, 6, 9, false, 2⟩ 5) [] (.LM 68 0x16040b0405001608020a2d050c09000c14060415000a08052a09002a08152609002608131a09002634130e35001a1c0d041d0d1409001a28000e080d0429071a09001a080d0209001a040d04050b0c09001a08001408000208000c08020c290d181d0b14190d1209150209090009010009060009002a4c001418002a1400285600284c001828001a2400181c00244e001c37001c3300102600244400224000203c001a3000162800261c00101c002a04001200000200000e18000018001614001e08000008000c10001c0c 1)) = true ∧
    (iniOk 12 0 26 0xb921a9219821792149219321b311431123113101b9206320b3106310431024105300430023003100082203020303082361005100 ⟨false, false, 0, 1, 5, 7, 9, false, 2⟩ 5 && ckA 12 1104 0 3 9 16914 26 0xb921a9219821792149219321b311431123113101b9206320b3106310431024105300430023003100082203020303082361005100 [] (ini ⟨false, false, 0, 1, 5, 7, 9, false, 2⟩ 5) [] (.L 89 0x131e190f0e1900263c001e1c001e08131c3d0f1c09002638001c080f284d1302390e020900283c001c040f0e510e0405001e1c001c08131839130c310f041d0c14190e18090c1409001828002604000e080c04291308050718090018080002100c0209010c11000c100018040014180014080c04050a0e190a0c0901041100141c001808000208000c080c161d0a161d0c12090a000909000901000906000900284c002a50002c57002e5800141800305c00162800182400161c00261000326300244e001a33001a2f001026002444002240001e38001c3000182c00281c00101c001400001200000200002618000e18000218000018003214001e08000008000c1000041000200c001a0c 6 19)) = true ∧
    (iniOk 11 0 20 0xa821a7308720682048208320a3101820a300930043000820230031000723030203030722a7209720 ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩ 9 && ckA 11 288 0 3 8 16914 20 0xa821a7308720682048208320a3101820a300930043000820230031000723030203030722a7209720 [] (ini ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩ 9) [] (.L 58 0x13021513161500260400262c001614132405130a2d0b141500264800141413004905042902001500260000000800001413020100240900041500260400240800140800261400041400044d05044d130405021a29051a291202090d02090d0215020215002400000200000214002206002202002240001a28001e4200122e00122a002404001e38000234001c3000162800182000121c000e18002608000208001008002414000c10001a0c00160c 5 19)) = true ∧
    (iniOk 12 0 30 0xb821a8219721b31143112311b30193013101b730a7308720682048208320b310831043101820730043000820230031000723030203030722a7209720 ⟨false, false, 2, 7, 9, 11, 9, false, 3⟩ 9 && ckA 12 1312 0 3 8 16914 30 0xb821a8219721b31143112311b30193013101b730a7308720682048208320b310831043101820730043000820230031000723030203030722a7209720 [] (ini ⟨false, false, 2, 7, 9, 11, 9, false, 3⟩ 9) [⟨true, true, 0, 3, 9, 11, 0, false, 3⟩] (.R 75 0x170009002e001734010036000034001a0c011b0401000018003608000e191b240900364800001c0024081b38011b38491c004900181d1200090038000000300000081c02011a0401000e3100261d00260900380400261c00260800047107044d1c04051b1e491b143d0f1a29130209002600000200002402002444001a2800181c003408003a7300326a00284f002046001c37001c3300122a00386c00326000345c00305400260400004800243c00203c001e34001e2c00362800162000121c003418000e18003a08003808000208001008000e08002814000c10002a0c001c0c 2 23 0 2 22 0 (.L 6 0x1b2c01003658002c001b0459160401002c08 0 27))) = true ∧
    ckA 11 544 0 3 8 16914 58 0xa821982187216821582148214721a321832173218411a311831173118401a3019301730143012301a1013101a7308730673057307430a72097208720682058204820832073201870a310931073104310182024102310830073006300530043000820240061005100410031000722072303020303 [] [] [⟨true, false, 2, 8, 5, 6, 0, true, 2⟩, ⟨false, false, 0, 1, 5, 6, 9, false, 2⟩, ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩] (.R 430 0x30479171829131829351029341029310a29310a2113181d315a152d02152802151d280d141c0d3456090352090d14050c1405070a05002838002e30002630001a0c00143a001436001432001a28001828001628001420005a1400141400101400520c005608000a040350a52956a12d02152b52092b50090520050056a40056a0002014225ed1035ed1345ea12b5ea1100815080209005ea0005e88005014002010005e0c0010040350bd2f58a10558a12f048931386d3138691002112f5809082005005eb000627000581400580c00500c0020041b60cd1c4ac51b4ac51a4ac5164ac52f68b12c10152c080d28080d0a02091064050d14050c14050068b000629400606c00644000582000080c001408001008001404015cd50152d51764d11c60cd0868c52564c51764c51364c5055ec53168bd3568b93564b93464b93562b93462b9355ab9345ab9315ab93562b53462b52f68b10868b10568b11764b11364b13462b13262b10862b13460b13360b12f50b10550b10450b13562a5315aa53460a12f5aa1340289310289333c71303c7133046d30046d2c046d32245d32244d30244d172649322441320841172631010a31172629351029341029021029010a29010a1d310815280815325c11315a11285a112d02112c0211280211041e0d0f120d0868093460093360091b44091c3c09163c090a0209325c05315a052c5a052d52050252052c50050a24053108050c08050a0805070805006494006448001a0c005208001a04006ac80068c80064b80062b8005cb4005aa4005aa0002634002630005a14005c10005a10005c04005a04005aba0062b80062b40062b00062a4002e4c002e34006210006204006ad0006acc006ac40068c40068c0003e5c006804001004000a04000804006cd7006cd3006ed800407c006678006078001e24006a20006820002020005e14002014005c10005a10005810005010002010001e10001e0c003c0800428300387a0070dc0056a4005aa00056a00052a0006288004484006078006070003c7000446c00386c00585800604800264800244000243c0028380026300026280052080050040044040024040072e30054a7004ea200468b00326e002a53002a4f002a4b0070dc006ed8006ad0006acc0068cc006ac80068c8006ac40068c40064c40068c00066c00062c00068bc0062bc006ab80068b80064b80062b8006ab40068b40062b4005eb4005cb40066b00064b00062b00060b0005eb0005ab0006aac0068ac005eac006aa40062a4005aa40056a40060a0005aa00058a00056a00052a0004e98006494006294004c9000628800448400407c006678006078006670006070005870005070004a70003c70004a6c00446c00386c004a68003868003668003464003260003e5c00325c005858005058004a58003c58003858003658003a50002e4c002e4800264800304400644000244000243c002838002e34002634002e30002630006a2c006a28006828002e28002628002428001a28001828001628002224001e24006a2000682000622000202000142000181c006a18001618006814006214005e14005a14005814002014001814001414001014000e14006410006210005c10005a10005810005010001e10001810001410000e10000a1000720c00680c00600c001e0c001c0c001a0c00120c00080c006608006008005808005208005008004608004408003c08003808002c08006a04006804006204005c04005a04005804005404005204005004004404000a04000804000404004800002a00 3 29 9 3 30 9 (.R 92 0x604c00584c000e0834265d2c265d34504d30504d2c504d07260900504c002608281a4d28044d28024d131a09130209070209131805005034001a08001804000e0428024d2802351302090d02090c2605072605002604001a04341a5d2c1a5d341a4d301a4d2c1a4d011a4d2858350d58090d5805006834006034005834006a2c3502892c1a5d34145d301a4d2c1a4d3414353406353006352c063528063535142d2c600d28600d3514050d0405006034005834006a2800682800680c00600c00580c00500c001a080a62d50a62d11358c10d58c11762b11362b10d62b131145d31144d31143534040d30040d2c040d28040d0d0609006228000608311029310a29033c09006228006220006214003c0c000608 7 2 9 6 2 9 (.R 72 0x3408026a69006a6c006a681b66d51a66d533386d33386900667000666c0066681b68d51c68cd1b68cd1a68cd34366900687000686c006a681c58d11b58d11a58d11c58b51b58b52c386d2c386935326900587000586c005868006a641b62d51c62d11b62d11c58cd1b58cd1c62b11b62b11a62b131366935686500627000626c0068641b62d51c62d11b62d11b60cd1b62c134367131367134446d31446d342e6500688800628800685c226ad1226ac534585d006a8800585c001608220cd51b0cd5020cd52c265d2c604d020c2d2204191b0419000c08 26 2 17 27 2 20 (.L 66 0x2d5059005a580050582d58592852592938592d02592c02592802592c2c05005270005858005258002c04160ab51662b11c50a5160aa1290259160a05005070006258002c14160ac51c5aa12d3659163615005a70005a6c0036141c0ab51b0ab51c10151b10150038200036201c04211b04210010080814090014080a16090016082904712904590b6a09355609160405006aac005270005858005258003858006a08003808002c08002c043504ad2904712904590104593536091c3609163609003658003608 22 45)))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a0r2_1012 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 16914 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (0) (3) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_1012.1 [0, 1, 2, 3, 4, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_1012.2.1 [0, 1, 2, 3, 4, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE_k : Ru n d b true false (2) (e) (5) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_1012.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_1012.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_AA_C1 : Ru n d b false false (0) (1) (5) (e - 2) (2 * (2) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_1012.2.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_1012.2.2.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Rf_CE1 : Ru n d b false false (2) (e - 1) (e + 1) (n - 2) (2 * (2) + 1 + 2) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_1012.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_1012.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ k by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a0r2_1012.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Mf_CE_k.sub (show 5 ≤ 5 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 5 ≤ 5 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl))))

private theorem ok_a0r2_2012 :
    (iniOk 11 0 22 0x94015401430124014101a730873068305830843083208310a4005400830053000723030203030722a3019301 ⟨true, true, 0, 3, 9, 10, 0, false, 3⟩ 9 && ckA 11 288 0 3 8 16916 22 0x94015401430124014101a730873068305830843083208310a4005400830053000723030203030722a3019301 [] (ini ⟨true, true, 0, 3, 9, 10, 0, false, 3⟩ 9) [] (.LM 42 0x230010e31012a1d002a1c00021c150c1d010c1d012a19002a1815041915000900000815041d01041d000209150009000e0800181c00141c00162800182c001a30001c37002a04001e3800101800285600203f001223002a0000020000284c002648002444000e18000208000e08000c0800201400021000220c00120c 12)) = true ∧
    (iniOk 12 0 23 0x94015401b301430124014101b730873068305830843083208310b4005400830043000723030203030722a3019301 ⟨true, true, 0, 3, 9, 11, 0, false, 3⟩ 9 && ckA 12 1312 0 3 8 16916 23 0x94015401b301430124014101b730873068305830843083208310b4005400830043000723030203030722a3019301 [] (ini ⟨true, true, 0, 3, 9, 11, 0, false, 3⟩ 9) [] (.LM 43 0x230010e31012c1d002c1c00021c160c1d010c1d012c19002c1816041916000900000816041d01041d000209160009000e0800181c00141c00162800182c001a30001c37002c04001e38001018002a5a00280700203f001223002c00000200002a4c002648002444000e18000208000e08000c0800201400281000220c00120c 12)) = true ∧
    (iniOk 11 0 28 0xa7308730683058308430482083205410831018202310a4007400640083007300630053004300082023003100072203020303072367205720 ⟨true, false, 2, 7, 5, 6, 0, false, 2⟩ 5 && ckA 11 512 0 3 8 16916 28 0xa7308730683058308430482083205410831018202310a4007400640083007300630053004300082023003100072203020303072367205720 [] (ini ⟨true, false, 2, 7, 5, 6, 0, false, 2⟩ 5) [] (.LM 87 0x281c14301d142e1d003050002e50181451171451002828143029003028180e2900301c182c1d002c1c00141c182e29162e1d0a2e1d002e28002e1c171c29172a1d002e38002a1c17143917162915241d002e2c00241c171e2d12261d002e3c00261c17163d17182d13221d002644002e30132a45170a31002a44001814182c5115244515044513101d15041d0c1a15150009001a14002634002620002a4c002a48002e58002e5400305c003058003263003464001e2c001c2800366b00203f00203b000054002c54002c50002a48002648002444001a3000182c00162800142400242000221c00121c00101c000e18002e14001014003608002208000e08000c1000200c 7)) = true ∧
    (iniOk 12 0 38 0xb921a92198217921492193218321b8309830793078306930593058309430843059204920932083208410b310931083101920b300830043000920230031002100082203020303082368205820 ⟨true, false, 2, 8, 5, 7, 0, false, 2⟩ 5 && ckA 12 1088 0 3 9 16916 38 0xb921a92198217921492193218321b8309830793078306930593058309430843059204920932083208410b310931083101920b300830043000920230031002100082203020303082368205820 [] (ini ⟨true, false, 2, 8, 5, 7, 0, false, 2⟩ 5) [] (.LM 461 0x304400222c18344511322d00344400322c1a2c4519002d00346000345800320000002c1a00611a00591a165919340100342d00340000344400342c1a3e011a3e451a3e2d003e681f2a69003e541f32551f28551f3251003e641f2865003e501f2e511f26511f2e4d003e5c1f265d003e4c1f1a4d003e341f1e5d1f1e4d1f02451f04451f1e35113a09003a44000244003e3c1f04451d04450104451f123d003e240022081f165d1f164d1f06451f163d1f043d1f12351f0a351f022d1f042d1f16251f0a251f04251f02150116151f04150f3a090b3a09093a09053a09110609003a3c003e2c003a2c00022c003a24003a14000214003e0c00040c03047d1d163d1f043d1d043d1d3c2d1f042d1d042d01042d1d0a251f04251d04251d3c151f04151d041501041502160d003c2c003c14001e08001608001208000a081f043d1e202d1f042d1e20151016150216150f20090b2009092009003c4000202c0020081f02011e124102124110122d003e0400202401407d200c051f04551f04011f04511f044d1e04411f04351a2e2d192e2d1e042d1d042d10062d100a25101815153a09003a09143a09133a090d3a09102c090f2c090b2c0902300d003e54003a54003a00003e50003a50003e4c003a4c003a3400342c00322c002e2c003c24004018003c14001814003008002c08002a08002808002608001a08001208000a0800200c0610810d047d1004790b04790904790504790f04750d04750b04750904750504751f04691f04651f045d1f04051d34551f04551d04551630011a2a011f04011d04011d3251192e511f04511d04511d2e4d1f044d1d044d182c451928451d04451e1e41161e41021e41021c411e04411d2e3d021c3d1e043d1d043d02243902243501242d00242d02242d111c2d1a0a2d190a2d170a2d1e042d1d042d022425101e25121a25021a251e0425200e19012415022415121a151018150c16151e04151a3a09193a09183a09173a09163a091a2a091900091800091700091600091500091400091300091200091100091000090f00090e00090d00090b0009090009050009182c0d02000d18280d00280d00240d111e0d111c0d10180d16160d12160d0e160d00161400160c003a2c002e2c002c2c00022c00002c00222c001c2c001e24001e0c00263c00243800263400243400242c00242400401c00401800241400280c004280002e50002e4c002c48002c44002c40002e3c002c3c002c2c002c0c00448700468800346000325c00345800305800345400325000305000386b00386700366300488c003a70003a6c003a68003a64003a60003a5c003a58003a2c00182c001018001814001e0c00180c00160c004a93003c7700143200142e00488c00468800428000407c003c74003a70003a6c003e68003a68003e64003a64003464003a60003460003e5c003a5c00345c00325c003a58003458003058003a54003454003254003200003000002e00002c00000200002a00003a50003250003050002e50002a50000050003a4c002e4c00004c00284c002c48000248000048003044002c44000244000044002844003c40002c40000040003a3c002e3c002c3c00003c00263c00223c00203c000038002438002238002038001e38003e34003a34000034002634002434001e34002030002c2c00022c00002c00262c00242c00222c00202c001e2c001c2c00182c003e24003a24000024002424001e24001a2400162400402000142000401c00101c004018000218001018000e18004a14003e14003a14003414003214002e14000214000014002414001a14001614001214003e08003c08003a08003408003208003008002e08002c08000208000008000e1000300c002c0c00000c00280c00240c00220c00200c001e0c001c0c00180c00160c00040c 17)) = true ∧
    (iniOk 12 0 33 0xb921a921982179214921732173117301430124014101b8309830793079206920492093201920b4005400430009202400230041003100082203020303082378206820 ⟨true, false, 2, 8, 5, 7, 0, false, 2⟩ 6 && ckA 12 1056 0 3 9 16916 33 0xb921a921982179214921732173117301430124014101b8309830793079206920492093201920b4005400430009202400230041003100082203020303082378206820 [] (ini ⟨true, false, 2, 8, 5, 7, 0, false, 2⟩ 6) [] (.LM 95 0x220010c21010421081209000218001208010419090c09000c08060e09000e08070809000410020e11000e08020e2507340900341c0736691b121d0036240036680034640034080032081a02091902090034040032040002081a00051900050200050026090034000032000026001324011a040119040100280900280000240000260809386d0232691a2601192601132201140401120401122809132209110009000e1000386c00121c001218003a73003c74002644001624003e7800284c00284800182c00320800407f003066002a5300204a002046001a3300346400305c002e5800344c00324c00264800020000220000203c001e38001c28003824001220001018000e18004014001414002a08002808000c10002c0c001a0c 8)) = true ∧
    (iniOk 13 0 41 0xca21ba21a9218a214a21932193119301c930a9308a30893079305a30a4304a204920a3209320a4101a201920c400a4005400930043000a200920240023009100410031002100092203020303092379206920 ⟨true, false, 2, 9, 5, 8, 0, false, 2⟩ 6 && ckA 13 2208 0 3 10 16916 41 0xca21ba21a9218a214a21932193119301c930a9308a30893079305a30a4304a204920a3209320a4101a201920c400a4005400930043000a200920240023009100410031002100092203020303092379206920 [] (ini ⟨true, false, 2, 9, 5, 8, 0, false, 2⟩ 6) [] (.L 123 0x141825002830002824142c31140a25001214001824002c30162e31002e30173031171e31002e3c00303017323d18323100323c00323019303d191a3100303c003234001e141918351926310f1815002630001814002633002c4c0030580000630038001c04010038081c0209000208010c09000c080616090016080b0e09000e0807100900100808080900324c000410192a4d021011002a4c00100815184d02102d084409002a3000442008488924468919284d19223d152231111e31151a3106142d241621002a3400325400325000101000102600488c00346400162000161c004a93004c94003668001c2c003a73003c6f004e98003e78003e7400223c00203800141800509f00407f002447002443001c3e00468800448400380400326000325c00305c002e58002e50002c5000284c003244002a44002834002630001e30001a3000482c001c2800162800141c00101c000218005014002814001a14004408004208004008001010000e1000240c 9 20)) = true ∧
    (iniOk 11 0 30 0xa821a721872168214821932183219311182193010821a73087206820482083201820a4005400430008202400710041000723030203030722a7209720 ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩ 9 && ckA 11 288 0 3 8 16916 30 0xa821a721872168214821932183219311182193010821a73087206820482083201820a4005400430008202400710041000723030203030722a7209720 [] (ini ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩ 9) [] (.L 105 0x182e55003054002e54182855172855002a50172c51150a51003058002e58002c500028141438150038501c18510028300038141426311526151c1815002630002614002a4f002e5400325c00346700366800386f0038300038081c00311c22090038000038441c0e011c0e45130a3100003000001c00221c0022080018141c3a451d004514043100043105043100041d11041d110009140a09020015003a000000080000140002711c3a051d0201002409000415003a040024080018080004140004750504711d04051202090c02090c0215020215000e08000c1e001018002400000200001420000214002206002202002240001628001e4200182f003a7000305c003050002a4c00284c002404000044001e38001c34000230001a2400381c003a08003808000208001208002814002614002414000c1000180c 21 24)) = true ∧
    (iniOk 12 0 30 0xb821a821a721b4015401b3019301430124014101b730a73087206820482083201820b4005400430008202400710041000723030203030722a7209720 ⟨false, false, 2, 7, 9, 11, 9, false, 3⟩ 9 && ckA 12 1312 0 3 8 16916 30 0xb821a821a721b4015401b3019301430124014101b730a73087206820482083201820b4005400430008202400710041000723030203030722a7209720 [] (ini ⟨false, false, 2, 7, 9, 11, 9, false, 3⟩ 9) [⟨true, true, 0, 3, 9, 11, 0, false, 3⟩] (.R 77 0x3008180809020c11000c08061a09001a180036080d10191b2209003600003644001a201b0e011b0e450814350d002900003400001c00221c0022081b38451c004500043500041d11041d11000900380000002800000800386d1c02010a04010024090038040024080004711c0405183409120209000e08000c10000c1e001018002400000200001420001408002202002240001628003408003a7300326a00264b001e4200182f00386c003460003258002c54002a50002404000044001e38001c34001a2400361c003a08003808000208001a08001208002614003010000c1000280c00180c 2 24 0 2 23 0 (.L 6 0x1b2e0100365c002e001b045d170401002e08 0 27))) = true ∧
    ckA 11 544 0 3 8 16916 32 0xa7308730683058308430a720972087206820672057204820a3208320a31083101820a400940074005400a3008300730043000820230031000722072303020303 [] [] [⟨true, false, 2, 7, 5, 6, 0, false, 2⟩, ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩] (.R 73 0x22e5913243d1c28311b121d112019120e15100e15100c15191a0d13140d0d120d0a120d08120d173c0908120100120c00120000362400202400201800244000243c00364800386c003850000e14003408003a7300306a003c74003c5c00305c001a2400161c00140c003e7b00285e001c37001c2f000e2a000e26000e22002e5800284800264800264400224000243c00203c00323400283000262800222800142400182000122000241c00201c00121c001e18001018000e14000c14000a1000360c00120c000c0c003e08003c08000804001c00001800001400 2 22 0 2 21 0 (.R 0 0x0 3 25 9 3 26 9 (.LM 65 0xa08020e15072a09002a1c15381d003854002a081c18550218550c3809002a300038081504311c18090018080c36090c00090036080004001b100902100100100808260900260802064d00381c00260c1c181d13100d00262000181c130c211c361d0c361d00361c0026181b0a1d132019002640003614131e411b241500263c003830003630002414130c3d1c10311b10311c3621020621132219121e15003620002218001e140006081b06211106190f201511140d03340900201400140c00100c 2))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a0r2_2012 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 16916 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (0) (3) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_2012.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_2012.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE1_0 : Ru n d b true false (2) (e - 1) (5) (e - 2) (0) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨ (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a0r2_2012.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_2012.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_2012.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_2012.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Rf_CE1 : Ru n d b false false (2) (e - 1) (e + 1) (n - 2) (2 * (2) + 1 + 2) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_2012.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_2012.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ k by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a0r2_2012.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Mf_CE1_0.sub (show 5 ≤ 5 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)))

private theorem ok_a0r2_3012 :
    (iniOk 9 0 9 0x731143112411410103020303052283017301 ⟨true, true, 0, 3, 7, 8, 0, false, 3⟩ 7 && ckA 9 80 0 3 6 16920 9 0x731143112411410103020303052283017301 [] (ini ⟨true, true, 0, 3, 7, 8, 0, false, 3⟩ 7) [] (.L 14 0x80009001008000008080209000209001004000e22000e18001000000200000c14000208000210000a0c 2 8)) = true ∧
    (iniOk 10 0 10 0x7311431124119301410103020303052283017301 ⟨true, true, 0, 3, 7, 9, 0, false, 3⟩ 7 && ckA 10 336 0 3 6 16920 10 0x7311431124119301410103020303052283017301 [] (ini ⟨true, true, 0, 3, 7, 9, 0, false, 3⟩ 7) [] (.L 15 0x90009001208000008090209000209001204001026000c0700101c001200000200000e14000208000c10000a0c 2 9)) = true ∧
    (iniOk 11 0 11 0xa7308730683048208320182008200722072368205820 ⟨true, false, 2, 8, 5, 6, 0, true, 2⟩ 5 && ckA 11 528 0 3 8 16920 11 0xa7308730683048208320182008200722072368205820 [] (ini ⟨true, false, 2, 8, 5, 6, 0, true, 2⟩ 5) [] (.L 16 0x80009001008000008080209000209001000001220001427000e02001004000200000e18000c14000a1000080c001408 2 8)) = true ∧
    (iniOk 12 0 12 0xb83098307930693049209320192009200822082369205920 ⟨true, false, 2, 9, 5, 7, 0, true, 2⟩ 5 && ckA 12 1104 0 3 9 16920 12 0xb83098307930693049209320192009200822082369205920 [] (ini ⟨true, false, 2, 9, 5, 7, 0, true, 2⟩ 5) [] (.L 17 0x8000900100800000808020900020900100000122300142400162b000e02001004000200000e18000c14000a1000080c001608 2 8)) = true ∧
    (iniOk 11 0 30 0xa8219821872168214821a3218321a3118311182173014301082124014101a73087306830682058204820832018200820072203020303072361005100 ⟨true, false, 0, 1, 5, 6, 0, true, 2⟩ 5 && ckA 11 528 0 3 8 16920 30 0xa8219821872168214821a3218321a3118311182173014301082124014101a73087306830682058204820832018200820072203020303072361005100 [] (ini ⟨true, false, 0, 1, 5, 6, 0, true, 2⟩ 5) [] (.LM 80 0x18000c16010c14010016000014000b22010a2201002200110801000010000411000410042209112a11002a44152c45002c44162e450a0201002e4400140411305d0a1a05003044001a041804451604450d0405003008002c080002080d18291104010b04010b1a09180009160009010009003058002e58002208002a10002a5a002847002e54002e5000325c00346700366800182800386c002a4c001a30001a2c003a7300244e001c3700122e00122a00305c002c5400244000203c00222c00182c00222800122000101c000e18003000002c00000200003a14000c14002608001c08001a08000008002c10001e0c 0)) = true ∧
    (iniOk 12 0 24 0xb921a9219821792169214921932193118311192183010921630043002400230041003100210008220302082361005100 ⟨true, false, 0, 1, 5, 7, 0, true, 2⟩ 5 && ckA 12 1104 0 3 9 16920 24 0xb921a9219821792169214921932193118311192183010921630043002400230041003100210008220302082361005100 [] (ini ⟨true, false, 0, 1, 5, 7, 0, true, 2⟩ 5) [] (.LM 106 0x222c11022d110c2d002204001e040016180f16050b201900202c001e2c10062d0f062d00160c0b223d11142d0b040d0022280016081112290b2609131809002630002224130031110e25111c1d001800001c1c0c06010e061d002600000a0200142400121c00000c000e0c000a0c10022d0e180d05180d00040d07040d00200400180c00040c1004051018090318090c200d002030001814100c310c0c150018180622311104051118090022300c10450018200c04210f04050c0419001008000208000c080c04010b00090800090100090700090600090f200d001c3000180800200c001c3300224000223c00223800221800244400284f00284b002a50002c54002e5b00203c001e3400262c00162800222000160400160000100000020000001c002018001018000018000c14002e10001e08001a08000008000c0c 11)) = true ∧
    (iniOk 11 0 27 0xa821a721872167214721732173117301a7308720682048208320a41084101820730043000820230031000723030203030722a7209720 ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩ 9 && ckA 11 288 0 3 8 16920 27 0xa821a721872167214721732173117301a7308720682048208320a41084101820730043000820230031000723030203030722a7209720 [] (ini ⟨false, false, 2, 7, 9, 10, 9, false, 3⟩ 9) [] (.L 49 0x1922090032440022081934451a00451100090034000000081a02010024090034040024080004691114651a040511182912020900240000020000320800306600220200305c002240001828002c5e001e42001a3300122a003464002c54002a5000284c002404000044001e38002230001c2c00322800162000121c000e18003408000208001008002614002414000c10001a0c 2 25)) = true ∧
    (iniOk 12 0 31 0xb821a821a721b31143112411b30193014101b730a7308720682048208320b4108410541043101820730043000820230031000723030203030722a7209720 ⟨false, false, 2, 7, 9, 11, 9, false, 3⟩ 9 && ckA 12 1312 0 3 8 16920 31 0xb821a821a721b31143112411b30193014101b730a7308720682048208320b4108410541043101820730043000820230031000723030203030722a7209720 [] (ini ⟨false, false, 2, 7, 9, 11, 9, false, 3⟩ 9) [⟨true, true, 0, 3, 9, 11, 0, false, 3⟩] (.R 77 0x1800090030001836010038000036001b0c011c0401000018003808000e191c260900384c00001c0026081c3a4d1d004d00181d130009003a00000030000008003a711d02011b040100163100042d00281d002809003a0400281c0028080004751314710704511d0405131c2914020900280000020000182c00181c002602002648001a30001c28003608003c7700346e002a5300224a001e3b001e3700122a003a7000346400366000325800280400004c00224000263800202c00382800162000121c003618000e18003c08003a08000208001608001008000e08002a14000c10002c0c001e0c 2 24 0 2 23 0 (.L 6 0x1c2e0100385c002e001c045d170401002e08 0 28))) = true ∧
    (iniOk 11 0 16 0xa730873068305830682067205820572048208320182008200722072364105410 ⟨false, false, 1, 4, 5, 6, 12, false, 2⟩ 5 && ckA 11 512 0 3 8 16920 16 0xa730873068305830682067205820572048208320182008200722072364105410 [] (ini ⟨false, false, 1, 4, 5, 6, 12, false, 2⟩ 5) [] (.L 63 0xa00090014000014080a04010a1a09001a080d1009001008080009001a280010000d1029080401001a200010080d02210202210d18050118090018040c1205001204001004091a05081a05001a040d1c050d1605001c040016040018080e04050b04050c02090002080216290d12210c0e050b1c09010009001a2400181c001a33001c34001c2c001e3b001a30001a2c00162800182400162400142000122000121c000e18000e04000200000c14000a1000080c001e08001c08000008 2 10)) = true ∧
    (iniOk 12 0 34 0x832183118301b8309830793059309430543049205320b4109410841053104310241083007300530043000920230081007100510041003100082203020303082364105410 ⟨false, false, 1, 4, 5, 7, 12, false, 2⟩ 5 && ckA 12 1088 0 3 9 16920 34 0x832183118301b8309830793059309430543049205320b4109410841053104310241083007300530043000920230081007100510041003100082203020303082364105410 [] (ini ⟨false, false, 1, 4, 5, 7, 12, false, 2⟩ 5) [⟨true, false, 0, 1, 5, 7, 0, true, 2⟩] (.R 85 0x3e380012081f263909060909280d003e4c00282413407d12263914142500263800404c002e4c00325c00320400282800040c134281190405142a290e020908020902020d00424c002a280032080002081304850a1855152029141e25011c21040e21001a1d190009010009130009120009002a30003054000e1000346000221c00366800244400386f003a7000004c000048002a4000283c000238000034003c77002c57002c53002c07002c03001a42001a3e00428000407c002a50003200000200002648001c34001a2c002028001828001e24001424001c20001a1c00101c001618001814004208003e08003c08000008000c10002c0c00280c00020c 2 9 23 2 8 17 (.LM 26 0x241c12041d002408000e08071c09120809121c11001c1c001c100e001d0e041100001c00041000043900101d02101d080009023211191011003220000020001c081904210004210e3e09001008 7))) = true ∧
    (iniOk 12 0 31 0xb8309830783058308430743054308320b4108410541083104310182024102310830073006300430009200820230041003100082203020303082374106410 ⟨false, false, 1, 4, 5, 7, 12, false, 2⟩ 6 && ckA 12 1056 0 3 9 16920 31 0xb8309830783058308430743054308320b4108410541083104310182024102310830073006300430009200820230041003100082203020303082374106410 [] (ini ⟨false, false, 1, 4, 5, 7, 12, false, 2⟩ 6) [] (.L 112 0x1c02310038040038301c1a051c1a310038341c3035003034180435001a080d1e09001e340f0835001a100d26110026101322110026340022101302351c04311112110002340018080012100118350100310c00090904110000300012080004310c320909060900323000320800040c1934311a1a3119020909260913041102020d003434003008000208002608001e08012a4d1c2a351a2a351a1c35190231040e251302090d02091800090100090f000909140d003438002638002e4c000e1000345c00201c00366800244000386f003a70002a04000200002848002a34000230001a3000140c003c77002c57002c07002c5300163a001632003464003860003854003454003204003000002a4c00024c00264400003c000234001c3400262400222400142400162000121c001018001c14001414003c08003808000208000008001e10000c10000410002c0c00020c 12 28)) = true ∧
    (iniOk 13 0 40 0xca21ba21a9218a216a214a214921a3219321a411a31193111a21a40193010a21c930a9308a305a308a205a204a20a320c41054101a20630043000a202300810061003100092203020303092374106410 ⟨false, false, 1, 4, 5, 8, 12, false, 2⟩ 6 && ckA 13 2208 0 3 10 16920 40 0xca21ba21a9218a216a214a214921a3219321a411a31193111a21a40193010a21c930a9308a305a308a205a204a20a320c41054101a20630043000a202300810061003100092203020303092374106410 [] (ini ⟨false, false, 1, 4, 5, 8, 12, false, 2⟩ 6) [⟨true, false, 2, 10, 5, 8, 0, true, 2⟩, ⟨true, false, 0, 1, 5, 8, 0, true, 2⟩] (.R 93 0x1e38651a30051e3809122809003c7000300400420000280800040c1e4471211c05180405211c011304212302091402090c020908020907020902020d004470004238000208001c0801188d224071223e711e3a6514220521040121043901181d213e09132c090100090e000908140d003a6400366300407400407000406c00448000447c00488b004a90002844002a53004c94002c54002c4c00023000140c004e9b002e5b00224e001e07001e3b00163200427c004478003c74003e70003c68003864003460002848002240002204000200000238000038002034004630001a2800162400022000142000181c003c18001218004e14001414003e08003808003208003008002e08002c08000008000c10001e0c00020c 18 2 17 19 2 26 (.R 20 0x81c09001c200e26211a021d00340400262008064d1a04051a320900260900346400260000263800260c1a3c6513040113043913040d003c64002608 2 8 26 2 7 20 (.L 35 0x210209004204004208211805214609004684004230230085210031004600000030230401000431004608001808233a090c0c09004674001818003a08000c082304750c04191d3c09063c09003c081e0e09003c1c1e341d07000900341c00001c1a041d00041d000e08 2 33)))) = true ∧
    ckA 11 544 0 3 8 16920 56 0xa8219821872168214821a321832173218411a3118311731143112411a4018401a3019301730143012401a1014101a73087306730573074306430a7209720872068204820832073201870a410941074106410541073101820231083007300630043000820230031000722072303020303 [] [] [⟨false, false, 2, 7, 9, 10, 9, false, 3⟩, ⟨false, false, 1, 4, 5, 6, 12, false, 2⟩] (.R 267 0x15ccd014ccd2264c53364b93362b9335ab93662b53362b5325cb52f66b13662b13362b13262b10562b10362b13360b13362992e4e992e02990502992f5a952e5a952e4e950104692c045d25045d3206251b38211c20211c1221316c0d19220d11140d336009324e092e4e09224e09314c09224c091c3e09173e091834091334093202092c5a052d4c05024c05004c2c004c1400120c004c08001204005a98005a94003e24003824001a24005a040064c40062b80062b40062b000629800283400621400640c00620c0064040062ca0066c8006cc40066c40066c00038500038400038240066140066040068cf006ad0006488003a70003408003c7700306a006cd4006ccc0066c8006cc40064b8006cb4005cb40062b0005eb0005ab0005a98005098005294005094004c94003e78003e70003460003e5c00305c00584c004438002638002228003e24002020001220005814000a0c004c08005c04005a04005804004a04006edb0056ba0056b60056b2004e9b00489600407f002c5e00244700244300243b000e2a000e26000e22006cd4006ad0006ccc0066c8006cc40066c40064c40066c00066bc0066b80064b80062b80066b40064b40062b4005eb4005cb40064b00062b00060b0005eb0005ab00056a8005ea40066a0005ea00052a000649c005c9c006698006298005c98005a98005098004e98005c94005a94005894005294005094004e94004c9400488c006488006288004e88004c88005484004684003e78003e70003a7000386c005868005860004a6000446000346000445c003e5c00305c002c5400385000584c004a4c00444c00344c00304c002e4c00324400384000363c004438002638002834002a30004c2c00262c001c2c003824001a24003620001220001818006614006214005814004c14001214000e14000a10006e0c006c0c00660c00640c00620c00600c00140c00120c000c0c000a0c006408006208006008005c08005808004e08004c08004a08004408004008003e08003808003608003408003008002608001608006604006404005c04005a04005804005204004e04004c04004a04001604000a04000804000604000404004200002400 3 25 9 3 26 9 (.R 105 0xf36090036081b1009001008021221093e09083809003e240038081f04251c12090012080902090012041f04250958090958050058242c0a250964050064240012143262250562253206252c062501062509061532660d05660d01660d2c600d00622400660c00600c00580c31062533040d30040d2c040d00620c000a0c001c08000608314c0d054c0d3350090e5009034c09034c05004c0c0050080e52a1034a99265095284c09284a092552050052380052040050a60052a0005098005294005094295e95285e951f0425090405005e94004a0c001208035a952f58950206252d6c0d005ea4006cb4005eb0003620005a0c004c0c0006081844c51744c51344c50e44c53658b50358b52f66b11b3821336c0d26040d03340900661400660c006604006ccc0066c8006cb00066b000628800382000580c00340c 15 2 12 14 2 12 (.L 120 0x171c2d002e38002e2c001c2c1704390e042d002e0800160817263917043917262d02262d1334091730090b260900300800344c00304c002e4c002608005c4c002e2c00262c0b265d0b4c4d2e024d0b024d134c05005c4c004c4c002638134ab9134a99134a39004a4c135a950b3409005a4c00342c1358b52e4c950b0269005c9800584c002e38003404135cb51362b12e0499135c950e305d184a39174a392e34091a5805005c68005868004a60004a5c00624c005c4c135cc51a5ab1135ab1185a95175a952e62692c62692d305d2e304d2d304d006268005c68005a68005c60005a601a64c51a64b91864b91a64b51864b51858b51758b51a64b13234612c305d00646800646000586000585c1862b11762b132046932046100626000625c00640831046931046131045d26044d254c39250239324409130405004c4c004c38006208004408002608002604001c0426044d01044d260439311c09221c09131c090e0405001c08 11 23))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a0r2_3012 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 16920 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (0) (3) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_3012.1 [0, 1, 2, 3, 4, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.1 [0, 1, 2, 3, 4, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE_k : Ru n d b true false (2) (e) (5) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_3012.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_AA_k : Ru n d b true false (0) (1) (5) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Rf_CE1 : Ru n d b false false (2) (e - 1) (e + 1) (n - 2) (2 * (2) + 1 + 2) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ k by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_C : Ru n d b false false (1) (4) (5) (e - 2) (2 * (3) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 5 ∧ k + 1 = e - 2) ∨ (k = 5 ∧ k + 1 < e - 2) ∨ (5 < k ∧ k + 1 = e - 2) ∨ (5 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_AA_k.sub (show 5 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a0r2_3012.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 5 ≤ 5 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_k.sub (show 5 ≤ 5 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a0r2_3012.2.2.2.2.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_A1C1_C.sub (show 5 ≤ 5 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a0r2_f0 :
    ckA 11 544 0 3 8 8191 22 0xa721872168216721482147218321732173111821172173014301082107212401230141013101072207230303 [] [] [] (.LM 24 0x800000600000c10000a0c001218001214001427001a28001404001004000e0400182300161f001c34001e30001c2c00223c00203800264700244300284c002848002a53002a08 0) = true := by decide +kernel

private lemma bx_a0r2_f0 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 8191 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f0 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f1 :
    ckA 11 544 0 3 8 42815 31 0xa7308730673057307430a8209820a7208720682067204820472083207320a4108410a31083107310a4008400a30073004300230031000722072303020303 [] [] [] (.LM 51 0x1c1c0e161d0e121d00121c001427001400001e00001c3e001c2c0e262d00262c13222d13202d0e0e2d0e181d00181c001a0000183600223000222c002644002640002a4f002c54003058003263003208003c08002e08003a7a002c5e003a70002c5000367200245200366800344000244000202c00181c00161c001000000c22000c1e002638001c30001c24000c14000a10000e0c000804 7) = true := by decide +kernel

private lemma bx_a0r2_f1 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 42815 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f1 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f10 :
    ckA 11 544 0 3 8 19964 33 0xa821982187216821482183217321a4118411a311831173111821a4018401a301930173014301082124014101a7208720682048208320182008200722072303020303 [] [] [] (.L 55 0x122009121e0900244000200800224300220400260400244e00243c12303d00303c182a3d0032040030660030541838550038541c36551c3455181e55182c3d002e04002c5e003868003654003454002c40002c3c002a3c001e08001a0800283700365800365000386c003a73003c7400140800122a003e7800122000407f001c3e000e22003860003058003048001c3000182c000e18000c14000a1000400c00080c001600 2 18) = true := by decide +kernel

private lemma bx_a0r2_f10 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 19964 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f10 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f11 :
    ckA 11 544 0 3 8 20460 36 0xa82198218721682148218321a31183111821a401540173014301082124014101a7208720682048208320a4105410431018202410a400540043000820240041000722072303020303 [] [] [] (.LM 40 0x1c00001200001a3a001026001a3000182800101c000e14001410000a10000804003a04003876003860003008002c0800365b003c70003c6c003e7800407f00428000260800244e00448400244400340400468b00326a002e6200204600325c002e54002a5000203c001e2c00161800460c000c0c002800 0) = true := by decide +kernel

private lemma bx_a0r2_f11 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 20460 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f11 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f12 :
    ckA 11 544 0 3 8 65423 13 0xa4105410a31043102410a4005400a30043002400410003020303 [] [] [] (.LM 15 0x1800001400000e00000a0000163200122a000c1e000816001624001220000c1000080c001008000608000404 0) = true := by decide +kernel

private lemma bx_a0r2_f12 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 65423 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f12 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f2 :
    ckA 11 544 0 3 8 65521 8 0xa3004300240023004100310003020303 [] [] [] (.LM 8 0x604000404000a0c000808000c14000c10000e1b000e00 1) = true := by decide +kernel

private lemma bx_a0r2_f2 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 65521 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f2 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f4 :
    ckA 11 544 0 3 8 43263 25 0xa731873167315731743173217311730143012401230141013101a83098308730683058308430832083108300072207230303 [] [] [] (.LM 26 0x1a00001800001e34001c3000203c00203800224300244400264800284c002a50002c57002e5800305f00300800060800080c000a10000c14000e1800101f00122000142400162b002204001604 0) = true := by decide +kernel

private lemma bx_a0r2_f4 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 43263 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f4 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f5 :
    ckA 11 544 0 3 8 19955 33 0xa821982187216821482183217321a4118411a311831173111821a4018401a301930173014301082123013101a7208720682048208320182008200722072303020303 [] [] [] (.L 55 0x122009121e0900244000200800224300220400260400244e00243c12303d00303c182a3d0032040030660030541838550038541c36551c3455181e55182c3d002e04002c5e003868003654003454002c40002c3c002a3c001e08001a0800283700365800365000386c003a73003c7400140800122a003e7800122000407f001c3e000e22003860003058003048001c3000182c000e18000c14000a1000400c00080c001600 2 18) = true := by decide +kernel

private lemma bx_a0r2_f5 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 19955 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f5 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f6 :
    ckA 11 544 0 3 8 65442 10 0xa311431123113101a31043102410410003020303 [] [] [] (.LM 10 0x60800040400080c001204001026000a1300101c000e18000c00000a00 2) = true := by decide +kernel

private lemma bx_a0r2_f6 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 65442 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f6 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f8 :
    ckA 11 544 0 3 8 44879 30 0xa4015401430124014101a8309830a7308730683058308430a8209820a7208720682048208320a3108310a30073004300240041000722072303020303 [] [] [] (.LM 34 0x3008002c08002208001e08002e62002a5a002046001c3e002e54002a50002038001c3400265200183600264800242c00182c00162400142700140000320000346400366800386c00121c001000003a73000c22000c1e000c14000a10000e0c003a04000804 2) = true := by decide +kernel

private lemma bx_a0r2_f8 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 44879 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f8 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a0r2_f9 :
    ckA 11 544 0 3 8 31431 34 0xa7318731673157317431a8219821a7218721682167214821472183217321a411841183117311a40184017301430123013101a40054004300240041000722072303020303 [] [] [] (.LM 52 0x2230111e31111a31001a30001c37001c0400240400224a00223c112c3d002c3c16283d16263d11183d11203100203000284000283c002c50002c4c00305b00326000366400386f00380c00420c00340c00408600326a00407c00325c003c7e002a5e003c74003a4c002a4c00263c001e30001632001628001424001200001000000e22002c44002240002234000e18000c14000a10001808000804 12) = true := by decide +kernel

private lemma bx_a0r2_f9 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 31431 0 3 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a0r2_f9 [0, 1, 2, 3, 4, 5, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r0_f0 :
    ckA 10 64 1 4 9 54783 22 0x9831793178315931583194318431293128310931083198307930593094309420293094100940093008320833 [] [] [] (.LM 24 0x1800001600001c33001a2f002038001e3400244000223c00284b002647002a50002a4c002a0400060400080c000c10000404000a0b000e18000e1400101c001223001424001400 0) = true := by decide +kernel

private lemma bx_a1r0_f0 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 54783 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f0 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f1 :
    ckA 10 64 1 4 9 65521 12 0x941054103510341052104210052004200510041004120413 [] [] [] (.LM 14 0xa04000804000604000404000e14000c10000e0c000c0800121c00101800142400142000162b001600 1) = true := by decide +kernel

private lemma bx_a1r0_f1 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 65521 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f10 :
    ckA 10 64 1 4 9 64047 21 0x942154213521541135115211052105119840794069409540943094205420342042100420083304120413 [] [] [] (.L 39 0x111221002220001220111e21091e21001e200f0e210f1a1d001a1c0d1c1d001c1c09203d0e001d00202400224000203c001e34001a00001c00000e00001e3800101c00243c00122000264800142400284f00162b000c1e00223c001c3400182c002224000c14000a1000080c001808002804000604 8 17) = true := by decide +kernel

private lemma bx_a1r0_f10 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 64047 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f10 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f2 :
    ckA 10 64 1 4 9 65458 21 0x984179416941954198317931593194319421542134214211042194205420352052100520083204120413 [] [] [] (.LM 22 0x280800200800284c00203c00244e001c3e002444002234001c34001a3000180400060400080c000a10000c14001632000e1b001628001424001220001000000e00 2) = true := by decide +kernel

private lemma bx_a1r0_f2 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 65458 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f3 :
    ckA 10 64 1 4 9 58878 45 0x984179416941954194319421542129313521342152114211093105210421983079307830593058309430843095209420842029309510941084105410351034105210421009400840093005200420051004100832083304120413 [] [] [] (.LM 68 0xe04000c04000a0400080400181c001618001814001610001c30001a2c001e38001e3400203f002440122c41002c40162841002c501634510034501a30511a2e51162a41002400003e00003c0000447c004278004888004684004c90004c8c004e9b004e94004096004008003a08003a6c00326e00509c00345c00325c003050002e50002a4000284000202400120c0052a000140c0054a40022280056ab0058ac002a4400580c00100c00262300305400304c00346000386b003a70003458002c54002c48003a08004e04 1) = true := by decide +kernel

private lemma bx_a1r0_f3 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 58878 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f3 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f5 :
    ckA 10 64 1 4 9 47695 31 0x9511651154113511341152114211052104210511984079406940954094309420283094108410541018303510521009400840083005100832083304120413 [] [] [] (.L 73 0x192a15003254003214191455191c29191c150032380e3865003838002a28002a141c20391500291500150514010038400014001c22410a1a01002240002038001a28101e390d1e29001e38001e281034710f14390f1829151815001c28001c14001814001414000a0c000c0c001818003868003460003058001e30000e0c002c00001e00001a1c002e00002a0000325c003254001e3400366400203c00386c003864002240003a70002444001a00003c7700264b00163600163200284c003844003440002a30001828001624001220001010002808003c04000804 5 25) = true := by decide +kernel

private lemma bx_a1r0_f5 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 47695 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f5 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f6 :
    ckA 10 64 1 4 9 20463 36 0x951165115411351134115211421105210421984079406940954098307930593094309420542029303520342094105410193035105210421009300520042005100832083304120413 [] [] [] (.L 75 0x1c361d00381c00361c1c3c1d1b3c1d1e1a1d003c34003c1c1e16351e202d1e201d003c4010427900424021264100424c133e851c001d00427c003e74003c6c003a6c003600001a00212e4d001a1d0d2401003800003c70004078004280004278001a0000183600448400182800142400121000080400468b004604000c04000a04001218001014001e24001c20001a1c00223c002238002434002400002447002648002640002e4c00305c003263003464003408002c08002c5400285600386c00425c003e4c00284c00264000244000202c001a2c00201c00161c000e0c002400 7 28) = true := by decide +kernel

private lemma bx_a1r0_f6 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 20463 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f6 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f8 :
    ckA 10 64 1 4 9 55964 40 0x9831793159319431942154213521841154113511521109410841052105119840794069409540593094309520652094205420352095106510941054103510521009400520042004100832083304120413 [] [] [] (.L 76 0x1c0c110038180038101c10191c101100382008467100462023122100462409028d093805003824094a71004a70000c10250271230a251c021906101100101000122000121400467000142400380800360800380400407000406c001828003e82001a33003e78003c74003a64003200001a00003400003a68004274004484004680000a1000460400080400468b00488c004604000c04004a90001018004c97004e98004a24001c24001c20004e0c000e0c001e3800161c00223c00202c002447002848002640002a50002a4c002c54002e5b00305c004614003808003008004a04002400 4 28) = true := by decide +kernel

private lemma bx_a1r0_f8 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 55964 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f8 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r0_f9 :
    ckA 10 64 1 4 9 11260 26 0x98407940694095409830783059305830843095208420841054103510341052104210084005200420051004100832083304120413 [] [] [] (.LM 36 0xe04000c04000a0400080400141c001218001414001210001828001624001a30001a2c001c37002038101e3900203c10263d13223d002644132c45002640002c4c002c44002e5800305f003260003208002a08002a5000245200244400223c001e38001c2000100c002000 1) = true := by decide +kernel

private lemma bx_a1r0_f9 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) (hpm : PmFor 11260 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r0_f9 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e] (by exact .nl)

private theorem ok_a1r1C :
    (iniOk 11 1 11 0xa9409840794059309430293009300832083379306930 ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6 && ckA 11 32 1 4 9 18452 11 0xa9409840794059309430293009300832083379306930 [] (ini ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6) [] (.L 16 0x80009001008000008080209000209001000000e02001220000e18000c1400081600142400100400020000080c001408 2 8)) = true ∧
    (iniOk 12 1 12 0xba40a9408a407a405a30a4302a300a30093209337a306a30 ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6 && ckA 12 160 1 4 10 18452 12 0xba40a9408a407a405a30a4302a300a30093209337a306a30 [] (ini ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6) [] (.L 17 0x80009001008000008080209000209001000001223000e02001424000e18000c1400081600162800100400020000080c001608 2 8)) = true ∧
    (iniOk 11 1 24 0xa93198317931593194312931193109410931a51065105410351052100430042004100210083204120413083375206520 ⟨true, false, 2, 5, 6, 7, 0, true, 2⟩ 6 && ckA 11 0 1 4 9 18452 24 0xa93198317931593194312931193109410931a51065105410351052100430042004100210083204120413083375206520 [] (ini ⟨true, false, 2, 5, 6, 7, 0, true, 2⟩ 6) [] (.L 83 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e2106000900224000141c001e0800141000244700243f00264800162800262000162000284c00182c002a53002c54001a30001218001c37002e5800244400203c00282c00282400262400242000122000101c000018002e14002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 12 1 24 0xba31a9318a315a31a4312a311a310a410a31b51065105410351052100430042004100210093204120413093375206520 ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 6 && ckA 12 128 1 4 10 18452 24 0xba31a9318a315a31a4312a311a310a410a31b51065105410351052100430042004100210093204120413093375206520 [] (ini ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 6) [] (.L 83 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e2106000900224000141c001e0800141000244700243f00264800162800262000162000284c00182c002a53002c54001a30001218001c37002e5800244400203c00282c00282400262400242000122000101c000018002e14002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 12 1 24 0xba31a9318a315a31a4312a311a310a410a31b51065105410351052100430042004100210093204120413093385207520 ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 7 && ckA 12 64 1 4 10 18452 24 0xba31a9318a315a31a4312a311a310a410a31b51065105410351052100430042004100210093204120413093385207520 [] (ini ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 7) [] (.L 83 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e2106000900224000141c001e0800141000244700243f00264800162800262000162000284c00182c002a53002c54001a30001218001c37002e5800244400203c00282c00282400262400242000122000101c000018002e14002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 13 1 24 0xcb31ba319b315b31b4312b311b310b410b31c510651054103510521004300420041002100a32041204130a3385207520 ⟨true, false, 2, 5, 6, 9, 0, true, 2⟩ 7 && ckA 13 320 1 4 11 18452 24 0xcb31ba319b315b31b4312b311b310b410b31c510651054103510521004300420041002100a32041204130a3385207520 [] (ini ⟨true, false, 2, 5, 6, 9, 0, true, 2⟩ 7) [] (.L 83 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e2106000900224000141c001e0800141000244700243f00264800162800262000162000284c00182c002a53002c54001a30001218001c37002e5800244400203c00282c00282400262400242000122000101c000018002e14002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 11 1 15 0xa94098407940694098307930693059309430293009300832083375206520 ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6 && ckA 11 0 1 4 9 18452 15 0xa94098407940694098307930693059309430293009300832083375206520 [] (ini ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6) [] (.L 44 0xa00090014000014080a04010a1a09001a080d12090012080900090012000904010918090018080c10090010080800090010000804010816090016080b02090002080b0e0501000900182000161c00182f001a30001a2400142400122000101c000e18000c14000816001c34001a28001824001620000e0400020000080c001c08000008 2 10)) = true ∧
    (iniOk 12 1 15 0xba40a9408a406a40a9308a306a305a30a4302a300a300932093375206520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6 && ckA 12 128 1 4 10 18452 15 0xba40a9408a406a40a9308a306a305a30a4302a300a300932093375206520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩] (.R 23 0x816090016080b02090002080b0e05010009001a2400142400161c00182f000e26001a30000e18000c14000816001c34001a28001620000e0400020000080c001c08000008 8 2 20 9 2 26 (.L 12 0xa00090014000014080a04010a1a09001a080d1209001208090009001200090401001208 2 10))) = true ∧
    (iniOk 12 1 15 0xba40a9408a406a40a9308a306a305a30a4302a300a300932093385207520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7 && ckA 12 64 1 4 10 18452 15 0xba40a9408a406a40a9308a306a305a30a4302a300a300932093385207520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩] (.R 23 0x816090016080b02090002080b0e05010009001a2400142400161c00182f000e26001a30000e18000c14000816001c34001a28001620000e0400020000080c001c08000008 8 2 20 9 2 26 (.L 12 0xa00090014000014080a04010a1a09001a080d1209001208090009001200090401001208 2 10))) = true ∧
    (iniOk 13 1 15 0xcb40ba409b406b40ba309b306b305b30b4302b300b300a320a3385207520 ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7 && ckA 13 320 1 4 11 18452 15 0xcb40ba409b406b40ba309b306b305b30b4302b300b300a320a3385207520 [] (ini ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩] (.R 23 0x816090016080b02090002080b0e05010009001a2400142400161c00182f000e26001a30000e18000c14000816001c34001a28001620000e0400020000080c001c08000008 8 2 20 9 2 29 (.L 12 0xa00090014000014080a04010a1a09001a080d1209001208090009001200090401001208 2 10))) = true ∧
    ckA 11 64 1 4 9 18452 52 0xa931983179315931943194212931a51195116511a41184115411193135115211094109310511a940984079406940954094307520652094202930a5109510851075106510941084107410541019303510341052104210094009300430051004100832083304120413 [] [] [⟨true, false, 2, 5, 6, 7, 0, true, 2⟩, ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩] (.R 844 0x340802266913500900504c28024d00260428384d281e4d28383d135c09135c05005070005c4c2822712e124d0050440026242e5e4d095e4d015e4d280e45135e09005e4c00501c2810712f384d2f1e4d2810452f383d28101d005e700050202f36712f603d30283d280421005e6c006050001008281e712f2e6d3020512e384d2e1e4d2e383d084609005c70005e5c00604000503c0046202f30712e30712e04712f306d2f305d280445302a4128003d23202128041d1c2009082009005e60005c60006054005044004640002208002008000e080050002f1a612e1a612e00612f1a5d300e5528004523004128041d1100091000090700092e0401280401230401005e34005c3400601c005c000046000004002f56612e56610256452b30452f56352e56352356210256212b302130561d02561d2b1a1d2e56012356010256012b30010056600056341848ad0d48ad0056902b36912b30912f566d2b36612f565d0256452b36452b2e352356210256212b362102561d2b2e1d2356010256012b360100566c00565c1b4aad174aad280471231e4123383d23382111380910380908380900569400467000565c00563400561c0038080026082b38952b36952b38912b30912f56712e56712356710256712b386d2b38612b385d02564d2b384d2b1e45231e4123563d2b383d2b38352356212b38212b381d2356012b3801005670000e081c4ead02304502301d00569c0046200030080022080020080010082b389d2b36952b30910256612b384d021e45231e41021e4123563d02563d2356210256212b1e0100567000566c00566000564400563c0056202b52712b526d29386d2b52612938612b1e4d2b1e452b523d29383d2b522129382100527000501c0056002936712936612e023529362128021d0d06050706052b520129360100526c00526000060400520029586d29586129583d030e052958012c1e0100586c00586000583c000e042c026d2c02612c023d1b38051838051338050f38051836050736050336050d1405071405001a2800141c0038040036040026040d2e290a2e1d1338051c0a051b0a05180a050f0a05002e28003814003614003014001e142e227129026d2e22612e0e351718292e221d1c08151b08151808150f08151b38111838110f38111836111b0805005c44002e30002e280038100036100712b90414712f0c71040c712f0c6d2e12612f0c610c1c5d0a1c5d3016553016512f0c4d2e124530164130163d17383917303910262d0f262d1c1c291c182913162509221d1c36191c26191b26191826191316191b0c11003838003038003830002a2c00282c00262c003828003024002224003618003610040c6d1c16391816391c123118382d15382d14382d13382d1c12291838251338251138251836251136251b2e1900384c00382c003824003624002e180916712f0c711c1e4d1c1e391c362d1c1e2d1b16251c30191b30191730191c1e19170619180c1100383c00362c003018000c0c0058001c283d1b2e2d1b2e25171625181a1906100d2c0201003850002e2c002e24001a180010180002002f22712f0c712f226d3024652f226125365d09165d2f0e5d1c20511c1e511c204d1c1e4d301c491c203d1c20392430352f0e351c302d1b302d17302d1c202d18162530221d2f221d1c22191b22191822191722190d22190822191c2019072201012201010e01004a6c00486c004860006044005e4400384000603800302c003228005220002218003010002200002000001e00015cc11c04bd305eb91c04b92f60ad3046992b4e952b4e911c4a911b4a91305e8d2d4c8d1c048d283e7100227125386d00226d2f0c6d3024650022610418612f0c6124006125365d2f065d1c22511c224d1b224d18224d3018491c3045142a45132a45171a45301645091645091445010e452f0c451c30411c2a411328413016411c303d30163d04143d1c30391718393016392430352e12352f0635192431181a31171a312d12311b1c2d181c2d111c2d101c2d0f1c2d181a2d17122d192429111c290f1c291218291118290f18290d1829260229181a25171a251718250d18251116250d16250c16251022212906211b2e1d182e1d15221d00221d181a1d0a181d30061d2f061d1b1c19181c19111c19101c190f1c190e1619170e19110e190d0e191c08190f14110c141129580d1b2e0d305e092d4409264409070a052344011c30011130011030010f3001112c01102a010f28011b220118220107220100101800100c00382000222000221c00305400304400303400302000301c000e14000a04003000005c98005a98004c8c00608800366000365c00364400362000361c00141400141000360c005c08004408005c04001404004400003600005a9b005a8b005eb8005eb4005e8c00386c003860003854003844001828005e24001824003820005e08005e040038000060bc004a70004870003a70001c3000602c001c2c001c280060040062c3003c770064c40056a4003e78003e70002a50002a4c00284c002c44002a4000224000283c00223c00203c00243800243000202000181c00580c005008005804005004004604003600003000002200002000001e000054b20054ae004ea2002a53002a4f002a4b001c46001c42001c3e0066c80064c40060bc0060b8005eb8005eb4005cb40060ac005eac005cac0058a40056a400569c00549c006098005c98005a98005694004e94005690004e90004a9000608c005e8c005c8c005a8c00568c004c8c006088005a88004c8800468800488400507c00407c003e78005e70005c70005270005070004e70004a70004870004670003e70003a70004a6c00486c00386c004860003860003660005e5c00385c00365c00305c003854003054002c54003850002a5000384c00364c00344c00304c002a4c00284c003248003844003644003044002e44002c44002a44002844002644003040002a4000284000264000224000303c00283c00263c00223c00203c006038003638003038002e38002438002238002038001e38005e34003834003034002e34002234006030002e30002430002230001e30001c30001a3000602c00382c002e2c002a2c00282c00262c00222c001c2c001a2c00182c005a28002228001e28001c28001a28001828005e24005c24005a24003824002624002224001a2400182400162400142400382000362000302000222000202000601c005e1c00381c00361c00301c002e1c00221c001a1c00181c00141c00101c005e18003818002e18001a18001618001018000e18001414000e14003810001210000c10000a1000660c00600c005e0c00360c002e0c001a0c00100c000e0c000c0c006008005e08005c08005a08005608005008004c08004608004408004008003808006004005e04005c04005a04005804005204005004004c04004604003804000a04000804000604000404004800004200003800003600003000002c00002a00002800002200002000001e00000400 2 26 23 2 25 20 (.R 0 0x0 26 2 15 25 2 15 (.LM 67 0x1804015a31014c31265c052d32050c3205005c98005a64005a30004c300032300018040c60992e32990c60652d5c65304c652d14310c3205006098005c64005a280032043032992e5e65014c653046653004652d4c2930440900608c006088005e64004c64004c280060081960bd30329930328d3032892f46652e46652d46652646652646312332312646292332293032091946050060640046643032892344653002650044640032043004892f04652e04652d0465260465230465220465303209190405003208 1))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r1C (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 18452 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Mf_CE_k : Ru n d b true false (3) (e) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r1C.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_k : Ru n d b true false (2) (5) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r1C.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_C : Ru n d b false false (2) (5) (6) (e - 2) (2 * (4) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r1C.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show k + 1 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1C.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r1C.2.2.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .cs (h_Mf_A1C1_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_A1C1_C.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r1_1012n :
    (iniOk 11 1 30 0xa93198317831683158318431842184110841a8309830793059309430a420742054202930641054103410421009300410083204120413083379316931 ⟨true, true, 3, 9, 6, 7, 33, false, 2⟩ 6 && ckA 11 32 1 4 9 16914 30 0xa93198317831683158318431842184110841a8309830793059309430a420742054202930641054103410421009300410083204120413083379316931 [] (ini ⟨true, true, 3, 9, 6, 7, 33, false, 2⟩ 6) [] (.L 81 0x260900004c00260800344d001c4d131c0900344c0026381a024d13023900024c000238001c080e300501364d0e120900364c0030380012080e04611b384d0e000909000900384c0000081c3a4d003409000260003a4c0034080104611d044d1c044d01044d0016391812390e1a251d02091c02091a020913280900280800026800284c00264800224a003a70003a0400380400386c00026c002240002030001c2c001a2400326e00326a001e3b001e3700142e000e32003a7000006800326000305c002e58002c54001c3400002c000024003024001424001220001018003a14000e14000208003008002a08000c10001e0c 2 0)) = true ∧
    (iniOk 12 1 32 0xba31a9318a31693159319431942194110941ba40b940b930a9308a305a30a430b420742054202a3064105410341042100a30041009320412041309337a316a31 ⟨true, true, 3, 10, 6, 8, 36, false, 2⟩ 6 && ckA 12 160 1 4 10 16914 32 0xba31a9318a31693159319431942194110941ba40b940b930a9308a305a30a430b420742054202a3064105410341042100a30041009320412041309337a316a31 [] (ini ⟨true, true, 3, 10, 6, 8, 36, false, 2⟩ 6) [] (.LM 85 0x2c20162621002c4c000258012a59000254011c55152639002638002620132a39131221002a38002624150439131a250e2809002838002634151239140439131235132a25000238002a24001c080e34051528250e12090034380028240012080e04691404250e00090900090000080038090002680038080104690104550016391a12390e1a251c0209002808000270002a4c00284c002648003a0700224a003c74002240002030001c2c001a24003672001e3b001e3700142e000e32003e7800007000366800346400326000305c002c54002a50001c3400002c000024003424001424001220001018003e14000e14003408002e08002a08000c10001e0c 8)) = true ∧
    ckA 11 64 1 4 9 16914 55 0xa931a83198317931783169315931583194318431a5219521942184219511a411841154111931341192114211094108410421a84098407940694095405930a5209520a4209420542029303520a5108510651094105410193035103410521042100930052004100832083304120413 [] [] [⟨true, true, 3, 9, 6, 7, 33, false, 2⟩] (.R 1045 0x6608333809006670336471006470326871006870006608346c71343a71323a71340471336409345a090068b4006874006474006c700064083404b5346a75326a75340475320475366a71346a71326a71340471320471326809006a74006874006a70006870006808350475340475320475350471340471320471351e09341e09321e09001e080f400900403c204e3d004e3c27023d001e0427543d20543d0f540500543c2a343d2a0a3d005468001e142a2c692a603d27603d20603d05603d01603d00545800603c2a2c692a4e592a40592734592034592a025927343d20343d30183d0f34150f32090f3405004e68004068005458004e58004058001e30003414003208003404002c04272c69202c69052c69012c692a60592760592060590560590160592a32592a28592a32510c603d2a323d1632150f321519280900546400605800603c0032140028083506753506713604712a286530125930283d1626251928150f24151d380d365a09142409006cb4006050005450002c4c002814002414003a0c00380c0068080024083604b5360471056059273259203259056051302c512a245105245116124d27323d20323d1254151d040d1c040d346c091206091632050f3205004e64004064006058004e58004058005448002c24002814006c080006080032042a2865272865202865012865301659271659201659091659304e512a4e513040512a40512a164909602d27562d20562d192815140215364009034009144e05144005006c80004e5000405000602c00562c00542c00400c360c812724512024510124512a1649304e2d2b4e2d2a4e2d200c0d125005124e05121605005048004e48004048004e2c00402c004018002c14002808002408002c040016042028490228492a0c49280c49270c49200c49300c2d2b0c2d2a0c2d270c2d200c2d304e192b4e192a4e19204e191616151440091616050b0a0500405000404800402c005018004e18001614144ec1144ea91200810b00812000512858192758192058191208150b08151216112b400924400900406800406400402800402400402000401c004010004008004e80004c80004e500058180024100016100040002006d9144c9d2050992c02191202110b021120560d20500d120c050b0c050b06052058010050800054a0005888005880004c5000560c001604000c040006040058002006d91456c12050c12050b13158a13058a12f58a12a58a130589d1454992c50893656813654812a064928064927064901064930062d2b062d2a062d27062d01062d3006192b06192a061928061927061901061920500d304e0d2b4e0d2a4e0d304e05034e052c02010062b00060b0005eb0006cac006ca80058a000609c00569c006080005680005650005450005048004e48006030004e2c005018004e1800500c004e0c0002000c5cc13154b13054b12f54b13658ad3658a92c4ea1034ea1124ca1064ca1034ca12c02a130589d2b589d124c9d0b4c9d064c9d034c9d3058812b58812c4e812b2a512a2a512c061927580d2c4e09300a05010a01006cb00058a800589c005880005654005454004c48005c30004c2c004c1800601400580c004c0c005804000a003606b12c02a92c029d2750992c02812b58552a58552a06492606492e14312e10312b062d2a062d26062d2c0619260619305415120c150b0c152008151a08151908151206150b06152a02152002152c0a0d2b0a0d2a0a0d260a0d275009284c09300a052c0a05060a05030a0505080101080100509c00509800585400343c005c30005c28004028006220005c20004020005414004014000c14000a10003a0c000a0c006c08001408001008000608000a040008000206d90854c50c54b90a54b90854b92856990304752c00551a323d1a283d3014312a10312a08312a10292a08292008292a08212008212c0a190610151a08151908152a02152002153110110b101105101102200d05100d080c0d0a0809080809051005080805041001040e0100323c00283c00243c002008001c42001c3e005698001c30001828005420001820001620001420001018004c1400181000141000101000100c001004005800001000000e000556c13056b12b52990552992a14312b0a2d0b22212a08210822191222150b22150c22110a2211082211310e110b0e1108220d2c52092b52090822052c2201082201072201052201081401005844005814005614000e100058ac0058a40056a400584400542800222000621c00221c00521400221400221000200c0022040022000014002c60a52b60a50560a52c0e452a2629132225110e2111121d1112151112110c12110b12110a1211102e0d17160d1112050908050a26011314011112010712010412010410010012100012040060a4005430002e2c00262800222400161c0012002b60d92a5cd9205cd90f68c90760c50460c5075cc50754c5044ec53666c10b66c10366c1075cc10754c1044ec1014ec13666b90a60b90856b90854b90754b93464b52e60ad315ca9305ca92f5ca92f4ca91302a90c02a92c60a52b60a50560a5305ca5305aa52c4ca52b4ca5054ca5315c9d305c9d2e549d2b549d2f5a992c54992b5499055499305c813654812b54813204753204712038692a02692702692038652a02652702651a32591a32513012512a124d2a0e492226450014451a2c3d19283d12283d12163d301431041031172c2d172a2d151a2d11142d04102d2a0e2d33062d30062d1322291312291426251126253014252a0e253114210b142100142112221d0b221d31121d30121d0b121d00121d2c101d111619111419081419010a19091015090e151a38111938113102113002112a0211050211336c0d2c6a0d276a0d172a0d151a0d11160d11140d08140d0a0c0d325a092f5a091938092a4e051a38051938050c26051126010926010a1601091601081601071601004e80002c2c0058a800549c00549800549000548000546800546400305800542000541c005414005410005404000a04006ca8005ca8005ca4005c9c005c80003260003258003250005c1c00141800581400561400101400141000101000140c0066c00062bc0066b80060b80060b400346400345800662c00222c00622800602800222800602400582000562000222000221c002218002214006a0c00660c00220c0060040066c70066c300366b006cd0006ad0006ccc0068cc006ac80068c80066c80068b4005498005098004c8000386c00386800386400444c002c4c00284c00584400264400283c002a3400262400141800381000140c003804002604001600005eca004a9a00284f001836006cd4006cd0006ad0006ccc0068cc006ac80068c80066c80066c00062c00062bc0066b80062b80060b8005eb8006cb40068b40064b40060b4005eb4006cb0006ab00062b00060b0005eb00062ac0060ac005cac0058ac0062a80060a8005ea8005ca80058a80056a8005ca4005aa40058a40056a40062a00060a0005ea00058a00056a00054a0006a9c00629c00609c005c9c00589c00569c00549c00509c005e98005a98005498005298005098004e98005490005090004e90004a8c005088004e88004888004684006080005c80005680005480005080004e80004c80004880004480004c7c004278006474006c70006470004070003a7000386c005468004e68004068003868005464004e64004064003864003464003260003458003258003058002e58002e54003450003250002c50002a5000444c002c4c00284c002848005844004444002644002444002e40006a3c00683c00323c002c3c00283c00243c002a34006030002630002230001e30001c3000662c00602c002c2c00242c00222c001e2c001a2c006228006028005c28002628002228001828001628006224006024005424004024002224001824001624001424006220005c2000582000562000542000222000182000162000142000122000621c00601c005c1c00581c00541c00401c00161c00121c00101c006c18002418002218001618001418001018006014005814005614005414005214002214001214001014000e14000c14006210006010005410004e10004810004410004010003810003410003210001210000e10000a10006c0c006a0c00660c00600c00380c00240c00220c001a0c00160c00140c00100c000c0c000a0c006408005e08005a08005208004e08004c08004808004008003e08003a08003808003208000808006204006004005804005404005004004e04004804004404004004003804003404003204001204000a04000804000604003c00002e00002a00002800002600002400002200002000 2 51 33 2 49 33 (.L 90 0x220a11004414004410220215220e1122021100441c00440407488904488922221d24081d22580500444400588800488800444400481c004810004808074091074089221245220e4524121d22121d24121122121124500900482400442400481c00441c00401c005008094091074091114089094089074089244e81224e81071281110881201045200e45200a45201425200e2520082520101d20081d200815240211220211285e09245005225005244e05224e05005490004e90004e880056a800509c0050900050880050040062b00062ac0062a0005ea0004044004028004020004010005e083104b13104ad3104a12f04a12010452004292004212004112f62090a6209086209046209006208 4 34)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r1_1012n (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 16914 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Mt_CE_n : Ru n d b true true (3) (e) (6) (e - 2) (2 * (n - 2) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r1_1012n.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_1012n.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r1_1012n.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))

private theorem ok_a1r1_2012n :
    (iniOk 11 1 29 0xa931a83198317831683158318431842184110841a840a51095106510a41094108410741064105410341042100410083204120413083379316931 ⟨true, true, 3, 9, 6, 7, 33, false, 2⟩ 6 && ckA 11 32 1 4 9 16916 29 0xa931a83198317831683158318431842184110841a840a51095106510a41094108410741064105410341042100410083204120413083379316931 [] (ini ⟨true, true, 3, 9, 6, 7, 33, false, 2⟩ 6) [] (.LM 131 0x480030490014490030480024281802491202290002480132490032481936490036481b04490036081b1c090036381b22390036441b1a450036341b203500364011346d10346d1038690034440038401034711a20450034401032690032401914410020280a0041000040001a41000034002235000044002045000040100401002008101e09001e081902290f14090002280014080116290216290b300900022c00302c0b18050b1861001c450136311836310000380036300c386d0006391c1a310a000900040d0038340000081c1c350030090038380030080b02610104490004491b18411a18411c0a391b020918020900026000386800366800360400340400366400346400026400366000203c002234001c34002030001a3000182c001c14001c08001c0c002e66002e6200123a00122e00122a00386c003868000060002e58002c54002a5000284c00224000223800203400363000343000022c000028001e2800162800122000101c000e18003814000208000008002608002408000c1000220c00040c 18)) = true ∧
    (iniOk 12 1 31 0xba31a9318a316931593194319421a511b41194110941b940a940b930a9308a305a30a4302a3064105410341042100a30042004100932041209337a316a31 ⟨true, true, 3, 10, 6, 8, 36, false, 2⟩ 6 && ckA 12 160 1 4 10 16916 31 0xba31a9318a316931593194319421a511b41194110941b940a940b930a9308a305a30a4302a3064105410341042100a30042004100932041209337a316a31 [] (ini ⟨true, true, 3, 10, 6, 8, 36, false, 2⟩ 6) [] (.LM 94 0x16240b04250016080b020900022c01242d00242c0b00490000480036490036481b0249000248012c49002c48161e49002c3c16263d002c4c0f205916224d162241002c44160645110a0d002214110c15002218111019000258002220010459111221162e09002e58002224002e080012081604451104251104191700091600090b000909000906000900000800360900360801044900044913203d1b020900220800026c00264000224000243c00203c003807001c3e003a70001c34001a3000346e00142e000e32003c7400006c00346400326000005c000058003054002a5000264800264400002c000024001424001220000018001018001014000c14003c10000e10000208000008002808002608002408002c0c000a0c 9)) = true ∧
    ckA 11 64 1 4 9 16916 55 0xa931a83198317931783169315931583194318431a42194218421a4118411541135115211094108410511a8409840794069409540a83098307830583094308430942029302830a51095106510a4109410841054103510521009300830043005200420041002100832083304120413 [] [] [⟨true, true, 3, 9, 6, 7, 33, false, 2⟩] (.R 701 0x315e09005e083360093260093160092f6009335c09315c09305c092f5c09006608006208006008005c08335c09315c09305c092e3809342a09322a09005c70002a081c52b929367115380900526c0038541b54a52e42711c4255154209005c8400546c0042541b5ca92e36851536851b5c552140551c4055154009005c6c0040542e406d205c55005c802e08812036712104712004711c3655203411343809323809003808006870006470005c6c00426c00386c00406800366800326a00325c002e5000125200120c0068080200d11c26c932145532262909240d34200100644c00684000240c1c26d1136cc91368c9342641126a0d006c4c00684c006a48126cd51268d5126cd11c1ed11c14d11c1ec936244d341e4d321e4d34144d32144d34143d32143d006c4800683c00643c0068280064281268d90f68c90a68c934243d342429006854006454005c540068482e6a552e56553530553430553230552b2c55342649006890006a6000686000646000565800684c341291353a61343a61323a613506612b0e59346a4d181c0d006a74006874006474006a4c004824002c1c001c0c090091321e75351c75341c75321c75321e6132145535004d351c49341c49031c49321e2916021d0e6a0d163a0500643c006a38006838006438003a04002c04006a000048001d6cd5186cd50e6cd51d6cd1186cd10f6cd10e6cd12412d11d6cc9186cc90f6cc90e6cc93556b9166cad011e752b1e59011e592e1e552b1e552e12552b12552e06552b0655361e4d361c492e563d361e392e56252456252e560d166a053556050f5605245601351e012b1e01006aac006c74006a74006c60006a60006c58006a58006c3c006a3c00563c00562400560c0056000048000f20d53558ad0958ad350ead352c75361e75341e75352c61361e61341e61352059361e592b1e59351249341249356c4136203d34203d2b203d2b0e3d2c6a252b0e25240e2524561d2b0e0d2456010924012b0e01006ab00054a4002c4c006c40006840005640003a3800242400561c0112d53512b12a0ea5361e4d161e4d36144d351249341249161e413606413506413406412b06411600411c263d1d24391c2629131e29121c252b521d2e5209290e090958050f2601161e0100263c00203c002438001e3800200c002000001e00001a42001a3e001a3a005824001a2000521c00501c000e080754a12c0e252c0c252b0c250d182129581d2b6c0d075409006cac00182000581c00541c0012183658ad0760a92e086d0c0c212c021d2b021d29021d0c16190916192b580d070a05091e01071e01071201071001000e0c006cb00060a8006a1c001e1c00121c001618000e14005c1000580c001e000010002b5cd91206d90f06d90e06d91c5ac90e12c9325ec13666b93566b91566b90366b91556b92f54b90410b93666b10366b1335cb13356b12e56b1335cad0760a9305ca9305aa92f5aa90750a92e58a52e56a52a56a52a50a50756a1345c912e0281362a61362a591c30551b30552b0c553506553406553306552e06553614490914491d2c3d36143d07123d01123d1d2c39361439131e29121e290e1e29340629326a250b18251514250f1425001425010e25001a210014211518190910190b0a19071615070215346c0d336c0d121e0d0e1e0d0f140d325a09305a092f5a092e58052e56052b52051d40050f2c010d2c010a1e01001e28001e0c005290002c48002c40006c3c002c3c000e04002c00005cb00058ac0056a40056a0005690006c5800305800305400303c00581c00561c00161c00581800561800161400580c0058040056040056b2005cb0006cac005cac005ca8005ca4005c90006c60003a60003a58003a48003a3c00182c001818005c040062bc0066b80060b80060b4003c74006a54006854006654001a30006828006a24006824001a20006a0c00680c00660c002c000066c70066c3003e7b006cd0006ad0006ccc006acc0068cc006ac80068c80066c8006ab80056a00052a000509000407c004074005a70003a60003660003a58003654003054002c54002234006424004010001010004004005eca004ea2002447001456006cd4006cd0006ad0006ccc006acc0068cc006cc8006ac80068c80066c80068c40064c40066c00064c00062c00064bc0062bc0060bc006ab80068b80066b80062b80060b8005eb80064b40060b4005eb4006cb0006ab00066b0005cb00066ac005cac0058ac005ea8005ca8005aa80056a8005ca40058a40056a40054a40056a00054a00052a0004e98004c94006890005c9000569000529000509000508c004a88005c84005c8000428000407c006c74004074003c74006470005a7000427000407000546c00426c00406c00386c003668006c60003a6000386000366000325c006c58003a58003058006c54006a54006854006654006454005c54004054003654003054002c54002e5000384c002c4c006c48003a48002c48002648002c40002640006c3c003a3c00303c002c3c002a3c00263c00243c00203c006c38006a38006838003038002c38002438001e38002c34002234002a30001a3000182c006c28006828006428002a28002428001e28001c28006a24006824006424002a24001c24001824001624001424005c20001820001420001220006a1c00601c00581c00561c00541c00161c00121c00101c005818005618001618001218001018000e14000c14005c10004010003610003410001010006c0c006a0c00680c00660c005c0c002a0c00240c001e0c001c0c00140c00120c000e0c006408005e08005c08005a08005408005208004808004608004208004008003808006a04005c04005804005604005204004804004004003a04000e04000c04000a04004400002c00002600002400002000001e00001a00000400 49 2 33 51 2 33 (.LM 20 0x481c07509128481d24041d24021d245205004804005290005090004808246809006808346409006408346609326609346209326209006608006208 7)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r1_2012n (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 16916 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Mt_CE_n : Ru n d b true true (3) (e) (6) (e - 2) (2 * (n - 2) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r1_2012n.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2012n.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r1_2012n.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))

private theorem ok_a1r1_2130 :
    (iniOk 11 1 18 0xa831983179317831a4219421842174218411541135115211051104120413083274116411 ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6 && ckA 11 0 1 4 9 6180 18 0xa831983179317831a4219421842174218411541135115211051104120413083274116411 [] (ini ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6) [] (.LM 51 0x1c080e0209001c040e1e050f1205001e240f1625001e2c0f022d001e040f1405001e280f0029001e000f02010f0401001e040000080f20050014090020040014080f18250e16051004050a020900203c00182400160400140000182f00182b002240001e38001e30001a30001c2c00162400140400120400020000002000101c000e18000c14002208002008001e08000208001a10000a0c 2)) = true ∧
    (iniOk 12 1 38 0xb421742154215411351152110511ba40a9408a406a40a54095405a305930a4309430a520a42094202930b510a510b41094105410193034104210094009300420093304120413093274116411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6 && ckA 12 128 1 4 10 6180 38 0xb421742154215411351152110511ba40a9408a406a40a54095405a305930a4309430a520a42094202930b510a510b41094105410193034104210094009300420093304120413093274116411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6) [] (.L 127 0x182a45003054002a44183455153445003454002a48002434001a20001008084809004820084291004220210e2100421c21481d00481c080091070091000e2100001c001e1d211e1d00003c00423c0f02010f0285011a3d00023401163501482d00482c0b269100484c24344d00486824246900484824324900344c0032481a244d1934490034481a2249004864003444131c91242e65241a491a2845182845241c35011c3500485c00284400483800023800480817009117429124468500365d141645240439010439141e2d0f1a2d00041d240209001e1c00283c00262c003050002c4c00346000345800345000366800365c00386f004800004684003a70001e34001c08004a93004a8f00183a00183600488c00480400020000008800028400448400428000407c003c7400006c00346400425c00325c002e54002648002a4400244400203c002638002434001c3400222c001a2c00182800142400161c00101c001218000008000e08003c14004a10000c10003e0c00200c001c0c 17 24)) = true ∧
    (iniOk 12 1 18 0xb931a9318a318931b421a421942184219411541135115211051104120413093284117411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7 && ckA 12 64 1 4 10 6180 18 0xb931a9318a318931b421a421942184219411541135115211051104120413093284117411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7) [] (.LM 52 0x1c080e0209001c040e1e050f1205001e240f1625001e2c0f022d001e040f1405001e280f0029001e000f02010f0401001e040000080f20050014090020040014080f18250e16051004050a020900203c00182400160400140000020000182f00182b001026001002002240001e38001e30001a30001c2c00162400140400120400101c000e18000c14002208002008001e08000208001a10000a0c 2)) = true ∧
    (iniOk 13 1 38 0xca31ba315431c421842154215411351152110511cb40ba409b406b40b540b430b520b420a4202a30c510b510c410b410a41054101a30341042100b400a3004200a33041204130a3284117411 ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7 && ckA 13 320 1 4 11 6180 38 0xca31ba315431c421842154215411351152110511cb40ba409b406b40b540b430b520b420a4202a30c510b510c410b410a41054101a30341042100b400a3004200a33041204130a3284117411 [] (ini ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7) [] (.L 355 0x1e101d003c20003c1c1e42211e0e211e421d1e221d1e1c1d003c4400422000421c00221c001c1c0010080700851e1c45210021000e2121021d011c1d1e1c1d11101d0e101d080e09000238003c3800001c00101c012e390120391e20391e1a390104391e2035073e2121201d01201d00201d1f201d1e201d0e1a0900025c004240000240000040003e40003c40003c34001a0817160510020110027d1002790d0279011a5d211a41011a410116410016411f164100022d1f022d0d020900423400023400022c21164101164121163501163501422d00422c0b28851e1635004250003c2c0b4079212e5100425c00402c0b2881212a5d21285d212a51212a2d00425400405000402c154085202a51202a2d004054202455004048124681202855004050004648202e51232649002e5000464c13488d0d02850d480517265100484c002e4c00483421045d01045d17244d241a4d1e1c451e1a41241c351e1c35002e48004838003c38002e2c000020003e20002e080e4a91170285140285150085174a05144a050e4a05251c5d211c5d011c5d172a491e2e39172a2d15242d0004211f04210100091f0009170009000054004a50002a48004a38002e3800000812408d001655251c51211c51011c51151649001641000e411f0e41251e39211e39011e39171a39211e35011e3521042100042111201d004209004a04004804004a5c004048004a3c00423c00023c002e3400422c00002c003e2c002a2c00421c00201c004208002e081704950d049113068d173e85123c81153a8125040524040521007d214079013e79122c790b285524244d031a4d230449071c451e0645071c410016411f06411e064125043d21043d01043d1e2e3517263517203515202d101a2d21042d01042d00042d1f042d111c21101a1d21041d01041d00041d1f041d08041d2102091f00091720090d200d131a0d001008001c20001c1c00283800282c002c50002c48002e58002e54002e50002e4c002e40002e38003c5c00305c00326300428000420000020000427c00407800346400425c002238001e38002034001e34001c34002008001e0800260c001a0c004487004483003e06003e0200183e00183a001836004a9000488c00468000428000420400420000020000427c00027c00007c004078000278003e78004074003c74003a7000366800346400425c00405c00025c00005c003e5c003c5c00305c003c58002e58004054003a54002e54002e50002c50002a5000484c00284c004848004648002a48002648003c44003e40003c40002e40002a40002240002e38002838002238002038001e38004834002634002034001e34001c3400242c001a2c001828001424001c20001a1c00161c00101c001218004a08004808004608000208000008002408001a08001608001008000e08003614004410000c1000460c003e0c003c0c00380c00260c00220c00200c001e0c001a0c 7 30)) = true ∧
    ckA 11 64 1 4 9 6180 39 0xa421542135217411641154113511521105210511a940a840984079406940a540954059308430a52095202830a5109510a410941084105410193018303410a2104210083004200832083304120413 [] [] [⟨true, true, 1, 4, 6, 7, 0, false, 3⟩] (.R 353 0x221c0d004438221a392218391c18392344311c44312342311c42310044340044300042300c0471223035223031231e31221e31211e31021e3100463c00443c00423c003034003030001e08231a3d221a3d211a3d021a3d21183d234235224235184235024235184231211a3121123100423400422423203522203521203502203521062500464000444000424000420c002008231c41221c41211c41021c41211a41210041211c3d21183d21003d2342392242391c4239024239211c35211c31211c0d211c010046380044380042382340392240392140391c4039024039004038200e3900401c20481d00481c1c2e31243e1d002e30003e1c212e391c1e31171e311f3a1d00383c002e3c002e38003a1c1c1a3d171a3d17183d1c1a39171a391c2e35171a31243c1d1f3c1d1d3c1d002e34003e1c003c1c202a45212c35202c35172c351f261d1e261d13141d002a44002c340026281524451f1245181835161835182c311312292424251f2425132425002444002438002c30002424003c1c074a910924911c40851840851640850c4085024085103a850f3a85003a852342812242811c4281184281024281112a81213e75233671200471202c61243c49203c492400492000491f00491e004912124521004120004117203d21003d20003d0f2039120039172035181835212c31202c31182c31172c31162831181e31161e31132029101a291f2425132425121e250f18251e001d1d001d203a011f3a01071c0100423c00243c002438002424002400003c4c003c48002a48002a44003c00004078003e78004074003e74004058004054002c54002c50003e4c004048003e4800404000403c002c3c002c34004008004000003e0000488000487c004878004260004058003058004848003263004a9000467000447000427000466c003464004260003838002e38003834002034001c34001e30001c30001a30004a1c001c1c001c0c004208004008001c08001c00004c9700428e00163a001636001632004a9000468800468400448400488000468000448000428000487c00427c00407c004878004078003e78004274004074003e74003c7400467000447000427000407000466c00386c00386800346400446000426000406000425c00385c004258004058003058002e58004054002c54003e4c003c4c004848004048003e48003c48002a48002648003e44002844002444004240004040003a40002e4000264000423c00403c003a3c00303c002e3c002c3c00243c00203c003838002e38002438002038001e38003034002c34002034001e34001c34002830001e30001c30001a30001a28002224001824001424001620004a1c00481c003a1c001c1c00141c001018001214000c1000120c000a0c004208004008003808003608004c04000804004800004200004000003e00003c00003a00002600002400002000001e00001c00000e00 34 3 0 35 3 0 (.L 46 0x202445004048004044113e812012491f1245004024003e2409487d201e2500403c004824094091201a3d20183d201a3100403400402420203520062500404000400c201c49200049201c41201a41200041201c3d20183d20003d201c35201c31201c0d201c010040382004390e38090038381c18390038301c18391c463100463023123123062500460c 17 32)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r1_2130 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 6180 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Mt_AC_0 : Ru n d b true true (1) (4) (6) (e - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r1_2130.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2130.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2130.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2130.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r1_2130.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .cs (h_Mt_AC_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))

private theorem ok_a1r1_2132 :
    (iniOk 11 1 26 0xa94098407940694095409830793069305930943094202930a5106510541019303410421009300420083304120413083274116411 ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6 && ckA 11 0 1 4 9 18468 26 0xa94098407940694095409830793069305930943094202930a5106510541019303410421009300420083304120413083274116411 [] (ini ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6) [] (.LM 76 0x322419282514162500282c14302d00302c18122d00302418262d18262513162500262c132e2d002e2c17122d002e2417242d17242512162500242c122c2d002c2c16222d00222c162a2d112a2d002a2c15122d002a24152025002024101c25001c240e1e25001e24151e2d1016250f16250f1425001e2800203c002038002a40002a3c002c54002e48002c44001624002e5b00305c00304c00182c001a33003260003250003050002e4c00284c002c48002648002a44002444002240002038001e3800202c001e2c001c2800142400122000141c001018000e08003214000c10001a0c 9)) = true ∧
    (iniOk 12 1 25 0xb421742154215411351152110511ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093274116411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6 && ckA 12 128 1 4 10 18468 25 0xb421742154215411351152110511ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093274116411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6) [] (.LM 80 0x281c142e1d140c1d002e1c002818170c1d142e19002e18140219171219011219002e24000224170625010625002e0c00020c03045d030405171025011025012e2102160d002e200016081716210b2e09002e2c0b2c5d002c2c16142d002c280b005d16182917041d002c3000002c002e080c2859172c5100102d000421170209000e0800121c00121800162400162000160c00182c001828001a30001c34001e3b002e00002c5000203c00305f00305b002e58002e04000054000250002a5000284c002648002240002830001628001420001220001018000e18000008001008000c0800221400301000240c00120c 7)) = true ∧
    (iniOk 12 1 25 0xb421842154215411351152110511ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093284117411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7 && ckA 12 64 1 4 10 18468 25 0xb421842154215411351152110511ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093284117411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7) [] (.LM 80 0x281c142e1d140c1d002e1c002818170c1d142e19002e18140219171219011219002e24000224170625010625002e0c00020c03045d030405171025011025012e2102160d002e200016081716210b2e09002e2c0b2c5d002c2c16142d002c280b005d16182917041d002c3000002c002e080c2859172c5100102d000421170209000e0800121c00121800162400162000160c00182c001828001a30001c34001e3b002e00002c5000203c00305f00305b002a02002e58002e04000250002a5000284c002648002240002830001628001420001220001018000e18000008001008000c0800221400301000240c00120c 7)) = true ∧
    (iniOk 13 1 25 0xc421842154215411351152110511cb40ba409b406b40b540b430b4202b30b4101b300b400b300a33041204130a3284117411 ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7 && ckA 13 320 1 4 11 18468 25 0xc421842154215411351152110511cb40ba409b406b40b540b430b4202b30b4101b300b400b300a33041204130a3284117411 [] (ini ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7) [] (.LM 80 0x281c142e1d140c1d002e1c002818170c1d142e19002e18140219171219011219002e24000224170625010625002e0c00020c03045d030405171025011025012e2102160d002e200016081716210b2e09002e2c0b2c5d002c2c16142d002c280b005d16182917041d002c3000002c002e080c2859172c5100102d000421170209000e0800121c00121800162400162000160c00182c001828001a30001c34001e3b002e00002c5000203c00305f00305b002a02002e58002e04000250002a5000284c002648002240002830001628001420001220001018000e18000008001008000c0800221400301000240c00120c 7)) = true ∧
    ckA 11 64 1 4 9 18468 38 0xa4215421352174116411541135115211084105210511a940984079406940a54095405930a520952094202930a5109510a41094108410541019303410a2104210093004200832083304120413 [] [] [⟨true, true, 1, 4, 6, 7, 0, false, 3⟩] (.R 380 0x211a0d0042342118352116350216352216311d163119163122422d1d422d19422d02422d22402d1d402d02402d00423000422c00402c212e31212e2d192e2d221c2d211c2d201c2d1d1c2d021c2d2242011d4201024201211c01004438004238004038003a38002e30002e2c001c082218392118392018391d18390218392016392240312140311d403119403117403102403117402d20182d20122d004030004024221e31211e31201e311d1e31021e3120062500443c00423c00403c003a3c00400c001e08004400004200221a3d211a3d201a3d1d1a3d021a3d20183d20003d201a392016392000392240352140351d4035024035201a31201a2d201a0d2240012140011d4001024001201a01004434004234004034223e35213e35203e35023e35003e341f0e35003e1c1f461d00461c233c1d003c1c1e361d00361c202c3523381d1e381d1b381d002c34003c1c00381c161835192a2d172a2d1c26251e261d1c261d13121d004238003a34002434002c30002a2c00262400381c07488d193e81173e810c3e810b3e81023e810f36810e368100368122407d21407d19407d17407d02407d203c6d202e651f2a651f2a5d1f38491f00491c00491f284120003d1f003d212e391724392000390e1e351218351d0035120035202a311f2a31192a31172a31162a31192231172231152231122231161e31191631171631202a2d1f2a2d192a2d172a2d15222d191c2d171c2d151c2d1c2425132425142025131e250f18251c001d1b001d1d38011f36010c1e010b1c01071a0100403800243800243400243000242400240000385000384c003848002848002840002824003800003e70003c70003e6c003c6c003e54003e50003850002a50003c4c003e48002a44003e3c002a38002a30003e08003e0000467c00467800467000405c003e54002e54002e4800305f00488c00447400427400407400446400426400406400326000405c002c34001e30001a30001c2c001a2c00182c00481c001a1c001a0c004408004208004008003e08001a08001a00001800001600004a9300408a00143600143200142e00488c00448400448000428000467c00447c00427c00407c004678004078003e78004474004274004074004670003e70003c70003a7000406c003e6c003c6c00386c004464004264004064003e64003a6400346400326000425c00405c003e5c00325c004058004054003e54003254002e54002c54003e50003850002a50003c4c00384c003e48003848002e48002848002648003244002e44002a4400244400284000244000224000403c003e3c00363c002c3c00263c004038003638003238002e38002a38002438001e38002c34002434001e34001c34003230002e30002a30002430002230001e30001c30001a3000222c001c2c001a2c00182c00282400242400202400182400162400142000481c00461c00361c001a1c00121c001018001214000c1000120c000a0c004408004208004008003e08003a08003808003408004a04000804004000003e00003800003600002600002400001e00001c00001a00001800001600000e00000400 33 3 0 34 3 0 (.L 72 0x1f20251f0425093809003e40003824003808022471023e491f24411c28251c2409003e480028240024080212711f1249021249143e25023e25003e24001208023e251f1e251f0625003e3c003e0c1f1a491f00491f1a3d1f183d1f003d1f1a311f1a0d1f1a01003e340024081f0435121a09120009001a080004000d1609021601001608021635023a2d023a011d18011d1601003a30003a2c1d32311d322d00323000322c0216351944311d16311916311d442d19442d02442d1d440102440122180122160100443000442c22123122122d22062500440c 9 31)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r1_2132 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 18468 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Mt_AC_0 : Ru n d b true true (1) (4) (6) (e - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r1_2132.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2132.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2132.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_2132.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r1_2132.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .cs (h_Mt_AC_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))

private theorem ok_a1r1_3012 :
    (iniOk 11 1 29 0xa931983178316831583184318421a41184110841a840a83098307930593094302930641054103410421009300430041008320412083379316931 ⟨true, true, 3, 9, 6, 7, 33, false, 2⟩ 6 && ckA 11 32 1 4 9 16920 29 0xa931983178316831583184318421a41184110841a840a83098307930593094302930641054103410421009300430041008320412083379316931 [] (ini ⟨true, true, 3, 9, 6, 7, 33, false, 2⟩ 6) [] (.LM 78 0x16240b04250016080b020900022c01242d00242c0b0049000048003249003248190249000248012a49002a48152249002a44150645110a0d002214110c150022181112190022240012081504451104251104191500090b000909000906000900000800320900025400320801045501044900044919020900220800026400224000203c001c3e003604000268001c34001a3000306a00306600142e000e3200386c00006400305c002e58000054002c5000284c00244400002c000024001424001220000018001218001014000c14003810000e10000208000008002a08002608002408002a0c000a0c 9)) = true ∧
    (iniOk 12 1 31 0xba31a9318a31693159319431b4219421b41194110a410941b940a940b930a9308a305a30a4302a3064105410341042100a3004100932041209337a316a31 ⟨true, true, 3, 10, 6, 8, 36, false, 2⟩ 6 && ckA 12 160 1 4 10 16920 31 0xba31a9318a31693159319431b4219421b41194110a410941b940a940b930a9308a305a30a4302a3064105410341042100a3004100932041209337a316a31 [] (ini ⟨true, true, 3, 10, 6, 8, 36, false, 2⟩ 6) [] (.LM 90 0x14200a04210014080a02090002280122290022280a00450000440036450036441b0245000244012845002844141c450028380e1e5114203d142439002848002840142049143041003040180e4100201c10101d0030500020200028080010081804411004211800091400090a0009080009000008003609000250003608182c51010451010445000445121e391b020900200800026c00243c00203c002238001e38003807001a3a003a70001a3000182c00346e00122a000c2e003c7400006c00346400006000325c003058002e54000050002c50002a4c00244400244000002800002000122000301c00101c000e14003c10000c10000208000008002808002608002408002208002c0c000a0c 8)) = true ∧
    (iniOk 11 1 28 0x74115411351152110521a8409840794069409540a83098307930693059309430a42094202930941019300940093008320413083372116211 ⟨false, true, 1, 2, 6, 7, 25, false, 2⟩ 6 && ckA 11 0 1 4 9 16920 28 0x74115411351152110521a8409840794069409540a83098307930693059309430a42094202930941019300940093008320413083372116211 [] (ini ⟨false, true, 1, 2, 6, 7, 25, false, 2⟩ 6) [] (.LM 122 0x36081b1e091b0c09001e08000c080630090f28090036180030180028080636611b0a19141c09003614001c081b10150e26090036200026081b0421083009131a09003020001a080836611b0e210d240900361c0024081b141d1214090036280014081b24290a22090622090036480022280022181b18491b1a31112c29112c19161419003634002c281b263516162900364c00363c002c2c1b1a4d1b1c3d1b1c3516042d0036600036380016080e046d0a046d1b04611b28391620291800090e00090f2a090b22090d06090b06090a060902000d00101800101400142000141c00182800243000242800264800283800263400284f002a50002a3c00360800220800346e00346400326000006000305c002c54003650002c44002c4000224000283c00203c000038002638001e38002434001c34001a3000222c00202800162800182400142400121c00101c001418000e14000c14000a10002c08002a0800000c002e0c001a0c00160c00140c 2)) = true ∧
    (iniOk 12 1 62 0xb941a941894169419541ba31a9318a3189316a315a315931a4319431b421a4219421542135211a91b411941152110a4109410521ba40b940a940894069409540b930a9308a305a30a4309430b520a5206520942054202a3029303520941054101a30193034105210421009400a300410093204120413093372116211 ⟨false, true, 1, 2, 6, 8, 28, false, 2⟩ 6 && ckA 12 128 1 4 10 16920 62 0xb941a941894169419541ba31a9318a3189316a315a315931a4319431b421a4219421542135211a91b411941152110a4109410521ba40b940a940894069409540b930a9308a305a30a4309430b520a5206520942054202a3029303520941054101a30193034105210421009400a300410093204120413093372116211 [] (ini ⟨false, true, 1, 2, 6, 8, 28, false, 2⟩ 6) [⟨true, true, 3, 10, 6, 8, 36, false, 2⟩] (.R 654 0x6c08364209006c84366a85006a84356e85006e84377085374485354485006e88006a88007084377a89357a893d4289387a85377a85357a85007a88007a84006c083d04893704893504893d0485370485350485376a09366a093d6009007ac0007a08006e08006a083d04c13d04893704893504893d04853804853704853504853d1009371009351009380a09001008000a08021015084609004620370489380485370485234c213860093760090070c0006ec0004c20214ae1024ae1224ad5214ad5024ad53850c13750c13d4ac1384ac1374ac1386ea1384aa1084a993d7895087895386e95356e95370489370485265c21374a09006ea0007894006e94005c20374aa13c52953752952e52210078a4006ea40052203d08c13c10a53c08a53708a53d0895295e213c7a11377a11005e20007a10007810006e102f08212e08212908212508213d10113c1011371011080c110010180828190028183854a13754a13c54953854953754953d04893d04852304211442191422191404193d28090828090054a00054940042500022180028082a04a12a04952104511118191422090022180018180054080022083704893504893704853504851104190c04193718093518092a1809111809006e080018083804853d2c09372c09352c090c2c09082c09381a09051a09007008002c08001a08000a08020ae1142c850234590224353d3a091a3a09163a09123a09083a09053a09006e88006e84007a74003a68004258003a58003a48003a20003a143d2c89372c89352c893d2c85372c85352c853824853d2c751d44691d2c692144591d44592144491d4449222c491d4421232c21222c211d4415222c15164409004468004658004458004a380e5a95122c89222c691d3859232e59222e591d38492d143900465c00445c003858003848005a281610d50e66b50a66b52a04a12a0495122c7123446d23045d22045d1c2e5900664c0066280066b400606c00446c00385c00664c00644c006038005408002e080028080022080018082210f52110f51610f50466f10452f10466dd0452dd1610dd3d6ed50c6ed5086ed50b66d10466d10452d1234cd10452cd1366c90b66c90966c90466c9095ec9095cc90452c9376ac10e66c13464c1375ac1345ac1335ac1045ac10452c13362bd3262bd335cbd325cbd3250bd234cbd3362b93262b93250b90e66b50a66b53762b53462b53362b53360b5386ea93c62a53762a53462a53362a53262a53062a5315ea5324aa53260a12f5ca12a04a13462993362992f52993560953260952a04953504893504852304752204751a047516047512047523446d22426d22386d30046d2238691d38691c3a5d232c5d222c5d1c2c5d23045d22045d1c045d2344592238592134591c345933204d32204d33164d161e310614313316253216252344212238211c2c21211e21161e210808193560093360093260092f52092a00091b42091c3a09173a091a06091706091606091406091206091106090d06090c06092d5c112e521125521102000d0c1a0d001014001010007a20007820006e20001e2000529800529400283c002820005ca4005ca0005c98007a50003050001418005c100062bc0062b80062b40062a4006298003c600020280068c80078c40068c40066c40068c00066c0003e78003a5c007a50003a48006640006440002640006e3000662c00262c007a20007820003a08006610006cd3006ccf00407f007af00078ec0070dc006ed8006ed4006cd4006ec4006ec0005eb80062b4005cb4005ca4005e8c004280004470003a7000426c00386c002a4c00423c002c3c006a30005a28005e24005c24004218005e10005c10005a10004a10001a0c0074ee0064d60058be0058ba0058b600346e002c57001c3e007af00078ec0074e4007ae0007adc0070dc006ed8006ed4006cd40078cc006ecc0068cc0068c80066c80078c4006ec40068c40066c40064c40072c00070c0006ec0006ac00068c00066c00064c00062c00066bc0064bc0062bc0066b80064b80062b8005eb80062b40060b4005cb40058ac0078a8006ea80078a4006ea40068a40066a40064a40062a40060a4005ea4005ca40064a00060a0005ea0005ca0005aa00054a000540000569c006898006698006298005e98005c98005298006a94006494006094005a94005294005094004c94004e9000688c005e8c004c8c006a88004a88004688007084006a84004a84004484004280003e78004674004474004470003a7000426c00386c004268003a68003868003464003c6000465c00445c003a5c00385c004258003858003458002e58007a50003050002c5000664c00644c002a4c007048004248003848003248002c4800284400664000644000264000283c006838006638002638007034002434006e30006a30005430002230001e30001a3000682c00662c00642c00442c001c2c006628005a28002028001c28001828006624006424005e24005c24001624007a20007820006e20002820001e20001a1c004218001218001018007a14007014002c14001a14001014000e14006a08006408006008005e08005208005008000008004c08004a08004608004408004208003a08003808001608001208000c08007a10007810006e10006810006610006410006010005e10005c10005a10005210004a10000c1000041000000c00480c00340c002e0c002c0c00280c00240c00220c 2 54 36 2 52 36 (.L 93 0xe1609001c2c001c080e682d0e680900683834363900686c34466d1b263900688c00467400364c235e751b444d005e7400444c2f127522164d1b164d1b442d00444c00442c003a24234cbd2f0475223a4d22044d343a391d2639022639340439223a2d1d1625133a09005e98004c8c005e74003a4c003a2c005e08004c08002608001c082f04751304751d164d1d042d1d04252f66092666091366090e66092f0809003a2c003a240066080026080016080012080004101b60d10e60d10e4ad134609534048d3404751d164d1d042d1d04253464093364091364090b64090964093460090264110068c00068940064080064103404c134049534048d34047534046d34042d32042d320425326809326811340411006808 2 14))) = true ∧
    (iniOk 12 1 62 0xb941a941894169419541ba31a9318a3189316a315a315931a4319431b421a4219421542135211a91b411941152110a4109410521ba40b940a940894069409540b930a9308a305a30a4309430b520a5206520942054202a3029303520941054101a30193034105210421009400a300410093204120413093382117211 ⟨false, true, 1, 2, 6, 8, 28, false, 2⟩ 7 && ckA 12 64 1 4 10 16920 62 0xb941a941894169419541ba31a9318a3189316a315a315931a4319431b421a4219421542135211a91b411941152110a4109410521ba40b940a940894069409540b930a9308a305a30a4309430b520a5206520942054202a3029303520941054101a30193034105210421009400a300410093204120413093382117211 [] (ini ⟨false, true, 1, 2, 6, 8, 28, false, 2⟩ 7) [⟨true, true, 3, 10, 6, 8, 36, false, 2⟩] (.R 654 0x6c08364209006c84366a85006a84356e85006e84377085374485354485006e88006a88007084377a89357a893d4289387a85377a85357a85007a88007a84006c083d04893704893504893d0485370485350485376a09366a093d6009007ac0007a08006e08006a083d04c13d04893704893504893d04853804853704853504853d1009371009351009380a09001008000a08021015084609004620370489380485370485234c213860093760090070c0006ec0004c20214ae1024ae1224ad5214ad5024ad53850c13750c13d4ac1384ac1374ac1386ea1384aa1084a993d7895087895386e95356e95370489370485265c21374a09006ea0007894006e94005c20374aa13c52953752952e52210078a4006ea40052203d08c13c10a53c08a53708a53d0895295e213c7a11377a11005e20007a10007810006e102f08212e08212908212508213d10113c1011371011080c110010180828190028183854a13754a13c54953854953754953d04893d04852304211442191422191404193d28090828090054a00054940042500022180028082a04a12a04952104511118191422090022180018180054080022083704893504893704853504851104190c04193718093518092a1809111809006e080018083804853d2c09372c09352c090c2c09082c09381a09051a09007008002c08001a08000a08020ae1142c850234590224353d3a091a3a09163a09123a09083a09053a09006e88006e84007a74003a68004258003a58003a48003a20003a143d2c89372c89352c893d2c85372c85352c853824853d2c751d44691d2c692144591d44592144491d4449222c491d4421232c21222c211d4415222c15164409004468004658004458004a380e5a95122c89222c691d3859232e59222e591d38492d143900465c00445c003858003848005a281610d50e66b50a66b52a04a12a0495122c7123446d23045d22045d1c2e5900664c0066280066b400606c00446c00385c00664c00644c006038005408002e080028080022080018082210f52110f51610f50466f10452f10466dd0452dd1610dd3d6ed50c6ed5086ed50b66d10466d10452d1234cd10452cd1366c90b66c90966c90466c9095ec9095cc90452c9376ac10e66c13464c1375ac1345ac1335ac1045ac10452c13362bd3262bd335cbd325cbd3250bd234cbd3362b93262b93250b90e66b50a66b53762b53462b53362b53360b5386ea93c62a53762a53462a53362a53262a53062a5315ea5324aa53260a12f5ca12a04a13462993362992f52993560953260952a04953504893504852304752204751a047516047512047523446d22426d22386d30046d2238691d38691c3a5d232c5d222c5d1c2c5d23045d22045d1c045d2344592238592134591c345933204d32204d33164d161e310614313316253216252344212238211c2c21211e21161e210808193560093360093260092f52092a00091b42091c3a09173a091a06091706091606091406091206091106090d06090c06092d5c112e521125521102000d0c1a0d001014001010007a20007820006e20001e2000529800529400283c002820005ca4005ca0005c98007a50003050001418005c100062bc0062b80062b40062a4006298003c600020280068c80078c40068c40066c40068c00066c0003e78003a5c007a50003a48006640006440002640006e3000662c00262c007a20007820003a08006610006cd3006ccf00407f007af00078ec0070dc006ed8006ed4006cd4006ec4006ec0005eb80062b4005cb4005ca4005e8c004280004470003a7000426c00386c002a4c00423c002c3c006a30005a28005e24005c24004218005e10005c10005a10004a10001a0c0074ee0064d60058be0058ba0058b600346e002c57001c3e007af00078ec0074e4007ae0007adc0070dc006ed8006ed4006cd40078cc006ecc0068cc0068c80066c80078c4006ec40068c40066c40064c40072c00070c0006ec0006ac00068c00066c00064c00062c00066bc0064bc0062bc0066b80064b80062b8005eb80062b40060b4005cb40058ac0078a8006ea80078a4006ea40068a40066a40064a40062a40060a4005ea4005ca40064a00060a0005ea0005ca0005aa00054a000540000569c006898006698006298005e98005c98005298006a94006494006094005a94005294005094004c94004e9000688c005e8c004c8c006a88004a88004688007084006a84004a84004484004280003e78004674004474004470003a7000426c00386c004268003a68003868003464003c6000465c00445c003a5c00385c004258003858003458002e58007a50003050002c5000664c00644c002a4c007048004248003848003248002c4800284400664000644000264000283c006838006638002638007034002434006e30006a30005430002230001e30001a3000682c00662c00642c00442c001c2c006628005a28002028001c28001828006624006424005e24005c24001624007a20007820006e20002820001e20001a1c004218001218001018007a14007014002c14001a14001014000e14006a08006408006008005e08005208005008000008004c08004a08004608004408004208003a08003808001608001208000c08007a10007810006e10006810006610006410006010005e10005c10005a10005210004a10000c1000041000000c00480c00340c002e0c002c0c00280c00240c00220c 2 54 36 2 52 36 (.L 93 0xe1609001c2c001c080e682d0e680900683834363900686c34466d1b263900688c00467400364c235e751b444d005e7400444c2f127522164d1b164d1b442d00444c00442c003a24234cbd2f0475223a4d22044d343a391d2639022639340439223a2d1d1625133a09005e98004c8c005e74003a4c003a2c005e08004c08002608001c082f04751304751d164d1d042d1d04252f66092666091366090e66092f0809003a2c003a240066080026080016080012080004101b60d10e60d10e4ad134609534048d3404751d164d1d042d1d04253464093364091364090b64090964093460090264110068c00068940064080064103404c134049534048d34047534046d34042d32042d320425326809326811340411006808 2 14))) = true ∧
    (iniOk 13 1 62 0xca41ba419a416a41a541cb31ba319b319a316b315b315a31c431b431a431b421a42154213521c411a41152110ba10b410a410521cb40ca40ba409a406a40a540ca30ba309b305b30b430a430c520b5206520a42054202b302a303520a41054101b301a303510341042100a400b3004100a32041204130a3382117211 ⟨false, true, 1, 2, 6, 9, 31, false, 2⟩ 7 && ckA 13 320 1 4 11 16920 62 0xca41ba419a416a41a541cb31ba319b319a316b315b315a31c431b431a431b421a42154213521c411a41152110ba10b410a410521cb40ca40ba409a406a40a540ca30ba309b305b30b430a430c520b5206520a42054202b302a303520a41054101b301a303510341042100a400b3004100a32041204130a3382117211 [] (ini ⟨false, true, 1, 2, 6, 9, 31, false, 2⟩ 7) [⟨true, true, 3, 11, 6, 9, 39, false, 2⟩] (.R 645 0x6c08364209006c84366a85006a84356e85006e84377085374485354485006e88006a88007084377a89357a893d4289387a85377a85357a85007a88007a84006c083d04893704893504893d0485370485350485376a09366a093d5e09007abc007a08006e08006a083d04bd3d04893704893504893d04853804853704853504853d1009371009351009380a09001008000a08021015084609004620370489380485370485234c21385e09375e090070bc006ebc004c20214ae1024ae1224ad5214ad5024ad53d4abd384abd374abd084a993d7895087895386e95356e95370489370485265c21374a09007894006e94005c203c54953754952e54210078a8006ea80054203d08bd3c10a93c08a93708a93d08952a62213c7a11377a11006220007a10007810006e103108212e08212a08212508213d10113c1011371011080c110010180828190028183c4e95384e95374e953d04893d04852304211442191422191404193d2809082809004e94004250002218002808270495210451111819142209002218001818004e080022083704893504893704853504851104190c0419371809351809271809111809006e080018083804853d2c09372c09352c090c2c09082c09381a09051a09007008002c08001a08000a08020ae1142c850234590224353d3a091a3a09163a09123a09083a09053a09006e88006e84007a74003a68004258003a58003a48003a20003a143d2c89372c89352c893d2c85372c85352c853824853d2c751d44691d2c692144591d44592144491d4449222c491d4421232c21222c211d4415222c15164409004468004658004458122c89222c691d3859232e59222e591d384900465c00445c0038580038481610d5270495122c7123446d23045d22045d1c2e5929204d00664c00664000662c0066b4005e6c00446c00385c00684c00664c00644c00524c005240004a38004a2c004e08002e080028080022080018082210f52110f51610f50466f10454f10466dd0454dd1610dd3d6ed50c6ed5086ed51366d10466d10454d1234cd10454cd1366c90a66c90466c90454c9234cc5376abd3464bd375abd345abd045abd0454bd3760b53460b53360b5335eb53c60a93760a93460a93360a93260a92f60a9324aa91366a51066a50b66a5335ea5105ca50a5ca50a54a5386e9d3460993360993154990e66950b6695355e95335e95325e952704950a08953504893504852304752204751a047516047512047523446d22426d22386d2f046d2238691d38691c3a5d232c5d222c5d1c2c5d23045d22045d1c045d2344592238592134591c345934204d33204d32204d33144d3416412e1241331639161e3106163113202d3316293216292e12292344212238211c2c21211e21161e21080819355e09335e09325e093154092700091b42091c3a09173a091a06091706091606091406091206091106090d06090c06092d5c112e541125541102000d0c1a0d001014001010007a20007820006e20001e2000549800549400283c005428002820005ca8005ca4005c98007a50003050001618005c100060b80060b40060a800609800628c003c6000682c00662c00642c00202c0062280020240062100060c60068c80078c00068c00066c00068bc0066bc003e78003a5c007a50003a48006840006640006440002640006e3000682c006628002628007a20007820003a08006610006cd3006ccf00407f007af00078ec0070dc006ed8006ed4006cd4006ec0006ebc0060b4005cb4005ca8004280004470003a7000426c00386c002a4c00423c002c3c006a30005228005c24004218005c10005a10004a10001a0c0074ee0064d60058ba0058b600346e002c57001c3e007af00078ec0074e4007ae0007adc0070dc006ed8006ed4006cd40078cc006ecc0068cc0068c80066c80066c40078c0006ec00068c00066c00064c00072bc0070bc006ebc006abc0068bc0066bc0064bc0060bc0060b80060b4005eb4005cb40058ac0078a8006ea80068a80066a80064a80062a80060a8005ea8005ca8005ea4005ca4005aa40054a40056a000789c006e9c00009c006898006698006298006098005c98005498006a94006494005e94005494005294004e94004c9400509000688c00628c004c8c006a88004a88004688007084006a84004a84004484004280003e78004674004474004470003a7000426c00386c004268003a68003868003464003c6000465c00445c003a5c00385c004258003858003458002e58007a50003050002c5000684c00664c00644c002a4c007048004248003848003248002c4800284400684000664000644000264000283c006638002638007034002434006e30006a30004e30002230001e30001a3000682c00662c00642c00262c00202c001c2c00182c006628006428006228005c28005428005228004a28004428001c28001628005c24004424001424007a20007820006e20002820001e20001a1c004218001218001018007a14007014002c14001a14001014000e14006a08006408006208005e08005408005208000008004c08004a08004608004408004208003a08003808001408000c08007a10007810006e10006810006610006410006210005e10005c10005a10005410004a10001410000c1000041000000c00480c00340c002e0c002c0c00280c00240c00220c 2 54 39 2 52 39 (.L 124 0x13162900262800684c00682c00262c34364d0b364d34204d3444411b682d34442d22202d00688800686c00364c00444034468934466d1b444d22264100688c00467400444c23627522144d1b144d2212411b142d1b442900627400444c004428004424234cc5091489311475310475223a4d34044d22044d34044134042d223a29133a09006298004c8c006274003a4c003a28006208004c08002608002008001608134ad131047513047525144d1d144d2504291d04293166092666091366091066090b6609310809004a4c003a280066080026080014080004101b5ed11352d10b4ad1345ea5345e9534048d34048925204d251c4d29144d25144d1d144d2516412516392916292516292904292504291d04293464093364091364090a6409345e090264110068bc0068a4006894004a4000522c004a2c0064080020080016080064103404bd3404a50b04a53404951004950b049534048d34048934046d3204293268091068090b6809326811340411006808 10 19))) = true ∧
    ckA 11 64 1 4 9 16920 71 0x6981a941a931983179317831693159315831a43194318431a421942184212831a51195116511a41184117411541118313511721162115211094108410521a8409840794069406840a54095408540a830983079306830593058309430a52095206520942054202930283035208510a410941084105410193018303410521042100930052004100832083304120413 [] [] [⟨true, true, 3, 9, 6, 7, 33, false, 2⟩, ⟨false, true, 1, 2, 6, 7, 25, false, 2⟩] (.R 804 0x39791533751501751539791133751102071133750d1287050a8705337d05337505128701448501138501128501068501038501147b014588fd1286fd0a86fd4484fd1384fd1284fd0a84fd0684fd0384fd417cfd097af91e76f93374f94588f54484f5427ef5407ef53e7ef54678f54588f11286f14484f11384f10b84f10684f11372f11272f10b72f13e70f11b5cf14588e94484e90384e9437ee9427ee9417ee93e7ee9457ae9447ae9437ae9427ae93f7ae94378e94278e94178e93f78e93e78e94372e94272e94172e93f72e93e72e93c72e94164e93e64e94378e54278e54178e53f78e53e78e54164e53e64e5057ee13f78e13f76e13e76e10564e13d78dd3c70dd3a5edd3f6ad9457acd447acd437acd3f7acd4378cd4178cd3f78cd3e78cd3c74cd3c72cd4152cd3e52cd3d02cd4176c93e76c93a72c90572c93a72bd3964bd3364bd3a78b93a72b93964b93360b93260b90262b54378a94176a53e76a53566a53e04992c04993f02993c02993b4c95384c953f02953c02952a4c914620913f02913c02913302912a4c853c02853902853302851a3c7d263a7d27047d26047d3e3e793b3e79122679224e75274c75273c751f3c751226753e04753b047538047526486d25486d26426d25426d24426d273c6d1f3c6d432e6d44266d2642652542652442651f3c653f12653c126524425d1d365d1c365d1a365d43145d3f12553d12553c12550712554022512f3c4d1f3c4d2f324d1e324d1d324d390e4d43064d42064d40064d3f064d3c064d1f26491b2649192649390e49242e41212e411b2e41192e41152e41010c3d224239223039212a39010c39244235204235242e35212e351b2e35212a35182a2d15262d181c2d3d0e2d390e2d42062d3d062d3c062d1b2e29171a29171629001629192825152825151625131625240e25210e253d741d244c1d214c1d13221d12221d0b221d0d121d0b121d0a121d1b2619152619181c190f1c19151619010a194306194206194006193f06193d06193c061943880d42880d336c0d02300d1b260d19260d181c0d0e0c0d4176093f76093e7609254c09214c091d4c09183e093d74053c74053c7205396605224e05254c05244c05214c050e2a010b2a010a1601001c18001c0c0066a80066a4007a50002e40008a38002a38002e34002e2c002a2c002a18000a04008af40088f40086f40084f40080f4007ef4007cf4007ae80078e80074e40072cc0072c80072a800728400365c008a5400325400364c00324c00323800741c00721c003618007414007214006c14006a1400101400740c00360c00320c0074040072040072ea0078e80088e40078e40078e00078cc0078b80078a800886c00426c008a6400426400425c00425400423800222c00222000221c007804008500008cfc0084fc0080fc0080f8008cf00084f00080f0007ef0007eec0080d800609000488400486c003c68003e6000485c00864c00844c003e4c00864800844800804400284400842c008628008428007e2400282400861800841800860c00840c003e08007e040085030084ff004a9300890c0089080087080087040085040087000086fc0086f00080d8006cd4006acc0072c8006ac80066c80064a8004c94006090004c90004c84007c7c00767c006e7c005e7c007678005e78004e78003e78004c74003c74002c50008248002e40008c3c008a3c003038001e38002e34008228004c1c006c0c006208006c04004e04004c04002a00001600007d060068da0068d60060ca0060c6003676002e5b00183e00183a001836008b1000890c008908008708008704008504008700008500008300008cfc0086fc0084fc0082fc0080fc0082f80080f8007ef8008cf4008af40088f40086f40084f40080f4007ef4007cf4008cf00086f00084f00082f00080f0007ef0007cf0007af00082ec007eec007cec0078ec008ae80088e80086e80084e80082e8007ee8007ce8007ae80078e80086e40084e40082e4007ee4007ce40078e40074e4007ce00078e00076e00074dc0070dc0080d8007ed8007ed4006cd4008acc0088cc0086cc0082cc007ecc007ccc007acc0078cc0074cc0072cc006ccc006acc0082c8007cc80076c80074c80072c80070c8006ac80066c8006ac00068c00066c00064c0006ebc0066bc0064bc0066b80064b80060b80062b4008cb0005cac0086a80078a80072a8006aa80066a80064a80082a4007ca40076a40070a40066a40064a40054a40056a000789c007c98007898007698007098005898005498004e98007894007694007094005894004c94008c90007890006690006090005490004c90004a9000488c006688004e88007884007284006684006084005484004c84004a84004884004684004484004680004280007c7c00767c006e7c005e7c004e7c004c7c00447c007c78007678007078005e78004e78003e78004c74004a74004474003e74003c74008c7000467000886c005c6c004c6c004a6c00486c00426c003e6c003c6c003a6c00386c004068003e68003c68003a68003668008a64005e64004c64004a64004864004264003e64003c64003a64003664004460003e6000485c00425c003a5c00385c00365c00345c00325c00305c008a54004254003254003054002e54008050003250002c50002a5000884c00864c00844c00804c007e4c00784c004c4c004a4c00484c003a4c00364c00324c00304c002a4c008648008448008248008048007e48007848003848003448002e48002648008044002844002644002444008c40004640004240003640003440003240002e40002a40008c3c008a3c00443c008a38004238003238002a38001e38004034002a3400203400842c007a2c00782c002e2c002a2c00262c00222c001c2c008628008428008228007e28007a28002428001a28001628007e24007c24007a24007824004824004224002624002424002024001c24001a24001824001624001424002220007a1c00741c00721c004c1c00481c00421c001a1c00161c00141c00121c008818008618008418008018007e18007a18007818004c18004818003618002a18002618001c18001618007e14007414007214007014006c14006a14001014000c14000e10008a0c00880c00860c00840c00800c007e0c007a0c00780c00480c00360c00320c00260c001c0c00160c000c0c008208007c08007808007608007008006608006208005a08005808005408005208004e08004c08004a08004208003e08008a04007e04007a04007804007404007204006c04006604004e04004c04004a04004804004404004204004004000a04000804005000004400003000002e00002a00001e00 45 2 25 44 2 25 (.R 824 0x407c09007c08447e09437e09427e09417e09407e093e7e09137e09067e09037e094278094078093f78093e7809432409412409008608008408008008007e080078080036080024084378094278094078093f78091b78091278091942093c3e091b3e0900787c004a6c003e6c004a64004a4c004208258109257909257d012579012576f92578ed3e3a953b3a953c4e7d3e3c753b3c7525346d1f346d2578691f4e6925246925786525246525244d2580492578491b4e09124e0921320944260906260903260900789c008494008094007c94007894007694007c78007678007c74007674004e6c004e68004e48004a48003208002608257f09257909257f01257901257ef91e7ef91d7ef92570f91e70f91d70f92570ed1e70ed1d70ed2578e11e78e11d78e13c3a9d1b3a9d123a9d404c953f3a953c3a95123a951d786d274c6d1f4c6d27346d274c691f4c69273a69253a691f3a69253a4d1d244d1d7e491d7849274c492634490234492626490226492680192626191b4c091a4c09194c09134c09008098007e78007878007e74007874004c6c004c68003a68004c64004c4c267f01267d01257d012679012678fd1e78fd1d78fd2676f91d76f92678ed1d78ed3f4c953e4c953c4c953f3a793c3a793f4c753c4c751a4c7526346d26786926246926786526244d267e49267849267e19267819007e98007c98007898007c94268cfd258cfd268cf9258cf9467ef9268cf1258cf1008cfc008cf04638fd4638f1007e700078703f12713c12711c2825007e700078700038503f80713c807114807140467100808c40408d40208d008080008040403481403441008070008068401a8140247140246900806400804c00804800803400801800800c403481406c6940486540366540266540484d40364d40244d40364940484140483540363540481940361940480d40360d00809000806c007868006c680080404648fd4186cd407891406c6d3c486d3c7e69367e693c2069406c654078413c48410086cc0082cc007e9000789000806c00786c006c6c007e68006c640078404314cd4114cd3f36913c3691407e6d3c7e6d367e6d2a486d3c426d3c326d3f2469362469360269367e653c42653c42413c1a413c4235337e29337a291a4005005490007884007e6c007e64007e48007848006c48007e28007a280066280040044314cd4114cd4314a92a6a912a36913f2e913c2e912a2e913c3285011a81366a6d35426d3f2e6d3c2e6d3f266d366a653542653f26653c7e5d3c725d3c545d3c7e49367e493c72493f2e49392e493f14493c7e353c72353f2e353372293354293f2e293d2e292a2e29391a29337e19337e0d0d7205006a90006a8400546c007864007e5c007a5c00725c00545c007e4c007234005428007e18007e0c2460d52160d50a00a935669135666d33486d2a426d2a326d2a2e6d36026d2a42653f2a653c26653f1c6539425d2a425d3f2a5d3d2a5d392a5d2a2a5d2a005d3d7e553942552a42553f2a4d3f164d3f0c4d3942353f2a2d3f1c2d3f0c2d3f2a193f1c193f1c0d1b4805006ac0006690007284005484005464007e5400545400784c007e380066280048040054003542c13c36913336910136913c2a85392a852a2a853c666d36426d35426d3c2a652a2a652a26653f78552a72553c2a4d3c66493966493336493f78393c2a390136353336292a16192a160d1b66052a7201006c84006a84006c6c006a6c00666c006c64006a64007a5400785400725400545400544c00542c00360400720000540035668536028533426d35326d33326d36026d3566653342653602653d16553c16553916552a16553d02553c164d2a164d2a722d337a192a72192a720d1b42051942051542050d42052a72013916010088cc006684006664007838007a2c00782c00722c007a1800781800721800661800720c00660c004204003204002a04007200440ccd3c1c85391c85331c85011c853c1c65331c65011c653d1c553c1c55391c55011c553c164d3c0c4d3c66393966393344393d02393d662d3c662d39662d331c2d3d0c2d3c0c2d390c2d330c2d3d66193c6619396619331c1939660d331c0d0e6605396601334401331c01006688006638331e89336c3900663c006c38006638006618061ccd3f3a993f3a953f3691390e853f3c753f3c6d3d0e5d390e5d390e55337a3d33743d331e39360239390e353d0e29152e1d211a1d0e4405007e78007a3c00743c00663c002e1c001a1c00141c004404247d011e66f11d66f11b66f11266f1333a893f74793f74753d023d3a023d33023d17481d17361d0d361d0a241d12121d221e05007c9000787c00787800747800667800787400747400667400666c00666400664800242400481c00361c00241c001e041e3ef11d3ef11e3ee91d3ee9158ae50e8ae51e3ecd1d3ecd1b3ecd193ecd123ecd3c3e9d3f12913e12913c1291071291333e893c12853c667d3a667d335e7d3f126d3c126d3f12693c12693f12653c12653f125d3d125d3f12553d12553c12553c664d335e4d0712493c1241243625242e25122e252420251b20251a2025192025152025211a251b121d17121d0d121d0f8a05457205008ae40066bc003624002e24002024001a2400361c002e1c002a1c1b72f14574e53374bd3d1c55391c553d74393974391b42251742251042250d42251b421d17421d15421d0d421d15321d008ae80074bc00726c00384800344800743800422400421c00321c003208016715198afd158afd0e8afd198af1158af10e8af10e8ae94578e90f78e94572e94578e51b5ce54578cd3a6ebd0712853a6e7d43246d0226653f1c653c1c653f1c553c1c552f3e4d1f36491c36491a36493c8a3d1b242921322519121d008afc008af00074dc0072b8008c98008c94008c90003e4c003a48003648004640007e38007838003224006414002608000c08000a08265919255919457afd457af1457ae93a7add457acd4472cd0570c93966b90570a54648994648954620911f304d02304d1d2e491c2e491b2e491a2e492348412442412342413f12393d12393c123939062d19262519261d13121d02301918261939061939880d337a0d057009457a05008af40088e4007adc0066b800589800589400447400304c002e4800484000424000443c004034002624001c2400261c007014007a0c0167151d76f94578f54572e94578e54474e5057ee13d78dd3a78dd4578cd3374b92504b12c0499123c7d224e7518164d07124d171449241a41211a413d8c3d221c3d2442352042353d062d39062d212a25192a25132a250e2a2513161d15121d1816193d06193906193d740d39740d33740d0b30010a2e01008cf4008af00088e8007ee00078dc0074b8007674004e74008050003c4800443800423400302c002e28002a2400161c00740c008808005808000608 64 2 33 66 2 33 (.LM 106 0xa04057405056c05007414006c140566e90566d90066140572cd0072140566e50554e5006614005414056acd0552cd056aa90552a9056aa5006aa4006a140564d53564a5006ac8006aa83554c93566a90564a92a04150066a80064a80054a40054082a86092a06090086a800540c430ca92a0c0d430c090086180054182a4c194304192a04192a360d2a320d064c09030c09004c1800360c00320c000c080006082604191b040d19040d0388094466094366090666090366090088080066084436cd4336cd4336a94332a943266544860933860900886c00866c00866400864c00860844846d43846d424a6d43046d438465424a6543046543844d424a4d43044d43820933820900849400820825050942046d42046542044d448409438409418409448009438009418009198009138009068009038009008408008008 1))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r1_3012 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 16920 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Mt_CE_n : Ru n d b true true (3) (e) (6) (e - 2) (2 * (n - 2) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r1_3012.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_3012.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mt_AA_E : Ru n d b false true (1) (2) (6) (e - 2) (2 * (e - 1) + 1 + 0) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r1_3012.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_3012.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .cs (h_Mt_CE_n.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_3012.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, n - 2]
        (by exact .cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show k + 1 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r1_3012.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, n - 2]
        (by exact .cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r1_3012.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mt_AA_E.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r1_f0 :
    ckA 11 64 1 4 9 65521 12 0xa41054103510341052104210052004200510041004120413 [] [] [] (.LM 14 0xa04000804000604000404000e14000c10000e0c000c0800121c00101800142400142000162b001600 1) = true := by decide +kernel

private lemma bx_a1r1_f0 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 65521 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f0 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f1 :
    ckA 11 64 1 4 9 61951 20 0xa8309830793078305930583094308430942084202930283094108410094008400930083008320833 [] [] [] (.LM 22 0xa04000804000e14000c1000161c00141800060400040400120f00100b001a2c001828001a24001820001e34001c3000223f00203b002444002440002648002600 1) = true := by decide +kernel

private lemma bx_a1r1_f1 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 61951 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f10 :
    ckA 11 64 1 4 9 19791 36 0xa511651154113511341152114211052104210511a9409840794069409540a930a8309830793059309430a42094202930a41094105410193035105210093005100832083304120413 [] [] [] (.LM 78 0x3c681e10691e0a69003420003c140034141e18211a00211e18151a0015051001003c300010000c4279081601004230001620211e310b1c2100423c001c200f3e85212a3d0e1a210e14211a1415001414001a28001a2000427c003e74003a6c001e34001e30001c28003600001c00002a3c003800003400003c70003c68002c54002e5b00407800305c00428000427800326000320800280800260800448400284800264800244400160000468b00204600122e00122a004254003e3c00203c001c34001e30001c2c00342800182000142000121c000e18001814001014000c10000a0c004604000804 26) = true := by decide +kernel

private lemma bx_a1r1_f10 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 19791 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f10 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f11 :
    ckA 11 64 1 4 9 65423 14 0xa5206520a42054203520a5106510a410541035105210052004120413 [] [] [] (.LM 16 0x1a00001600001000000c0000183600142e000e22000a1a001828001424000e14000a1000120c00080c000608000404 0) = true := by decide +kernel

private lemma bx_a1r1_f11 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 65423 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f11 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f12 :
    ckA 11 64 1 4 9 10228 34 0xa8409840784068408540a930a8309830793078305930583094308430952094208420a5109510841054103510341052104210084005200420051004100832083304120413 [] [] [] (.LM 52 0xe04000c04000a0400080400141c001218001414001210001828001624001a30001a2c001c37001e380f2639002638132239002644132e45002e44172a45172845132439002438002a48002a44002e54002e5000325f00346400386800380800420800360800428000407c003668003460003c7e002c62003c74003a50002c50002e4c00264800284400263c00203c002238001c2000100c002000 1) = true := by decide +kernel

private lemma bx_a1r1_f12 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 10228 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f12 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f14 :
    ckA 11 64 1 4 9 43039 28 0xa9409840794069409540593094308430a5209520a42094208420a5109510a410941084105410341042100940084004100832083304120413 [] [] [] (.L 42 0x121e29121a29001a28001c34001c0000260000264800243c122c3d16283d002c50162e5112143d002200002e5000224000283c002428002028001e28001414000a0c000c0c00161800243400202c002c48002a40002e58002e5400305c00326300346400180000123200122a00366800122000101c000e10003608000804 10 18) = true := by decide +kernel

private lemma bx_a1r1_f14 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 43039 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f14 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f15 :
    ckA 11 64 1 4 9 61999 35 0xa941a8419841794169419541a931a8319831793159319431a4219421542135218411541135115211084105210511a42054203420a41054103410421004200832083304120413 [] [] [] (.LM 41 0x440c00420c00380c00360c00448000428000407c003868003668003464003c7e003066003c74003a5c00305c002e54002a4800224a00224000203c001e30001800001a00001e3400263c00284c001600001000002a5300142e000e22002c54002438001424000e18001214000c14000a10001c08002c04000804 3) = true := by decide +kernel

private lemma bx_a1r1_f15 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 61999 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f15 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f16 :
    ckA 11 64 1 4 9 43055 28 0xa9409840794069409540593094308430a5209520a42094208420a5109510a410941084105410341042100940084004200832083304120413 [] [] [] (.L 42 0x121e29121a29001a28001c34001c0000260000264800243c122c3d16283d002c50162e5112143d002200002e5000224000283c002428002028001e28001414000a0c000c0c00161800243400202c002c48002a40002e58002e5400305c00326300346400180000123200122a00366800122000101c000e10003608000804 10 18) = true := by decide +kernel

private lemma bx_a1r1_f16 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 43055 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f16 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f17 :
    ckA 11 64 1 4 9 12280 49 0xa841984179417841694168419541854194318431a42194218421542129313521a5116511a411841154111931351152110941084109310521a8309830783058308430a520652084205420352084103410521042100840052004100832083304120413 [] [] [] (.LM 99 0x18140c44150c2c15002c30004414002c140c4a59054a59223615004a580036142502591b0215160215004a30003604002c040c44950136591b4c05004c6c0044300c5089263c6d003c6c0050300c54a1264a6d1e4a6d054a6d281231163c050054a0005088004a88004a6c00446c003c58003658002c08003008002e08003c60003a60003a5c00182400121c000e10000804004a78004874004a04003c04000a04005094004e900010140054a000529c0016200058a80056a400182c002808005cb3005aaf005eb8005eb400284c002648001c30004c0400400400469a004696003e8200387600224a001e3b0060bc004c94004684004c78003e70003868004264003464003254002240002034005430001a28005024001418004a1400600c000c0c002a00001e00 5) = true := by decide +kernel

private lemma bx_a1r1_f17 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 12280 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f17 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f18 :
    ckA 11 64 1 4 9 39160 37 0xa8319831793178315931583194318431a5216521a4219421842154213521a5116511a411841154113511521109410521a940984079406940954094309420941009400832083304120413 [] [] [] (.LM 42 0x263800243800324c003048003c64003a60004078003e7400448300427f00468800468400488c00480c00080c000a10000c14000e1800101c001220002604001427001628003804003404002a04003672002e6a002e6600285600224a00365c002e58002844002240002c3c00203c001e3400182c001c08001808001a00 14) = true := by decide +kernel

private lemma bx_a1r1_f18 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 39160 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f18 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f19 :
    ckA 11 64 1 4 9 19960 35 0xa93198317931593194318431a5216521a4219421842154213521a51195116511a411841154113511521109410521a930a8309830793059309430293009300832083304120413 [] [] [] (.LM 71 0x38641c24651c1a650038480038341c1a491c28350038501c22510038441c30451c30350038601c3e61003e600028440028341f3c611f3a611c3245141a45142435003e74003c60003a60003244003044002234003034002434003248003c64001a08001608001408003e7800284800162400142400122000240400407f000e22004280000e18000c14003804003404002a04003672002e6a002e66002e62002656002652002046000816004484003e7000386400365c002e5800264000203c002c38001e38003234001c3000440c00080c001800 25) = true := by decide +kernel

private lemma bx_a1r1_f19 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 19960 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f19 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f2 :
    ckA 11 64 1 4 9 45823 24 0xa8419841784168418541a8319831783158318431842184110841a8409840794069409540943094209410094008320833 [] [] [] (.LM 25 0xc14000a1000080c000608000404000e18002e0400240400101f002e58002c54002444002240001220002856001e4200284c002638001e38001c34001a3000182c001424001600001400 5) = true := by decide +kernel

private lemma bx_a1r1_f2 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 45823 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f3 :
    ckA 11 64 1 4 9 54527 18 0xa931a831983179315931943129310931a930983079305930943094209410094008320833 [] [] [] (.LM 19 0x80c000608000404000a1000220400200400223c00203c001e38000c14001a3a000e1b001a3000182c00101c00142e001220001400001200 3) = true := by decide +kernel

private lemma bx_a1r1_f3 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 54527 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f3 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f4 :
    ckA 11 64 1 4 9 10226 32 0xa8409840784068408540a930a8309830793078305930583094308430a42094208420841054103510341052104210084005200420051004100832083304120413 [] [] [] (.LM 37 0xe04000c04000a0400080400141c001218001414001210001828001624001a30001a2c001c37002038002640002a4c002e5700305c003460003408003e08003208003e78003c7400326000305800387600285a00386c00364800284800224000243c001e38001c2000100c002200 1) = true := by decide +kernel

private lemma bx_a1r1_f4 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 10226 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f4 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f5 :
    ckA 11 64 1 4 9 47282 44 0xa8319831793178315931583194318431a4219421842154213421a411841154113411421109410421a94098407940694095409430a42094205420352094108410541034105210421009400840052004100832083304120413 [] [] [] (.LM 51 0x3c64003a64004478004274004a88004884004e94004c9000529f00509b0054a40054a00056a800560c000e0c000c0c001a1c001818001632002034002030001628001420001010000804002440003c04000a0400264800121400284c001c24002a53002c54001e3800460400408e00408a00387600203f00407c00386c003e68003668003460002e58002240003208002e08003000002200 25) = true := by decide +kernel

private lemma bx_a1r1_f5 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 47282 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f5 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f6 :
    ckA 11 64 1 4 9 19890 37 0xa931983179315931943184319521a42194218421542134219511a411841154113411421109410421a930a8309830793059309430a4205420293035205210093005200832083304120413 [] [] [] (.L 58 0x182e49182c4900305c003058183c59003c581e3659003c6c1e426d00426c21406d213e6d1e385900427c00406c003e6c003858003658002c48002e4800385c002e04000804004070000c10002408002008001e08004280002038001e38001c34000e1800448700183600468800182c00162000121c003a04003476003472002a5a001427000a2200488c004278003c70003464003c60002a5000324c00284c00264400480c000a0c002200001400 18 24) = true := by decide +kernel

private lemma bx_a1r1_f6 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 19890 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f6 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f8 :
    ckA 11 64 1 4 9 62031 47 0xa8419841784168418541a931a8319831793178315931583194318431952194218421a51195118411541135113411521142110841052104210511a840984079406940954094309420a4109410541035105210094005100832083304120413 [] [] [] (.LM 66 0x2800002600002400002e50002c4c002e4800325c00305800346400346000366b00386c1c406d00406c203c6d004078204879004878244479244279203e6d003e6c00447c004478004888004884004c93004e9800529c00520c000a0c00121400162400182c001a30001c34005c0c00500c001e3b005cb4005ab000509c004e9400203c0014000056b200469600102a0056a800548400468400488000407c004278004070003a70003c6c00365400224000101c000e18000c10002a08002208003a04000804 0) = true := by decide +kernel

private lemma bx_a1r1_f8 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 62031 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f8 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_f9 :
    ckA 11 64 1 4 9 47183 34 0xa511651154113511341152114211052104210511a94098407940694095409430a42094202830a41094108410541018303510521009400840083005100832083304120413 [] [] [] (.LM 84 0x38601c14611c0a610030280038140030141c1e291800291c1e1518001505140100383c0014000f3e710a1c01003e3c001c281f243d0e2229003e480022281f2649111a2900264800243c001a2812203d0d202900203c002028123a7d10143d112029101829181815002028001e28001e14001814001414000a0c000c0c001818002030000e0c003e74003a6c003664002240002234001a1c003200002200002034003400003000003868003860002440003c70002648003e78003e7000284c002a5300407c002c54001c0000428300163a001636001632002e58003e4c003a48002238003030001828001624001220001010002e08004204000804 24) = true := by decide +kernel

private lemma bx_a1r1_f9 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 47183 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_f9 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r1_h7 :
    ckA 11 64 1 4 9 6164 24 0xa83198317931783159315831a43194318431a42184212931a41184115411193135115211094105110832083304120413 [] [] [] (.L 37 0x11203100223000203011163110163100182c101c2d0c0a2d0c1015002238002038001c2c001614001414001a28001014001823001e3400203000264000243c002a4f00284b002c54002c5000122a002e5800224000222c00182000121c000e18000c10002e0c000a08001604000800 12 17) = true := by decide +kernel

private lemma bx_a1r1_h7 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) (hpm : PmFor 6164 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r1_h7 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, n - 2] (by exact .nl)

private theorem ok_a1r2_1012 :
    (iniOk 10 1 10 0x8421542134214211042104120413063294118411 ⟨true, true, 1, 4, 8, 9, 0, false, 3⟩ 8 && ckA 10 160 1 4 7 16914 10 0x8421542134214211042104120413063294118411 [] (ini ⟨true, true, 1, 4, 8, 9, 0, false, 3⟩ 8) [] (.L 15 0x9000900120800000809020900020900120400102600101c001200000200000e18000c14000208000210000a0c 2 9)) = true ∧
    (iniOk 11 1 11 0x842154213421a4114211042104120413063294118411 ⟨true, true, 1, 4, 8, 10, 0, false, 3⟩ 8 && ckA 11 672 1 4 7 16914 11 0x842154213421a4114211042104120413063294118411 [] (ini ⟨true, true, 1, 4, 8, 10, 0, false, 3⟩ 8) [] (.L 16 0xa00090014080000080a020900020900140400122a000e07001220001400000200001018000c14000208000e10000a0c 2 10)) = true ∧
    (iniOk 12 1 11 0xb8409840794059309430293009300832083379306930 ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6 && ckA 12 1056 1 4 9 16914 11 0xb8409840794059309430293009300832083379306930 [] (ini ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6) [] (.L 16 0x80009001008000008080209000209001000000e02001220000e18000c1400142700081600100400020000080c001408 2 8)) = true ∧
    (iniOk 13 1 12 0xc940a9408a407a405a30a4302a300a30093209337a306a30 ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6 && ckA 13 2208 1 4 10 16914 12 0xc940a9408a407a405a30a4302a300a30093209337a306a30 [] (ini ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6) [] (.L 17 0x80009001008000008080209000209001000001223000e02001424000e18000c1400162b00081600100400020000080c001608 2 8)) = true ∧
    (iniOk 12 1 17 0xb4208420742054202830352074106410541034104210041004120413083372106210 ⟨false, false, 1, 2, 6, 7, 12, false, 2⟩ 6 && ckA 12 1056 1 4 9 16914 17 0xb4208420742054202830352074106410541034104210041004120413083372106210 [] (ini ⟨false, false, 1, 2, 6, 7, 12, false, 2⟩ 6) [] (.LM 70 0x18040c04050018080c0e0900181c0c1e1d001e1c0f041d0f1609001e2c0f042d001e08000e08071c090f14090a0c09001418001c080a04190f1c090e0209001c040016080014080e04050a1c090c0c090b0c09001c08000208000c080f1a1d0e1a1d0c16190e12090a02090b0009090009070009010009060009001618001a2c001e28001c24001a1c00203f00203b00203700102a001026001e38001e34001c34001e3000182c001c2800101c001404001600001200000e00000200000e18000018000c14000208000008000a1000200c 1)) = true ∧
    (iniOk 13 1 24 0xca31ba31a9318a315a31a4312a310a317430c42074205420352064105410341042100410093204120413093372106210 ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩ 6 && ckA 13 2208 1 4 10 16914 24 0xca31ba31a9318a315a31a4312a310a317430c42074205420352064105410341042100410093204120413093372106210 [] (ini ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩ 6) [] (.L 81 0x122221002444002220120c45110421110c09002218112019100e1900201c10101d00202000200810041d101e09001e080f0209001e040f0405001e081004210f1a090d1609001a2c0010080d042d081a09001a08120e190d0209060e09000e18001a0400161c0016080d04050b101d0b0e09001620001a08000208000e080d18210b18210d14090b00090a000901000907000900200800224300244400241c00264800284f002a5000161c002c5400182c001a28001820002e5b001c37001c3300122a00224000203c001e34001a3000242000122000160000140000020000101c00001c000e18002e14000008000c10001c0c 8 18)) = true ∧
    (iniOk 12 1 29 0xb931b8319831783158318431842184110841b8409830793059309430b420942029308410541034104210093004100833041204130832b830a830 ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩ 10 && ckA 12 576 1 4 9 16914 29 0xb931b8319831783158318431842184110841b8409830793059309430b420942029308410541034104210093004100833041204130832b830a830 [] (ini ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩ 10) [] (.L 53 0x1b24090036480024081b38491c00491200090038000000081c02010026090038040026080004711c04051b1e491b163d0f1a2d13020900260000020000240200244400360800346e00204600346400203c001e30001a2c003066001c3700142e000e3200386c00305c002e58002c54002a5000260400004800243c001e3400362c001424001220001018003808000208000e08002814002614000c10001c0c 2 27)) = true ∧
    (iniOk 13 1 32 0xc931b931b831c42154213421c411b41142110421c840b8409830793059309430c4209420542029308410541034104210093004100833041204130832b830a830 ⟨false, false, 3, 8, 10, 12, 12, false, 3⟩ 10 && ckA 13 2624 1 4 9 16914 32 0xc931b931b831c42154213421c411b41142110421c840b8409830793059309430c4209420542029308410541034104210093004100833041204130832b830a830 [] (ini ⟨false, false, 3, 8, 10, 12, 12, false, 3⟩ 10) [⟨true, true, 1, 4, 10, 12, 0, false, 3⟩] (.R 77 0x190009003200193801003a000038001c10011d0401000020003a080012211d2609003a4c0000240026081d3c4d1e004d001a25130009003c00000034000008003c751e02011c0401001235002825002809003c040028240028080004790904511e04051d204d1d1641101c2d14020900280000020000260200264800224a002240002030001c2c001a24003808003e7b003672002a53001e3b001e3700142e000e32003c7400366800386400345c002e5800280400004c002640002038003a2c001424003820001220001018003e08003c08000208001208000e08002a14000c10002c0c001e0c 2 25 0 2 24 0 (.L 6 0x1d3001003a600030001d0461180401003008 0 29))) = true ∧
    (iniOk 12 1 16 0xb840984079406940793078306930683059309430293009300832083375206520 ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6 && ckA 12 1024 1 4 9 16914 16 0xb840984079406940793078306930683059309430293009300832083375206520 [] (ini ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6) [] (.L 63 0xa00090014000014080a04010a1a09001a080d1009001008080009001a280010000d1029080401001a200010080d02210202210d18050118090018040c1205001204001004091a05081a05001a040d1c050d1605001c040016040018080e04050b04050c02090002080216290d12210c0e050b1c09010009001a2400181c001a33001c34001c2c00162400121c000e18000c14001e3b000816001a30001a2c001628001824001420001220000e0400020000080c001e08001c08000008 2 10)) = true ∧
    (iniOk 13 1 58 0xca31ba31a9318a315a31a4319431a521a42194212a31a511c411b41194115411341142110a4109410a310421c940a9408a406a406540a9308a306a305a30a4302a90c420642054202a30352034201a9064105410351072106210521042100a900a30043004200410093204120413093375206520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6 && ckA 13 2176 1 4 10 16914 58 0xca31ba31a9318a315a31a4319431a521a42194212a31a511c411b41194115411341142110a4109410a310421c940a9408a406a406540a9308a306a305a30a4302a90c420642054202a30352034201a9064105410351072106210521042100a900a30043004200410093204120413093375206520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩, ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩] (.R 107 0x64c0002818004008001c08326ac11410192002090e0209006ac0002820003e080002083568c13566c13262ad203605142c211216191016191d44091f00090100090058980062b00062ac006218004a08006210005e970068c40068c00068bc00681c006ad0006acc001618006cd7006ed800447400406c00283c00262c0042830036760070dc004484003668003454002c50002c4c002c200072e3005ab30054ae00468b00305f00305b001256006ac80064c40066c00062c00064b80060ac0054a40052a0005698004e98004e94005090003c74004070003a64003604003e00000200003e5c00324800284000224000023800223400242c00202c00182c002428006820001e2000142000621c00101c003e18001018000e18007214001214004c08004608004408000008000c08005a10005810004e10000c1000480c00300c 14 2 12 13 2 12 (.R 7 0x3260ad021a45140c2d1028190f28191c4009001a08 28 2 20 29 2 26 (.LM 80 0x1420086829006828346029340e2900602800141c3062290a621d0062283156290056282b58290058282c4c29004c28264e29004e283108292c08292708290a2411120c11002418123219003218271029274a21191819003230004a20086895193a31006894003a30251ed11d1e31250421004a3c003a3c00100825043d1d043d081e09001e080f2009002008102209002208113e09003e441f2045003e4000683c0f62d11f2e4131183d002e4000203c006230001e300018182c5cad310c310c2819005cb0005cac003c64002830003c082e64ad1f0c411416311e3a090f0c090064ac00282c002018001e18003a08 8)))) = true ∧
    (iniOk 13 1 31 0xc940a9408a406a40a54095408a305a30a430c420a4209420842054202a30352094108410741054101a30341042100a300410093204120413093385207520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7 && ckA 13 2112 1 4 10 16914 31 0xc940a9408a406a40a54095408a305a30a430c420a4209420842054202a30352094108410741054101a30341042100a300410093204120413093385207520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7) [] (.LM 108 0x32041918050032300002301904310104310c00090000300004310018080c38090038301c1a310038341c3a35003a341d1c35003a381d0439001c080e1e09001e380f0c39001c181c30310e2819003030002818001e18003208191a311804311412190f12191404191902090c2409001218003234001e24000208002808002408001e081934351a2835192635141c350124310f2225141425183a091402091202090e02090100091400090f0009002838002828002c5000345800345000366800386f003a70003a6000005000223c002634001c34002430001a30002224003c77002e62002a53002a4f002a4b002a47001632003464003860002e5800320400020000025000324c000248002c4000284000003c00023800202800162400142400122000141c001018000e14003c08003a08003808000208000008000c08000c10002a0c 1)) = true ∧
    (iniOk 14 1 58 0xdb31cb31ba319b315b31b431a431b521b421a4212b31b511d411c411a4115411341142110b410a410b310421da40ba409b406b406540ba309b306b305b30b4302ba0d420642054202b30352034201ba064105410351092106210521042100ba00b300430042004100a32041204130a3385207520 ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7 && ckA 14 4416 1 4 11 16914 58 0xdb31cb31ba319b315b31b431a431b521b421a4212b31b511d411c411a4115411341142110b410a410b310421da40ba409b406b406540ba309b306b305b30b4302ba0d420642054202b30352034201ba064105410351092106210521042100ba00b300430042004100a32041204130a3385207520 [] (ini ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩, ⟨false, false, 1, 2, 6, 9, 12, false, 2⟩] (.R 107 0x64c0002818004008001c08326ac11410192002090e0209006ac0002820003e080002083568c13566c13262ad203605142c211216191016191d44091f00090100090058980062b00062ac006218004a08006210005e970068c40068c00068bc00681c006ad0006acc001618006cd7006ed800447400406c00283c00262c0042830036760070dc004484003668003454002c50002c4c002c200072e3005ab30054ae00468b00305f00305b001256006ac80064c40066c00062c00064b80060ac0054a40052a0005698004e98004e94005090003c74004070003a64003604003e00000200003e5c00324800284000224000023800223400242c00202c00182c002428006820001e2000142000621c00101c003e18001018000e18007214001214004c08004608004408000008000c08005a10005810004e10000c1000480c00300c 14 2 12 13 2 12 (.R 7 0x3260ad021a45140c2d1028190f28191c4009001a08 28 2 20 29 2 29 (.LM 80 0x1420086829006828346029340e2900602800141c3062290a621d0062283156290056282b58290058282c4c29004c28264e29004e283108292c08292708290a2411120c11002418123219003218271029274a21191819003230004a20086895193a31006894003a30251ed11d1e31250421004a3c003a3c00100825043d1d043d081e09001e080f2009002008102209002208113e09003e441f2045003e4000683c0f62d11f2e4131183d002e4000203c006230001e300018182c5cad310c310c2819005cb0005cac003c64002830003c082e64ad1f0c411416311e3a090f0c090064ac00282c002018001e18003a08 8)))) = true ∧
    (iniOk 12 1 24 0xb84098407940694095407930693059309430b42094205420293019303410421009300410083204120413083378306830 ⟨true, false, 3, 8, 6, 7, 0, false, 2⟩ 6 && ckA 12 1024 1 4 9 16914 24 0xb84098407940694095407930693059309430b42094205420293019303410421009300410083204120413083378306830 [] (ini ⟨true, false, 3, 8, 6, 7, 0, false, 2⟩ 6) [] (.L 81 0x112090002240012080118250218250c0209000230011231012a25002a24150025000024002825002824142025002024102625002624131e25002a04002800001e24000208150005020005142a010f1625002a09002a000016241524010b1a25002400001a24002a081522011204010d18250d14250004250f0425122c091522091100090f0009001a28001e34001e2c00264000263c00284c002a44002840002a53002c54002c48001824002e5b001c33002a50002a4800244400020000220000224000003c00203c001a30001e2c001a2c00162800142400122000141c001018000e14002e08002c08001208000c10001c0c 2 1)) = true ∧
    (iniOk 13 1 48 0x6a315a31a521c421a42154213421c411b41142110421ca40c940a9408a407a406a40a5407a306a305a305930a430c420a4209420642054202a303520a4109410841054101a3034108210621042100a400a300410093204120413093379306930 ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 6 && ckA 13 2176 1 4 10 16914 48 0x6a315a31a521c421a42154213421c411b41142110421ca40c940a9408a407a406a40a5407a306a305a305930a430c420a4209420642054202a303520a4109410841054101a3034108210621042100a400a300410093204120413093379306930 [] (ini ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 6) [⟨true, true, 1, 4, 11, 12, 0, false, 3⟩, ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩, ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩] (.R 361 0x1704911304892b04792b0879224071220471203801220401223e6d1f3c6d22046d1f3669223c652b046522046502325d09185d24045d2e1c552d1c55192e511b26511926512e24512e185102324d2e0a4d1728491b26491926491e2e451e20451f3c410132411c32411a32410232411f2e411e2e41012e411c2e411b2e411a2e41192e41022e41121c411f1a411e1a41122839102e351726352b12352e0a35192e31132e31192831172831152831122831171a31131a312012311f12311e12311c04311b0431190431161e2d2044251f44251e44251324250d24251118251018250d18251c04251b04251904250e20210d0e2117261d09241d171a1d121a1d09181d2e0a1d1f44191e44191332191c04191b04191904192858152044091f44091e44092038091f00091e00091c00091b00091900091700091600091300091000092b4e112044111f44111e44111c00111b0011190011000411001018001014001010003c2000222000202000221c00201c002218002018002e44002e40002e34002e20002e1c00365c00325c00364c00324c003244003220003c6c003c64003c5c003c44003c20003e78004070003e6c00243400242400241c00428300427f00569c00448400448000447c005678004478002e50002a5000284c005c48005a48002848002e40002240002c3c002a38002830005624004424002020001c2000181c0044180058140056100044100054b20054ae00509f00468b00305f00305b003057003053001c46001c42001c3e005eb8005cb4005aac0054a40058a000569c005298004c9400569000448400448000447c00407c005678004478003e78004474004074003a04004470004070003e70003a70000270003e00003c0000020000380000446c003e6c003c6c00386c00006c003868000068003668004464003c64000264003864000064003664003464003e5c003c5c00025c00385c00005c00365c00345c00325c000058002e58005e54005c50003250002e50002a50005c4c00444c003c4c00004c00364c00324c002e4c00284c005c48005a48002e48002848002648003c44003244002e44000240000040003440003240002e40002440002240002c3c005c38005a38002a38002838002438002238002038005c34003e34003c34002e34002634002434002234002034005c30004030003e30003c30002630002430002230002030001c30001a30001e2c005e28005a24005624004424004024003e24003c24002224002024001a24001824003c20003220002e20002220002020001c20001a20005c1c003c1c002e1c00261c00241c00221c00201c001a1c00181c00121c00101c004418004018003e18003c18001818001218001018000e18005c14002614001a14001014000e14005608004808004608004408004008003e08003c08000208000008001808001208000c08005810005610005010004e10004410004010003e10003c10000c10000a10000410004a0c00300c 28 2 20 29 2 23 (.R 221 0x3648002440003e30003e24003e18005614005014004e14001010000a102e287d2e286d120c6d1f36511b12492b0845120c412b08411f36311f12311f0c311f36251f0c252b08212708212b081d1f36192b08152808152708151e20111720110d2011051011110c11100c11080c11070c11003650003630003624003618002218002018001018000e182b12792b12652b125d2b085d1b18512b12452b12412b12352b08351b3c311b3c251e20251920251720250d20251b3c19112e19102e19082e19072e190d2e11170c11003c30003c24002224002024003c18002e181b3c490612450612411e32311e12311e32251e2e25112e25102e251e0c25062e211e3219113219103219083219111c19101c19081c19171219005e54003854003c48003230003224002e24003218001c18155cbd2d24791536712d245d2b125d1e32491e2e49122e352b12351926311e20311920310d2e251926251724251318252b121d1926190e241913181907121900121c001218005c54003654005a48003c48003248002e480026300020300056240026240024240026180024182204752b086524045d2e28551b285509184d06184d1b28491928491e18491918491718492d12490918450618451218410918410618411e2e31192e31132e31112e31102e311424311c0c311b0c311c44251b4425194425134425131a25171825121825062e211c44191b44191944191344191718191218191118191018190e18190718190044091c40091b3e09173c09103c091c44111b441119441100181c00181800447000440000446c004464005c5000365000325000444c003648003830003630002e30002430003824003624003224001a2400121c003818003618003218002618004008003e08003c08003a08003808003810003610003210 5 40 0 5 39 0 (.R 152 0x5c6c0038540016082e266d1c3e550b2c09003e54005c4c002c082e367d15367d2e5a6d155a6d2e5a4d2d3c4d2d2e4d2e1a4d2d1a4d2e0e4d2d0e4d0104412e5a352d3c352d2e352d20352e0e352d0e352e5a1d2d3c1d2d2e1d2d201d162e09102e091c4011005a78005a6c005a5c005a40002e080040102d56792d326d2d56652b3c652d565d2b3c5d2d56412b3c4117480920381100567800566400485c0038102b2e792b2e6524565d2b2e411c3e111b3e1100565c005640003e102b1a5d2b1a411f36110056340036100020102b22792b22652b225d2b22351b3c11103c11102e11101a11003a54005644003c10002e10001a102018551d18551c18552b0e451d40311c40311e22111722110d221100403000561c0022102d22792b10792b10652d225d2b105d2e0e4d2b10452b0e35203831201231200c31203825200c252b4e212b0a212b4e1d2e221d2d221d27101d203819110e11005c44005a44003830003824004e20003818005614000e102d20792d246d2d205d1f18552e1a4d2e20452d20452e24412d24412e24351220352b0a351c3e311c3e25270a212d241d12201d2b0a1d270a1d2b081d1c3e192b4e151e10111710111110110d1011071011070a11004e14 11 2 12 10 2 12 (.L 64 0x1004110020080004101002090202110120110002400002100138410104411038091036090138111038111036111c20110038400036401c34411b34410038680034401c3e691a3e41003e681a007d1f4001000270004000010471200401010441000209000208023a051d4409013a09004474003a08225e75025e75005e742f40752f38752f4071005e802f38812f2a75005e70003a542f36712f5c6d2e3e6d1d4055005c7c0040542214bd0214bd2f2a812e367d2f2a71203855220429001408 4 16))))) = true ∧
    (iniOk 13 1 45 0xca31ba31a9318a315a31a4319431a521a42194212a31a511c411b41194115411341142110a4109410a310421ca40c940a9408a40a9308a307a305a30a4302a902a301a903410421032100a300410093204120413093389307930 ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 7 && ckA 13 2112 1 4 10 16914 45 0xca31ba31a9318a315a31a4319431a521a42194212a31a511c411b41194115411341142110a4109410a310421ca40c940a9408a40a9308a307a305a30a4302a902a301a903410421032100a300410093204120413093389307930 [] (ini ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 7) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩] (.R 76 0x284e8d284c8d2548791320011a0401180401110401112809132009100009003e6400487c004878004818004463004e90004e8c004e88004e2400509c0050980052a30054a4002844002640001e46001e420056a800284c001e38001c300014200058af00407f003a7a002a53000e32005094004a90004c8c00488c004a84004678003a7000386c003c6400346400346000365c003458002644002444000200002000002234001a2c004e28004824001424000220001620003e18003418001218005814000e14003408003208003008002c08002a08002808000008004010000c10002e0c 16 2 23 17 2 26 (.LM 69 0x16280a4e2d004e2c27462d27122d00462c00162423482d09482d00482c243c2d003c2c1e3e2d003e2c1f322d00322c19342d00342c1a0c2d001618240c2d1f0c2d0b1a19001a180d1219001a240d22250022241114250022281a102d1104291a02210034040014081f42791a2c050a100900427c004278002c04001008214a791a00051604051a2601080209004a7800344c0002082546791a004d020005002609001a2f004a8c00340000260000243400240825508d1a300113220112220900508c003000002200002608002208 10))) = true ∧
    (iniOk 14 1 70 0xdb31cb31ba319b316b315b31b431a431d521b521b421a4212b31b511d411c411a4115411341142110a410b310421cb40da40ba409b406b40b540da30ba309b307b305b30b4302ba095206520d420b420a4209420642054202b30352034201ba0b410a410941054101b303510a21092106210521042100b400b300430042004100a32041204130a338a307a30 ⟨true, false, 3, 10, 6, 9, 0, false, 2⟩ 7 && ckA 14 4416 1 4 11 16914 70 0xdb31cb31ba319b316b315b31b431a431d521b521b421a4212b31b511d411c411a4115411341142110a410b310421cb40da40ba409b406b40b540da30ba309b307b305b30b4302ba095206520d420b420a4209420642054202b30352034201ba0b410a410941054101b303510a21092106210521042100b400b300430042004100a32041204130a338a307a30 [] (ini ⟨true, false, 3, 10, 6, 9, 0, false, 2⟩ 7) [⟨true, true, 1, 4, 12, 13, 0, false, 3⟩, ⟨true, false, 3, 11, 6, 9, 0, true, 2⟩, ⟨false, false, 1, 2, 6, 9, 12, false, 2⟩, ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩] (.R 433 0x68105067f05066d05067f01066d011080fd0c78fd3f80f1407eed1208ed3c80e91280e91080e9407ee9107ee9407ce93c6ae93b6ae91208e9417ed9407ed93f76d93c76d51e04b94008b10246791730790f22790e22790b20790620793f10792e047940107140106d3f106d1e346123325d23045d293c51412049402049143c451e32453f0e453b0e453f0a451a30411e22413f0e31112e2d1d3c29142a29132a290b2e25172225170e250b0e25113c211e34211c34211b34211834211112213f0e213f761d35761d112e1d09101d3b081d35081d1616191416191216191116190f16194108194008193f08193c08193b08193a08193108190b2e151722151710150b10150710152958092658092750092900092500092300091e0009080c09070c093f76113c76113a76113b6c11316c113a6a112958111234113f0e11080e1100141c001418001414001410006cc4002a280076d80076d40076c00076b8003c54003c50003c44007638007630003c2800761c0076180060080076100072c3007eec007ee8007ee4007ed8007ec0004678004664007e1c007e18007e10000e100083000080fc0080f800528c00527800802000761c006a1c00161c0020180018180016180080100085070085030087080054a4002e4400824000804000304000783000303000302c002e2c002e24002e20002e1c002e140050080056ab004ea200890c0070d80076d40070d4006cd4006cc40058ac0058a4005898004e98003c74003a70003c68003868003668003460003c5c00345c007458006a58003c50003a4c003c48003648003420006a1c006a18005818001014006a10006210005810003410008b13006edb0068d6005ab300489a003e7b003e77003e73003e6f003e6b00890c0087080083000082fc0080fc0080f80080f0007ef00080ec007eec0078ec007ee8007ce80078e80076e8007ee40078e0007adc0082d80080d8007ed80076d80070d80076d40074d40070d4006cd40068cc0066c8006cc4006ac4007ec00076c00062c00064bc0076b80058ac0058a40054a40074a000509c005898004e98005200004a0000528c00008c00488c004e88004c88004280005278000078004678003c74004270003a7000406c003c68003868003668004664003c64003c60003460003c5c00345c00325c00305c007458006a58006258004458003c54003c50003a50002a50003a4c00384c002a4c00284c008248008048003c48003648003448003048002c48002848002648007e44003c44003244002e44002844008240008040007e40003440003040002c40002840002440002240003a3c00283c00223c007838007638003838002838002638002238001e38008234008030007e30007830007630003030002630002430002030001e30001c30002e2c002c2c00282c00242c00222c00202c001e2c00182c003c28003a28002a28002828002628002028001c28002e24002224001624001424008020007e20003020002e20002220002020001620001220007e1c00761c006a1c002e1c001e1c00181c00161c00141c00121c00101c008218008018007e18007818007618007418006c18006a18006218005818001618001418001018000e18008a14007e14002e14002214001614001414001214001014000e14007e08007408006208006008005c08005a08005808005208005008004e08000008002e08001008000e08000c08008210008010007e10007a10007810007610007410006e10006c10006a10006210005810005210001010000e10000c10000410005e0c003e0c 37 2 23 38 2 29 (.R 209 0x7e8000806c007e6c007e48004048007e40003640003c3c008030007e30001e1c002818001e18006e14005210003c10001e100c77012076fd1b76fd1276fd1076fd0c76fd4036813b368140206d3b206d1d3c512036494120494020493a20493b18492036411b34411b24413b18411d3c3d1e283d07283d06283d04283d1d26391426391324313c0c313b0c311d28290e26293c0c293f08293b0829360829143c1d14221d11101d140c1d143c191e24191424193c18190f18191408193f08153b0815370815293c11143c111422110514111110111e0e11110e110a0e110c0c110a0c11005250003c50003a4c00284c00284400282800262800245200244e003c48003648002848002648003440002440007630002430002030002220003c1c00221c00141c001818001418006c14001810056ad93670d53f08793b08793608791e0c493f08453b08453608453b0c31110c211e0c1d110c1d0a0c1d113c190a3c190c3019113c110c30111e0c110070d80070d4003030003c180020082c79013878d53b0c493a0c493b0c413a0c41181631063c291e20191420191120190a20191e1619120c09100c090078d40078b0007640003c2c00302c002418002018006a140c79013c74d53c04b13f0e793b0e793b0a453b0c411e2e2d180c2d1e2e1d11121d110a1d123019103019377a153f0e153b0e15350e153c7409007458006a58007838007830007a140078f600445b0078e8004e88003c5c00121c003018000e14004e080030103c80e92e04791e465d3a204909161d1116191810190716150b12151e5209274c091810110080e8004c8800465c007648007440003c2c00222c001624003020003c18001614005208004c08 5 55 0 5 54 0 (.R 172 0x787000784c001c083c1c713c1c4d0238391c5c090e3c09005c70007838003c08001c082e7671023c393c28391e5c09005c780076700078502e76793b1c712e1c713c7e513f3c512e76393c18393c14390e38310e3c29007e78007678007870007670007e50007638003c380038304040853f28793b28793f22793b22794018713c18713b0e713f6c513b6c51363c513f22513b225140184d3c184d3b6c393628391e28391c26311c1c311c261d13101d008080006c78006c50007e44007644006c3800383800283800263000782800262000261c202501410cb136227936225140244d3f6c453b6c451e3a391c3a39143a393b0839360839133a313c7e290e3a29130e21133a1d4124190e3a11008248008048006c44003a38003a30007e28003a1c003a10127f05127f01127ee93f14793b14793614793f12453b12453612451d1e391d1e311d0c313f6c293b6c293f0a293b0a293f6c253b6c25361425133a1d1d1e1d1d0c1d1d1e191d08191d28111d1e11007e80007e48003a3c003a30006c28003a1c003a18007e14007614003a100028104036813f36813f08793b08793608793c0c513f08513608513f20493f18493f0a453b0a45360a453f08453b08453608452036411d3c3d1d0c31360a293f0a253b0a25360a251d0c1d1d081d1d28193f6c153b6c15145211143c110f3c111e28111d2811112811140c110f0c11006c14 14 2 12 13 2 12 (.R 22 0x214c09004c842158992c80852c38852c80710080b00080842c83014038852c04710082b00080700038082c1b054078714026712c047140784d2c04351c1c09001a08 33 2 15 32 2 15 (.L 106 0x3f2c493f0e49122c1d007e58002c483f74591274593f0e59007458002c1c3a765916761d0076583b6a59166a1d006a58356c593b08593a0859350859006c58002c10366259166211006258316059006058316059302059006058006040300c59300c413008193076110076c03b0ec100601c1676d53b0c593a0c59360c59350c59310c5930041d160c11007658002c18000e08002c103644593b0c59360c59164419075009070809025011164411006c8800501c0044180050100044102208d928081d2218192874112218110074a000443000501c2876e9077ec13a7ea1224c3128101d007ec0007ea00076a0004c300050203020fd2820fd2818ed2820e9282031262031280421006040005040004c400010083f04a1300441280441260441082009007e080020080240fd0224fd0220fd024049022049024041004008 18 63)))))) = true ∧
    ckA 12 1088 1 4 9 16914 41 0xb8409840794078406940684095408540b830a83098307930783068305930583094308430b420a420942084205420293035208510941084105410193035103410521042100940093004100832083304120413 [] [] [⟨false, false, 3, 8, 10, 11, 12, false, 3⟩, ⟨true, false, 3, 8, 6, 7, 0, false, 2⟩] (.R 269 0x23a7121466d08145104145107125122284918284917264918224912164514244118224114144123423d24343d241a3d221a3d141a3d24443524283522283521283518283524163522163512282d0d282d14222d12202d10142d122029141629111629121229182825112825182425142425102425141625111625240e25220e250d1421244e1d224e1d11201d0b201d0d121d0b121d0806190720151016151014150814150712151f2a0d07200d151c0d14160d10160d10140d08140d07120d0e0a0d0a0a0d04020d234e09214e091d4e09000c10000c0c001c18001a18001c14001a10001c0c00283c00283800283400263400282c00281800280c003050002e4c00304400323c002e3400446800426400446000425c00445000425000423c00423400141400141000101000140c00488800468400486800202c00202800202000201c00201400200c004008004c93004a8f003c82004e98004e94004e90004e8c004e88004e84004e74003c7400284800264800244400244000283c002a38002834002424004e1c001a1800141800141400121400140c00120c00509f003476002c57002c53002c4f002c4b00183a001836004e98004e94004e90004e8c00488c004e88004888004e84004684004e74003c74003a7000466c00426c00486800446800426400446000346000425c00325c003e54004850004450004250003050002e4c003048002e4800284800264800304400284400244400284000244000224000463c00443c00423c00343c00323c00283c002a38002838004234003034002e34002834002634001e3400482c00442c00282c00222c00202c001a2c002428002228002028001e28001a28001628004824004624004424002224002024001e24001a24001824001624001424002020001a20001420004e1c00481c00461c00441c001e1c001a1c00161c00121c00101c002818001c18001a18001418001018002014001c14001614001414001214001014000e14004610004210001210000e10000c1000280c00200c001c0c00160c00140c00120c00100c000e0c000c0c000a0c00080c005008004e08004608004208004008001208000e08000808000804000604002c00 3 31 12 3 32 12 (.R 0 0x0 2 28 0 2 27 0 (.LM 251 0x4208211e09211a09001e08001a080f46090d16090046080016082336092136090b06090036080016080006080f0e091b08090d08090b0809030809003610000e0800080802121d1b12110212110936090036241b24250036480036241b12491b4625231425230e2523082523101d23081d003648004628004620001e1c0046100036101b14492342291b42292342212114210f321d2342111b421121141100422800422000321c081485071265071065213229191425191421003228192e29192e21171421002e28171029192e21002e20171029172621131421002628002620191e290f12292108291708291308290f48252108211708211308210f481d001e2800482400481c004210002e1000261000080c0712910f4429243425241e25191e251726210f121d211a11171a11131a110b1a11040c0d004428003424001e24002620001a10000c1000080c2230292212292210291a44250f4425171a21131a210f441d0d28110b281106281104280d004628003028004424004620004420004220001a2000441c002810040e35182229221a29211a29181a29230829210829223025220e252228210d282123082121082122301d22281d0d281d0428191410110d1011061011140e1104100d080a0d002228001a2800302400282000142000301c00281c00101400141000101000100c2228291828291128290d2829182225221a25181a252228210d282122202114202114142106142118281d18221d18201d14201d11121d0a28190820150a201108201108200d040e0d070a0d000e14000e10000e0c00444000304000284000463c002828002224001a2400202000221c00201c00201000060807124518244122124118124114124123483d24443d0712350412352224291824291724291424291324291124292228251828251128250d2825122025100e2111161d14121d10121d0428191412111012110d12110a121103400900121000304800483c00443c00283c00423400242800282400202400161c000e1400281000400c000e0c003608 2))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_1012 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 16914 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_1012.1 [0, 1, 2, 3, 4, 5, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.1 [0, 1, 2, 3, 4, 5, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE_k : Ru n d b true false (3) (e) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_1012.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_AA_C1 : Ru n d b false false (1) (2) (6) (e - 2) (2 * (3) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Rf_CE1 : Ru n d b false false (3) (e - 1) (e + 1) (n - 2) (2 * (3) + 1 + 2) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ k by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_C : Ru n d b false false (2) (5) (6) (e - 2) (2 * (4) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
  have h_Mf_CE1_0 : Ru n d b true false (3) (e - 1) (6) (e - 2) (0) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show k + 1 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_A1C1_C.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))))) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_1012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_CE1_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r2_1230 :
    (iniOk 12 1 43 0xb831983179315931a43194319421842154213421b511841154113411421109410421b940a94098407940694095409430b4209420542028303520841054101830351052100840083005100833041204130832b411a411 ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10 && ckA 12 64 1 4 9 6210 43 0xb831983179315931a43194319421842154213421b511841154113411421109410421b940a94098407940694095409430b4209420542028303520841054101830351052100840083005100833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10) [] (.LM 108 0x467c003e6c004a8c00006c004c94004c80004000260481200401201009004020200221012821000250011a51000234010e3500021c01101d0002200108352008210108210d0c11080c11001a180010180d2219082219002218111219002224111c25002238004c0811123914223511142526000900284400223c00222800282000000811163d111a2d112029111629142221111a21010421000209001008001a20001a1c00223400222c00264400480000284c004a90002a50001218002c57004e94002e58001c2400509f0052a000305c0020380020280054a700449200448e003c7e002447002443001836004484004004004c00000200003c74004270003a70003868003260002844002240001e2c001a2c00182800162800142400161c00101c001218005408000208000e08003614003214004010000210000c1000340c00240c 31)) = true ∧
    (iniOk 13 1 32 0xa42154213421c511b51142110421c940a94098407940694095409430c420942054202830841054101830351052100840083005100833041204130832b411a411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10 && ckA 13 2112 1 4 9 6210 32 0xa42154213421c511b51142110421c940a94098407940694095409430c420942054202830841054101830351052100840083005100833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10) [] (.L 100 0x101219002018001218101019091019001018060221000220010e2100021c011a1d00023401263500024c1336051b1a4d0036340d36051b12350036241b2025091a21002024001a241024250d24250024241214250036400024281b16411b0e351b042d121c291b041d1b3e09001c28003e081320350e20291f000900264000203800202c002028000008101639122035101a2d121e29101e29101629101a21010421000209001008001a20001a1c00203400202c00244000243800264800284c002a53002c54003e6c002e58001e28003c7e00386f00305f00224300223f001836003c74003604003e00000200003a6800346400243c00203c001c2c001a2c00182800162800142400161c00101c000218001218000208001608000e08003014003810000c1000320c00220c 6 16)) = true ∧
    (iniOk 13 1 32 0xb42154213421c51142110421c940a94098407940694095409430c4209420542035209410841054101830351052100940083005100833041204130832c411b411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11 && ckA 13 1088 1 4 9 6210 32 0xb42154213421c51142110421c940a94098407940694095409430c4209420542035209410841054101830351052100940083005100833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11) [] (.LM 92 0x2834140835002810001a101402110d0e11000250000e100110510138210710110038200010101c08211410110d0c11080c11001a180010180d2219082219002218111219000210003e040022240028200010081f0405111e251c0421081c1d1c3e09081c090e0e0900223c001c1c003e0811123d1114250e221d11161d1f000900222c002228000008111a2d112029111629000209001c20001a1c00223800223400222c00222000264400284c002a50001218002c57002e58001e24003e7000305c00203c002028003c7e003263002447002443001836003c74003804003e00000200003a6c003668002240001a2c00182800162800142400161c001218000208000e08003214003810000c1000340c00240c 13)) = true ∧
    (iniOk 14 1 32 0xb42154213421d511c51142110421d940a94098407940694095409430d420942054202830841054101830351052100840083005100833041204130832c411b411 ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11 && ckA 14 5184 1 4 9 6210 32 0xb42154213421d511c51142110421d940a94098407940694095409430d420942054202830841054101830351052100840083005100833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11) [] (.L 100 0x101219002018001218101019091019001018060221000220010e2100021c011a1d00023401263500024c1336051b1a4d0036340d36051b12350036241b2025091a21002024001a241024250d24250024241214250036400024281b16411b0e351b042d121c291b041d1b3e09001c28003e081320350e20291f000900264000203800202c002028000008101639122035101a2d121e29101e29101629101a21010421000209001008001a20001a1c00203400202c00244000243800264800284c002a53002c54003e6c002e58001e28003c7e00386f00305f00224300223f001836003c74003604003e00000200003a6800346400243c00203c001c2c001a2c00182800162800142400161c00101c000218001218000208001608000e08003014003810000c1000320c00220c 6 16)) = true ∧
    (iniOk 12 1 28 0xb940a940984079406940954098307930693059309430b4209420542028308410541018303510521008300510083304120413083274116411 ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6 && ckA 12 1024 1 4 9 6210 28 0xb940a940984079406940954098307930693059309430b4209420542028308410541018303510521008300510083304120413083274116411 [] (ini ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6) [] (.L 80 0x1a2a25003424002a241a2a25151c25002a38151239153225003224192825002824141c25002838141239143025003024182625002624131c25002638131239132e25002e24172425002424122c25002c24162225002224111a25003454003250002a5000304c00284c002e48002648002c44002444002234001a24111e350d1e25001e34001e240f14350f1829111c250f1c250f1425001e30001e2800223c002c48002c44002e5800305f003260003464001c2400366b00203f00203b001632003254003050002e4c002238001e38001a2800182800162400142400122000141c001018000e08003614000c1000200c 9 26)) = true ∧
    (iniOk 13 1 31 0xc511751165115411341142110421ca40ba40a9408a406a40a540a430c420a420293094105410193035105210094009300510093304120413093274116411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6 && ckA 13 2176 1 4 10 6210 31 0xc511751165115411341142110421ca40ba40a9408a406a40a540a430c420a420293094105410193035105210094009300510093304120413093274116411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6) [] (.LM 93 0x220013421010e2100342000021c1a0e21011a1d00023400341c0d34050124351a1a1d000248003434123a051a1635003a4800342c1200751a1e2d00004800343c1238751238010f36691c22491b1c3d0038440036381136711b22390036441b2445002444002238111e39121e3500243c001e3811346d0136690f16390f1a2d1a042d0104211a041d1a0009001008001a20001a1c001e34001e2c00223c00244400264800284f000068003668002a50003a0000380000386c002c54003c77003c73002e5b00203f001836003a70003a0400026c00006c003668003464003260003648003444001c2c001a2c00182800142400161c00101c001218000208000008001608000e08002e14003c10000c1000300c00200c 8)) = true ∧
    (iniOk 13 1 31 0xc511851165115411341142110421ca40ba40a9408a406a40a540a430c420a420293094105410193035105210094009300510093304120413093284117411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7 && ckA 13 2112 1 4 10 6210 31 0xc511851165115411341142110421ca40ba40a9408a406a40a540a430c420a420293094105410193035105210094009300510093304120413093284117411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7) [] (.L 98 0x1101d00022000021c013421011a1d0002340034200124351a0e2100024800341c123a050d34051a1a1d003a48003434120075001e491a163500003c00342c0f34011a1e2d00343c1238750f36691c22491b1c3d0038440036381136711b22390036441b244500244400223800163d111e39121e3500243c001e38001e2c11346d0136690036690b36690736690f16390f1a2d00042d1b042d0104211b041d1b0009001008001a20001a1c001e3400223c00244400264800284f003668002a50003a0000386c002c54003c77003c73003602002e5b00203f001836003a70003a0400026c00006c003668003464003260003648003444001c2c001a2c00182800142400161c00101c001218000208000008001608000e08002e14003c10000c1000300c00200c 7 1)) = true ∧
    (iniOk 14 1 31 0xd511851165115411341142110421db40cb40ba409b406b40b540b430d420b4202a30a41054101a30351052100a400a3005100a33041204130a3284117411 ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7 && ckA 14 4416 1 4 11 6210 31 0xd511851165115411341142110421db40cb40ba409b406b40b540b430d420b4202a30a41054101a30351052100a400a3005100a33041204130a3284117411 [] (ini ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7) [] (.L 98 0x1101d00022000021c013421011a1d0002340034200124351a0e2100024800341c123a050d34051a1a1d003a48003434120075001e491a163500003c00342c0f34011a1e2d00343c1238750f36691c22491b1c3d0038440036381136711b22390036441b244500244400223800163d111e39121e3500243c001e38001e2c11346d0136690036690b36690736690f16390f1a2d00042d1b042d0104211b041d1b0009001008001a20001a1c001e3400223c00244400264800284f003668002a50003a0000386c002c54003c77003c73003602002e5b00203f001836003a70003a0400026c00006c003668003464003260003648003444001c2c001a2c00182800142400161c00101c001218000208000008001608000e08002e14003c10000c1000300c00200c 7 1)) = true ∧
    ckA 12 1088 1 4 9 6210 53 0xb5416541b83198317831583184316431b5216521b421842164215421b511a51185116511b411a411841174116411541135113411421109410421b940a94098407940694095409430b4209420542028303520841054101830351052100840083005100832083304120413 [] [] [⟨true, true, 1, 4, 10, 11, 0, false, 3⟩, ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩] (.R 410 0x3c0c1e0c0d003c18003c0c0636790336791b0c0d003c18003618063a6d1e0a191d0a19003c14003a140024041e16151d1615121605003c2c003a2c0016040b36790536790b36750536751e122d1b16150b0a0500362c003c24000a040640b90648811e122d1d122d1b122d1e1e251e1a25120c050b0c05050c05003c3c003c34003c2c003a2400362400481800480c003e0c000c040006040f36790936792502492102491e223d1e22351e222d25022d21022d1d1e251b1e252e02192602192502192402192202192102192002192502152102152c020d2a020d26020d25020d24020d22020d21020d1f020d120c05030c050b0805060805050805003c44003a3c00363c001610000c10000a101146790d46790f3a6d093a6d2502492102491d1a3d2322351d122d1d1a250b1e11061e11051e11121e051208050f0805004644004634003a34002410001e10113a8d0d3a8d040e491d2235040e2d12221d121e1d0b1e1d041e190f0e11003a4400221c001e1c2324451d24451e22351d2235111e1d111a1d12181d11181d0f181d0f141d0f1411002444002234002430002230001e30003a2c001e28001a1c340c491d243d111e35071035111c311210311110310f10310f0e311d242d121e2d07102d04102d0f1029121e21111e210d1e210b1e210d121d0f101d041e190f1a150f12150f1011050e1100243c002238001e34001e24001e2000121c002418000e1400240c0140b92e5e91123a8d1136790d36791136750d36752b4671283a6d273a6d0b346d06346d0d226d1c3669340c4907103d04103d1b003d111e39111a390f12350f1c31111a31121e2d0f16290f1625111c210f1c210e18210b14210f12210d12210d181d09181d0b141d121e190f16190718150f16150c12150b14110614110a0e11121e0d2e40092032091f48051b3401000c0c000c0400361800341800241800161800161400161000362c00342c001e2c001e24001e0c004a6400426400406400223c00223400400800528000244400243c005ca4005c80003868002648001010000e1000284f005eb8003a70003c6c003a6c002a5000182400182000181c0018140060bf0062c000487c004678004674004670004064002c54001e38001c34001c3000342c001e2c001e28001c20003418001e18001418001e0c004008004004003e040064c7004c97004c93004c8f003a82003a7e002e5b00203f00203b00142e0062c0005eb80066b4005ca4005aa00056a000569c00509c006898005e90005c9000568c006888005888005488004c88004a84005c8000528000488000487c004678005074004e74004674003c74004e70004670003a70003c6c003a6c00386c003868003668004264004064003460002c54002a50004248003a4800264800364400244400363c00243c00223c002238001e38001e34001c34001e30001c30001a3000362c00342c00222c001e2c001e28001628001a24001824001624001c20001a2000182000162000142000122000181c00161c00141c00121c00101c006818003618003418001e18001618001418001a14001814001614001214000e14000c14001010000e10000c10000a1000680c00640c000c0c000a0c004008003208002e08006804005c04005804005404004c04004a04004804004404004204004004003e04000804000604003600003400003000002000001e00 30 3 0 31 3 0 (.R 49 0x420c210c0d004218210a19004214214a19250619211615214a0d00422c004a18004a0c06329503329521242d250a19190c0d004248003218004a14124a850b4a85054a8525164919021925161519020d004a2c0032040b329519160500322c190c2d003218003204010465190419020c05000c08000404065c09015c092e0c05005c182e4819004818240619243e0d003e0c 33 3 0 34 3 0 (.L 60 0x2b4e7100569c0056702b349d2b34710056682b506928366900506c2b507127507128346d005070005068005aa00066b40068cf005070005068004e68006804284e71284e69273869340c05004e70006818273671283a6d273669344c193444193424050056a000569c00509c00507400507000506c004e6c0058af0054a300549f006848004c1800441800680c00580c00540c0054041206d126061922061934440d2c440d2a440d26440d2a440522060500440c 28 43))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_1230 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 6210 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨ (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_1230.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1230.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1230.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1230.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mt_AC_0 : Ru n d b true true (1) (4) (6) (e - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_1230.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1230.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1230.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1230.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_1230.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mt_AC_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r2_1232 :
    (iniOk 12 1 31 0x7981b931a9319831793159319431a421542129313421b5111931421109310421b420a420b510a510651094105410351052100510041204130832b411a411 ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10 && ckA 12 64 1 4 9 18498 31 0x7981b931a9319831793159319431a421542129313421b5111931421109310421b420a420b510a510651094105410351052100510041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10) [] (.LM 119 0x203c10043d10020900024000200810060510060901080d00040c00080c10300902180d04180d0030400018080018101006610c08090c021118260d00023000260c01263113180d002630131c3100263813163900262c0b2e4d13182d002630002e2c0b005d13083100002c00181000182d0c0011000030000431000210002e04001e08001808170405001a2d0f3c090c3c09003a09003a00000034003c08003008002e080000101d02010d04010404011e00091800091700090f0009003a040000080030791332611d04051d2e0100243d0002090d120900243c00200c002a4b002a43003054003c6000326000346700366800386c003a5c002e4c003c30001c2c00182c001a2400180c002c5e00143200142e001026003a70002c5000324c002604003000002e00000200000048002844003c3c00223c001c34001c30001a2c00142000101c000e18000c14003a08000208001208002610000a10000410001e0c001c0c 15)) = true ∧
    (iniOk 13 1 31 0xc931b931a931a421942154213421c511b5116511641142110421c940a94098407940694095409430942029309410094009300833041204130832b411a411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10 && ckA 13 2112 1 4 9 18498 31 0xc931b931a931a421942154213421c511b5116511641142110421c940a94098407940694095409430942029309410094009300833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10) [] (.LM 88 0x2c00160e01002c1c16021d01181d000230011031000220010c21000218010e1900021c010e21013a1d003a1d003a1c1d001d00001c00381d00381c1c341d00380000341c1c3a011a281d16041d163609003a0000281c0036081d02011a041d14041d1b00091a0009140009003a040000081d04051d36010c142101041d00041d000209000e0800181c00101c00101800142000162800182c001828001a30001c37001e38003a6c003868003658002a5000203c001424003c77003c7300326e00326a002e5b002e57002243000c26003a70003260002c0400360000340000020000345000005000304c002648000e18003c08003a08000208000e08000c08002214002e1000240c 0)) = true ∧
    (iniOk 13 1 30 0xb42154213421c51142110421c940a94098407940694095409430c42094205420352094101930351052100940093005100833041204130832c411b411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11 && ckA 13 1088 1 4 9 18498 30 0xb42154213421c51142110421c940a94098407940694095409430c42094205420352094101930351052100940093005100833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11) [] (.LM 80 0x24301208310024100018101202110c0e11000248000e100110490134210710110034200010101a08211210110c0c11080c110018180010180c1e19081e19001e180f1219000210003a04001e241d04050f1a251a04211a3a09001e34003a080f12350f14251d0009001e280000080f1c290f162900020900242000182000181c001e30001e2c001e2000223c00244400264800121800284f002a50001a24003a68002c54001c34001c28003876002e5b00203b00386c003404003a00000200003664003260001e3800162800142400161c00101c001218000208001008000e08002e14003410000c1000300c00200c 12)) = true ∧
    (iniOk 14 1 33 0xb42154213521d511c511341142110421d940a94098407940694095409430d420942054202930352094101930351052100940093005100833041204130832c411b411 ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11 && ckA 14 5184 1 4 9 18498 33 0xb42154213521d511c511341142110421d940a94098407940694095409430d420942054202930352094101930351052100940093005100833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11) [] (.LM 89 0x3c6c1e3e6d1e346d003c68003e78003e6c00407f0040702004711c10090038201c022101262100024c01184d000230010e3100021c01101d0002200108311c08210108210c0c11080c110018180010180c2019082019002018101219002024101a25002034004008101235101425200009002028000008132031101e2910162901042100020900100800262000182000181c00203000202c00202000244000264800264000284c001218002a53002c54001a24002e58001e34001e28003a7300305f00223f00380400400000020000366800346400203c002038001c2c00162800142400161c00101c001218000208001008000e08003014003a10003810000210000c1000320c00220c 27)) = true ∧
    (iniOk 12 1 26 0xb940a940984079406940954098307930693059309430b42094205420293019303510521009300510083304120413083274116411 ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6 && ckA 12 1024 1 4 9 18498 26 0xb940a940984079406940954098307930693059309430b42094205420293019303510521009300510083304120413083274116411 [] (ini ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6) [] (.L 72 0x182625003024002624182625131825002630131231132e25002e24172425002424121825002430121231122c25002c24162225002224111825002230111231112a25002a24152025002024102825002824141e25001e240f16250016240b1a25001a240f18250d18250d1425001a28001e34001e2c00284000283c002a50002c44002a40002c57002e58002e4800305c00304c001824003263001c33002e4c002c48002648002a4400244400224000203c001e30001a30001e2c001a2c00162800142400122000141c001018000e08003214000c10001c0c 9 24)) = true ∧
    (iniOk 13 1 26 0xc511751165115411341142110421ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093274116411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6 && ckA 13 2176 1 4 10 18498 26 0xc511751165115411341142110421ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093274116411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6) [] (.LM 83 0x21c012a1d010c1d002a1c000218150c1d011219000224002a18092a05011a25151219000234002a240d3005151025003034002a200d0061151621000034002a2c0d2e610d2e010b2c5517183516142d002e30002c280c2c5d161829002c300c2a59012c55161a310d162515042101041d150419150009000e0800121c00121800162400162000182c001828001a30001a2c001c34001e3b000054002c5400203c003000002e00002e5800224000326300325f00244700305c003004000258000058002c54002a5000284c002c34002a30001828001628001420001220001018000e18000208000008001008000c0800241400321000260c 7)) = true ∧
    (iniOk 13 1 26 0xc511851165115411341142110421ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093284117411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7 && ckA 13 2112 1 4 10 18498 26 0xc511851165115411341142110421ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093284117411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7) [] (.L 88 0x10e1900021c000218012a1d011219000224002a1c011a25150c1d000234002a180d3005092a05151219003034002a240d006100163515102500002c002a200b2a01151621002a2c0d2e610b2c5517183516142d002e30002c280c2c5d161829002c300c2a59012c55002c55082c55062c55161a3100102d0d162500042116042101041d160419160009000e0800121c00121800162400162000182c001828001a30001a2c001c34001e3b002c5400203c003000002e5800224000326300325f002c0200244700305c003004000258000058002c54002a5000284c002c34002a30001828001628001420001220001018000e18000208000008001008000c0800241400321000260c 6 1)) = true ∧
    (iniOk 14 1 26 0xd511851165115411341142110421db40cb40ba409b406b40b540b430b4202b30b4101b300b400b300a33041204130a3284117411 ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7 && ckA 14 4416 1 4 11 18498 26 0xd511851165115411341142110421db40cb40ba409b406b40b540b430b4202b30b4101b300b400b300a33041204130a3284117411 [] (ini ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7) [] (.L 88 0x10e1900021c000218012a1d011219000224002a1c011a25150c1d000234002a180d3005092a05151219003034002a240d006100163515102500002c002a200b2a01151621002a2c0d2e610b2c5517183516142d002e30002c280c2c5d161829002c300c2a59012c55002c55082c55062c55161a3100102d0d162500042116042101041d160419160009000e0800121c00121800162400162000182c001828001a30001a2c001c34001e3b002c5400203c003000002e5800224000326300325f002c0200244700305c003004000258000058002c54002a5000284c002c34002a30001828001628001420001220001018000e18000208000008001008000c0800241400321000260c 6 1)) = true ∧
    ckA 12 1088 1 4 9 18498 41 0xb421942154213421b511a51185116511b411a41184117411641154113411421109410421b940a94098407940694095409430b420942054202930352094101930351052100940093005100832083304120413 [] [] [⟨true, true, 1, 4, 10, 11, 0, false, 3⟩, ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩] (.R 340 0x3828003628004e0c00460c00400c003e0c000c040006040a34790534790a34710534710a346d05346d1c12292702292302291f02292702192302191f02191a14152702151f021527020d23020d20020d1f020d030c050a0805060805050805003428003824001410000c10000a102302451f02452702392302391f02392112291c12291b12291a1229270e291c1c251c18252702250a1c11061c11051c11111c05091c051108050e080500383800383000382800422400362400342400141c002210001c100936850e3471093471040e451c20391c20311c2029040e291b1c251a1c2511201d111c1d0a1c1d041c190e0e1100384000363800343800201c001c1c1042710c42710e36690936691b1839270e392112291b12292118251b1825270e25101c1d091c1d10181d11161d10161d0e161d00424000423000363000222c00202c001c2c00181c1036850c36851b2031071031101a2d11102d10102d0e102d0e0e2d071029041029111c21101c210c1c210a1c210c121d0e101d041c19270e150e1011050e11003640002034004228003628001c2000121c000e141036850a36852144791034710c347110346d0c346d1e36691d36690a32690632691104611e28451b22411b22390710390410391a0039101c351018351a20310e1a2d10182d1b2229111c290e1825270e25111c21101a210e1a210d16210e12210c12210c161d09161d0e18150716150e12150b121520500d2746051a3201000c0c000c04003418003218002218001418001414001410003428003228001c28001c24001c18001c14002038002030002240002238002228002218002444001010000e1000264b00386800366800284c00284400162400162000161c001614004e8c00448400447400427000426c002a50001c34001a30001a2c003228001a20004e1c00321800500c003c08004e04003c04004ca2004c9e00488f00488b00488700367a003676002c57001e3b001e37004c94004e8c00448400508000467c00447800427800447400427000426c003c6c003a6c00386c003868003668004a64003464004e6000325c003c50002a5000284c003e44003c44003644003044002844002444003440002240003438002238002038002034001c34002030001c30001a30001c2c001a2c00182c003428003228002228002028001c28002224001c24001824001624001424001a20001820001620001420001220004e1c00161c00141c00121c00101c003418003218002218001c18001418002214001c14001814001614001414001214000e14000c14001010000e10000c10000a1000220c00120c000c0c000a0c004e08003c08003008002c08002208005004004e04004804004604004004003e04003c04000804000604003400003200002e00001e00001c00 3 32 0 3 31 0 (.R 63 0x3e44003e3800421800420c00380c0636850336851f14451f14391c0c0d1b0c0d003e2800381800361800220406347903347506347103347106346d03346d1f0a291a0c0d111405004218003818003618003418003e140014040a42790542790636691f0c451f0c391f0c29210a29210a191c0a191b0a191f0c150a0a05004228003e18004214003814003614003c0c000a040a36850536851f06191c14151b14151f06152702151f02151e020d110c050a0c05050c05050605003e0c 28 3 0 29 3 0 (.L 106 0x181405003028003004180c29180c05003018003004010461180419020c05000c08063c09003c18182229181c29182219181c191e0a19062209061c09003044003038003c14002208001c08181c45021c45184e39181c291e14150e4e09023c05004e38003038003c28001c08003c04271239181239021239184e291e2229180a29184e25184e19180619184e15184e0d094e09064e091e2205003c44004e28004e24004e18004e14004e0c1e0c45271439270c39274629270c291e0c29274625232225231c25231425270a25230a252706252306252746191e4419274615232215231c15230c152706152306151e061527460d1e440d23220d230c0d00464400463800462800461800441800440c233e45233e391f2239233e291f22291f1c292242191e4219233e191f221922061921061922420d1e420d223a0d003a0c 1 24))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_1232 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 18498 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨ (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_1232.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1232.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1232.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1232.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mt_AC_0 : Ru n d b true true (1) (4) (6) (e - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_1232.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1232.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1232.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_1232.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_1232.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mt_AC_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r2_2012 :
    (iniOk 12 1 28 0xb511a51165115411351152110511b840984079406940954094202930b51065105410351052100930052004100833041204130832b411a411 ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10 && ckA 12 576 1 4 9 16916 28 0xb511a51165115411351152110511b840984079406940954094202930b51065105410351052100930052004100833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10) [] (.LM 83 0x16180b20190b08190b0e1100161c0020180b081d100e1900201c00161010081d0b2011002010041e410f36110b361100363c00362c0f026d0b026d00023c00022c01203d01202d0002401034050034400f00050b04050f34011a16411a163d01340900342c003408000e100b04691a1e411a1c3d1a04391a0009070c11000e18000008101e2d0b121907121900020900121c00121800203c001424002240001628001608002447003404002648001e3800182c00361000326e00326a00284f001a3300103a00360400340000020000326000305c002e58002c54001e2c001624000208001c08001008002814000210000c10002a0c001a0c 6)) = true ∧
    (iniOk 13 1 30 0xa5116511c4115411351152110511c8409840794069409540943094202930c510651094105410351052100940093005200833041204130832b411a411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10 && ckA 13 2624 1 4 9 16916 30 0xa5116511c4115411351152110511c8409840794069409540943094202930c510651094105410351052100940093005200833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10) [] (.LM 74 0x1010080211081811000220001810010e210c041100021c00180801181d0c0209000230012431000248123a05003a480c00050c3a011d16491d1631003a2c0b04751d10491d04211d0009000008122031040e3112202d010421040c1d00020902021100100800182000181c002030000c1000224000121800244400244000142400242000264800162800284f003a04000200002a5000203c001a2c003876003607002c57001c37000e3e003a0000386800346400326000305c00202c00182c00101c000e18000208001608000e08002c14003610000210002e0c001c0c 4)) = true ∧
    (iniOk 12 1 11 0xb8409840794059309430293009300832083379306930 ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6 && ckA 12 1056 1 4 9 16916 11 0xb8409840794059309430293009300832083379306930 [] (ini ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6) [] (.L 16 0x80009001008000008080209000209001000000e02001220000e18000c1400142700081600100400020000080c001408 2 8)) = true ∧
    (iniOk 13 1 12 0xc940a9408a407a405a30a4302a300a30093209337a306a30 ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6 && ckA 13 2208 1 4 10 16916 12 0xc940a9408a407a405a30a4302a300a30093209337a306a30 [] (ini ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6) [] (.L 17 0x80009001008000008080209000209001000001223000e02001424000e18000c1400162b00081600100400020000080c001608 2 8)) = true ∧
    (iniOk 12 1 17 0xb8409840784085407540b51085107510541034104210041004120413083374106410 ⟨true, false, 1, 4, 6, 7, 0, true, 2⟩ 6 && ckA 12 1024 1 4 9 16916 17 0xb8409840784085407540b51085107510541034104210041004120413083374106410 [] (ini ⟨true, false, 1, 4, 6, 7, 0, true, 2⟩ 6) [] (.LM 42 0x1c080e0209001c040e0005001c000e1201001c240e02250e1a05001a040d18050018040c00050018000002080d14050c12010e04010c0401010009001e3800140400120000203f00162b001627001c34001a30001a2800182400120400020000002000101c000e18000c14002008001c08001808000008000a1000160c 2)) = true ∧
    (iniOk 13 1 26 0xca31ba31a9318a315a3194319421941109417540c510751065105410351052100430052004200410093204120413093374106410 ⟨true, false, 1, 4, 6, 8, 0, true, 2⟩ 6 && ckA 13 2176 1 4 10 16916 26 0xca31ba31a9318a315a3194319421941109417540c510751065105410351052100430052004200410093204120413093374106410 [] (ini ⟨true, false, 1, 4, 6, 8, 0, true, 2⟩ 6) [] (.L 82 0x10161d00202c00201c10142d10122d10102910101d002024002020101825100c21002030002018101a31100421100219100209002034002004101835100005100031002000101c01082209001c00001a300000300018240022200c16251114210022280016240002180a26450b0e250b141d01041900262800141c0010180002080a2a4d15284d1004011516290a0c1d011419081419010009001420001418002a5000162800161c002c57002e5800182c00305c001a30003263001e3b001e3700284c002648002644002444002038000200002a2c00022800121c00101c000e18003214002208002008000008000c08000c10001e0c 7 16)) = true ∧
    (iniOk 13 1 19 0xc940a9408a4095408540c510a510951085109410541034104210041004120413093384107410 ⟨true, false, 1, 4, 6, 8, 0, true, 2⟩ 7 && ckA 13 2112 1 4 10 16916 19 0xc940a9408a4095408540c510a510951085109410541034104210041004120413093384107410 [] (ini ⟨true, false, 1, 4, 6, 8, 0, true, 2⟩ 7) [] (.LM 62 0x202c10022d101205002024002004101e25101c0500203c00203810003d1000390f1401001e28001e240020000f04290f02251002010f0209002004001e041022050f1c05002204001c040e0005110405001c000002081018250f16050e14011004010e04010a0009010009002240001824001604001400000200002447001a33001a2f001a2b001026001002001e38002030001e2c001c2800120400101c000e18000c14002408002208002008001c08000008000a10001a0c 11)) = true ∧
    (iniOk 14 1 32 0xdb31cb31ba319b315b31b431a431a4212b31a4110b410a410b31db4085401ba0d5108510651054103510341052104210052004100a32041204130a3384107410 ⟨true, false, 1, 4, 6, 9, 0, true, 2⟩ 7 && ckA 14 4416 1 4 11 16916 32 0xdb31cb31ba319b315b31b431a431a4212b31a4110b410a410b31db4085401ba0d5108510651054103510341052104210052004100a32041204130a3384107410 [] (ini ⟨true, false, 1, 4, 6, 9, 0, true, 2⟩ 7) [] (.L 144 0xb10090016080010080b0e09080e09000e08070809000410022011002010040041102a11002a4000200010285510280100284014024100280414220500284414004500280014140100282814162900282c14102d002820141221000e1100282400001c151441142a01151829140c25000c1d002219002a00002a3000281800221815180115263111021914121907300900220400200400263000282400301c0002180736610b305109305111000510040515240115243113043118122d0104190c14090b1409070c11003660002400002200002430003024000e180002080014080936611b34611b3261140405111c011204011104011204310018290218291b16250112190712190100090c0009002608000e10002e4f00346000345c00121c00121800366800366400162400162000386f003a7000182c001828003c74001c00001a30003e7b001e3b001e37001802003260003058003050002c50002a50002a4c002a4800223800020000003000362c00202800182800162800022400142000122000361c00161c00101c001018003e14003008002808002408002208002008000008000c08002a10000c10001e0c 2 11)) = true ∧
    (iniOk 12 1 24 0xb840984079406940954094202930b5109510851084107410641054103410421009300410083204120413083375106510 ⟨true, false, 1, 5, 6, 7, 0, true, 2⟩ 6 && ckA 12 1024 1 4 9 16916 24 0xb840984079406940954094202930b5109510851084107410641054103410421009300410083204120413083375106510 [] (ini ⟨true, false, 1, 5, 6, 7, 0, true, 2⟩ 6) [] (.LM 61 0x260013140113040113160900262c0026280a284d13022d00260400282813160513182d14162900263000282c131c31142c2d002638002c2c131839131a3116042d002634001608132435131e351324290b02090b000900264800284c002a53002c54002444001e34001c3000022c000028002e5b00203f00203b002007002003000e46002c5000263c002434001a3000002c00182c002428001628001424001220001018000e14002e08002c08000008000c1000200c 0)) = true ∧
    (iniOk 13 1 26 0xca31ba31a9318a315a3194319421941109416540c510641054103510521005400430052004200410093204120413093375106510 ⟨true, false, 1, 5, 6, 8, 0, true, 2⟩ 6 && ckA 13 2176 1 4 10 16916 26 0xca31ba31a9318a315a3194319421941109416540c510641054103510521005400430052004200410093204120413093375106510 [] (ini ⟨true, false, 1, 5, 6, 8, 0, true, 2⟩ 6) [] (.L 98 0x10101d00202000201c10082110181d00203000201010163110123110102d101c21101c11002038002024101439101425002028001c280e10291004290e02210e0211011011000220001408080405021029010c21082209000238001c34001a24001424002220000218060e050d18250a182511162101181d0c121d00222c0018240010100b26450c0e250c161d080c1100262c00161c0010180002080b2a4d15284d0c1c0501003915182d1000290c1a290b0c1d0816190100090a0009001620001618002a5000182c00181c002c57002e58001a3000305c000038000034000028003263001e07001e0300284c002648002644002444002000000200002a30001c30001a2800142400142000121c00101c000e18003214002208002008000008000c10001e0c 7 16)) = true ∧
    (iniOk 13 1 26 0xc940a9408a406a40a540a4302a30c510a5109510651094108410741064105410341042100a300410093204120413093385107510 ⟨true, false, 1, 5, 6, 8, 0, true, 2⟩ 7 && ckA 13 2112 1 4 10 16916 26 0xc940a9408a406a40a540a4302a30c510a5109510651094108410741064105410341042100a300410093204120413093385107510 [] (ini ⟨true, false, 1, 5, 6, 8, 0, true, 2⟩ 7) [⟨true, false, 1, 4, 6, 8, 0, true, 2⟩] (.R 43 0x15283915223915282d1528290d02090f0009002a50002c54002e5b00305c00284c002238002034000230001e2800326300244700244300240700243f00143a001436001432000e4e003058002a4400003c002838000234001c34001a3000282c001e2c002828001628001424001220001018000e14003208003008000c1000240c 2 13 26 2 11 20 (.R 0 0x0 2 13 26 2 12 23 (.L 34 0x151e09151609002a3c002a2c15143d15002d002a00002a280a2c55150401151809002a30002c28150231161629002a04002c2c151805151a3116302d002a3400302c15203518042d002a4000002c001608151a41151c3500042d0b1e09002a38001e08001608 2 21)))) = true ∧
    (iniOk 14 1 50 0xa541db31cb31ba319b315b31b431a431b521b421a421b511a511d411c411a4115411351152110b410a410511da40ba40ba309b307b305b30b4302ba02b301ba0d5106510741054103510521005400b3004300420051004100a32041204130a3385107510 ⟨true, false, 1, 5, 6, 9, 0, true, 2⟩ 7 && ckA 14 4416 1 4 11 16916 50 0xa541db31cb31ba319b315b31b431a431b521b421a421b511a511d411c411a4115411351152110b410a410511da40ba40ba309b307b305b30b4302ba02b301ba0d5106510741054103510521005400b3004300420051004100a32041204130a3385107510 [] (ini ⟨true, false, 1, 5, 6, 9, 0, true, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩] (.R 345 0x21cb10b449d2944950b44952652890b5289075289271c4129023d29043d27122d22122d01122d10122d010c1d100c1d1702090f02090e200900023c001c3e005288005204002e04002038004424000224002024001e24001c24001624000218002018294495294e89173005061005290405221a41271841221841061041101a31221a25011a25101a250f1a250e1a250b1a25011a21101a210d1221101a1d294e0900521c00529c003004002404000234002034001e34004430003a30000224001a24001a2000021829589d10589d0b589d10169d0d4e890c4e890c4e75220405180405120405271839271835221a310d10250104250d18210104210104190b200900589c004400004440005838004e38004e34004434004e300018200024080002080020081016b129589d0e589d0d589d0c589d0b589d2c569d0e569d09569d31549d2c549d29449d0d449d0b44950d58890b58893154892c54892950890d50890950890d200522040522040122044110003d2c12392b12390f1c352810352c1a312708311d08310d1c2d260e2d250e2d0f1c252810250c0c210d181d1d08190708193154092c54091834091200090100091000090f0009090c09080c092750112846111d461127441100467800467400508c005088005020005010000e100056a000569c004c1c004a1c00201c00181c0018180018100058ac0058a8004430001a30005824001a20005ab3005cb400346000326000305c004e34001c34001c24002c62002c5e005eb8004c8c005088004c88004688004678004478004674002c54002a4c00444800240400240000624000004000203800203400202c004e2400442400441c004418000208004410003a100060bf00488f00428a00366b00220700220300224300144e005eb8005cb40062b00058ac0062a80058a80058a40056a00052a000629c00569c00549c00529c00509c00529800629400529400508c004c8c006288005488005088004e88004c88004a8800468800428000407c004678004478004e74004674004474003c74003e7000346000326000305c002c54003250003050002a4c004448003a4800284800240400240000020000024000004000623c00023c00003c00203c005838002038001e38005834000234002034001e34001c34005830004e30002430001c30001a3000622c00582c00522c004c2c004a2c001e2c001c2c001a2c005824005624005024004e24004424001a2400162400502000182000122000521c004c1c004a1c00441c001a1c00181c00161c004618004418003c18003a18001218001018000e18006014001414006208005408004e08004a08004408003c08003a08003608003408003208002408000208000008001208001008000c08005010004e10004810004610004410003a10001010000e10000c1000380c00220c 23 2 23 24 2 29 (.L 112 0x234479004678004478003c081e2409003c48123a79003c48003a481246751d1849230c491e0c491d0c4900464800243000241812448d232849230c49120c3112281900465000444800281814088d220249224a05141019141011004a04002820251e0525623d14302100623c00302031003d1812210062000030240044c525040525043d1804250f16090f12090b1209004400001e2c004a0800120831200122200131203d31043d0f022d0f0e2d0f021d25160909160900444800241800284b003250006240004440004a2c00022c00021c001e1c006208003208001608104ec50b4495234c89064475255205070405311641271641221641220e4125523d07043d01202d220e2d01042d01201d220e193158090b4c09264409074409193009005294004c8c004c88003050004e4000523c004e2c00442c00022c00202c00441c00021c00201c005808003008001e08 30 35))) = true ∧
    (iniOk 12 1 29 0xb931b8319831783158318431842184110841b84098307930593094302930b51095108410541034104210093004100833041204130832b830a830 ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩ 10 && ckA 12 576 1 4 9 16916 29 0xb931b8319831783158318431842184110841b84098307930593094302930b51095108410541034104210093004100833041204130832b830a830 [] (ini ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩ 10) [] (.L 53 0x1b24090036480024081b38491c00491200090038000000081c02010026090038040026080004711c04051b20491b18411b163113020900260000020000240200244400360800346e00204600346400203c001e3800182c003066001a3300142e000e3a00386c00305c002e58002c54002a5000260400004800244000203000362c001424001220001018003808000208000e08002814002614000c10001a0c 2 27)) = true ∧
    (iniOk 13 1 36 0xc931b931c831a8319831783158318431c4218421c411b41184110841c840b84098307930593094302930c510951065108410541034104210093004100833041204130832b830a830 ⟨false, false, 3, 8, 10, 12, 12, false, 3⟩ 10 && ckA 13 2624 1 4 9 16916 36 0xc931b931c831a8319831783158318431c4218421c411b41184110841c840b84098307930593094302930c510951065108410541034104210093004100833041204130832b830a830 [] (ini ⟨false, false, 3, 8, 10, 12, 12, false, 3⟩ 10) [⟨true, true, 1, 4, 10, 12, 0, false, 3⟩] (.R 85 0x1900090040000032001936012004010036000040081b100120260900404c00002000260808120120444d22004d0014251300090044000000280000082202012002011b04010a040100280900440400400400280800048922040520040520224d201a452016352044091b4209140209002800000200002602004480002648001424004208001408003e86003e8200224a003e7800224000203c001a2c00182800468b003a7a003263002a53001c37001c3300142e000e3e003a7000426c00386800366400345c002e5800280400004c00264400223400402c001424003620001220001018004608004408000208000e08002c14002a14003210000c10001c0c 2 25 0 2 24 0 (.L 6 0x203001004060003000200461180401003008 0 32))) = true ∧
    (iniOk 12 1 16 0xb840984079406940793078306930683059309430293009300832083375206520 ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6 && ckA 12 1024 1 4 9 16916 16 0xb840984079406940793078306930683059309430293009300832083375206520 [] (ini ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6) [] (.L 63 0xa00090014000014080a04010a1a09001a080d1009001008080009001a280010000d1029080401001a200010080d02210202210d18050118090018040c1205001204001004091a05081a05001a040d1c050d1605001c040016040018080e04050b04050c02090002080216290d12210c0e050b1c09010009001a2400181c001a33001c34001c2c00162400121c000e18000c14001e3b000816001a30001a2c001628001824001420001220000e0400020000080c001e08001c08000008 2 10)) = true ∧
    (iniOk 13 1 38 0xc940a9408a406a40a54065408a3089306a305a305930a43094305430a5202a302930c510a510851075109410641054101a3019303410421032100a3009300410093204120413093375206520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6 && ckA 13 2176 1 4 10 16916 38 0xc940a9408a406a40a54065408a3089306a305a305930a43094305430a5202a302930c510a510851075109410641054101a3019303410421032100a3009300410093204120413093375206520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩, ⟨true, false, 1, 5, 6, 8, 0, true, 2⟩] (.R 216 0x234005233e051c2e551b2e55233e3d1d4409004004003e04002e54003e48003e3c00440800040c03047d2348792004051f04051718551f044920044524043d20043d1f043d2202091202091102090f020902020d004878002e300040080002080f0491243e792134651b385d2238051c2c5501223d02223d181c3d1c2c351c2631172631132031171a3123142d2348290f16291c2c211b381d1c261d13201d1b34151934151c2c151a2c152348092248091f48091202091102092000090100091f380d1f340d012e0d002e4c002e34002e0c00385c00345c00385800345800384c00383400382000381400341400380c00340c00427000426800448400447000468b00488c00488800487c00264000223c00482c00482800482400162400340c004a9300387e00284f00284b002847001c4200488c00488800448400488000468000487c00467c004678003e78004474004470004270003e70003a7000386c004268003e6800386800366800386400366400346400385c00365c00345c004004003804002e04004000000200003858003458003654003254002e54002c5400384c002e4c00024800004800404400024400004400264000403c00303c00003c00223c003038001e38003834002e34002c34002a34002a30002030001a3000482c00462c00402c001e2c001c2c004828004628004028001e28001628004824003e24003c24001624001424003820002c20002a20001a2000182000361c00321c002a1c00201c00181c00101c001418004214003814003614003414003214002c14002a14001a14001814001014000e14004a08004808004608004408004008000208000008001608001408001208000c10003e0c00380c00340c002e0c00020c00280c00240c00040c 29 2 20 31 2 26 (.R 26 0x120009000048234801003e49004800003e48243e01233e012404012304011f0649003e09003e00003e0c24047d1f04011b385523023d1c2a311b381d1c2a1d093e091f040d004604003854003e08 2 18 26 2 17 23 (.L 160 0x21341d00421c00341c21381d1a361d1c321d00386400361c0036141c0e651c0a651b381d1b38151c0e1500381c1c101d0038201c18211c0e211b381d1c181d1b38151c18150038301c1a311b321d210a1d1a0a1d1c34151b341500383400421c00341c00321c0042140034141c36651c2a351c18351c2a311c2a21151a211c0e211c2a1d1b2a1d210a1d1a0a1d190a1d2132151b32151a32151c2a151b2a15151a150c1015002a34002a30002a20001820002a1c00181c002a14001814000e14002a33002a1f00325400321c003214003668003664003c6f00487824127900467800483c00463c00482409009124003d23003d00480000460009169124160123160100482c00462c24002d23002d243e251f042500386400346400306a00306600302c00002c003e2400002400120809160118402d00402d18142d1840291f042509160909140900406000463c00402c00302c00002c004028003028001608001408201c610a1c6124403d23403d201e390a1e39201e2d181e2d001e2d021e2d0f142d0f4029201e29021e290f000900403c00303c00003c00303800402c00402800488000468000406000400000404400004400483c00403c00003c001e2c001e28001e0820044500044524043d20043d00043d0f042d0f04290f2209002208 7 33)))) = true ∧
    (iniOk 13 1 27 0xc940a9408a406a40a5405a30a520a4202a30c510a510951085109410841074105410341042100a300410093204120413093385207520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7 && ckA 13 2112 1 4 10 16916 27 0xc940a9408a406a40a5405a30a520a4202a30c510a510951085109410841074105410341042100a300410093204120413093385207520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7) [] (.LM 80 0x16080b30090b000900302c00002c18182d00042d0b2c09003030002c2c183231181c2d161c2d003038002c38003230181839161639182c3119043116182d002c30001808161e310c0609002c3c002c0800040c16183d161a3116020902020d002c340002081626351620350c020901000901280d0c1e0d00280c002a50002c54002c4c002e5800305f003260002648002034001e30001c2c00182c00346700224300223f00223b00143600142e000e4a003058002c04002804000200002c40002634000230001c30001a30001424001220001018000e14003408003208003008000208000008000c1000220c001e0c 2)) = true ∧
    (iniOk 14 1 48 0xa431a421a4110a415ba0da40ba409b406b40b540754065409b309a306b305b305a30b430a4305430b52054202b302a30d510b510951085106510a410741054101b301a303510521005400b300a300430042004100a32041204130a3385207520 ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7 && ckA 14 4416 1 4 11 16916 48 0xa431a421a4110a415ba0da40ba409b406b40b540754065409b309a306b305b305a30b430a4305430b52054202b302a30d510b510951085106510a410741054101b301a303510521005400b300a300430042004100a32041204130a3385207520 [] (ini ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩, ⟨true, false, 1, 5, 6, 9, 0, true, 2⟩] (.R 264 0x2b184d060e4d131a31141a21131a21101a210b1a21131a1d0d101d214e09004654002834002634001a20001a1c004e0800040c03048d2b52892852892304552504510d0e212b0c210d181d27020915020914020902020d00528800181c005618004a080038080002082b528d2b5289294689263c751f406d2740052032611f40590d26512b045120323d1b1e390d202d2032291c20212b0c21290c21280c210c0c1d2b52192852192b18191f3c151d3c152032151e32152852092752092352091502091402092500091c0009010009130009080c092b521123400d233c0d01360d00365800363c00360c00406c003c6c004064003c6400405800403c004028001818004014003c1400400c003c0c004c80004c78001a30001a1c004e98004e8000203400202000509f0052a000529c00568c00528c00467000384c00264000263400263000262c005220005218005210003c0c0054a700408e002e5b002e57002e53002e4f005eb8005cb4005ab00056a40052a000529c004e98005294004a9000568c00528c00508c005088004a88004688004e84004e80004c8000468000428000407c004c78004678004078003e78004074003e74003c7400567000467000406c003e6c003c6c004004003604004a00003800000200003868004064003c64003e60003a60003660003260004058003e58003658000254000054004a5000025000005000384c00004c00284c002c48004a4400004400284400264400564000384000344000264000224000403c00363c00323c00303c003038002438001e38002834002634002034005630002630001a3000562c00382c00222c00202c001a2c004028003228003028001e28001c28003e24003a24003024002424001c24001424005e20005620005220005020001a2000162000181c00101c005618005218005018001018000e18004c14004014003e14003c14003a14003214003014001e14001c14001414001214005e08005808005608005408005208005008004e08004a08000208000008001008000c08005610005210004a10000e10000c1000041000460c00400c003c0c00360c00020c002e0c002a0c00040c 33 2 20 35 2 29 (.R 60 0x1f40612030391f40252030251500090040600000542b52012036611f36610046552b524d00520000366000465400524c2b46012946012b04012904011b1c6123065529464d23004d02004d14262d00460900460000363800282c00262c00460c29048d1c048d2304011c204d252845022845202c391b2c391624392f102d14102d13102d202c251f2c2516242523040d002c4800284400204a002046002640002240002820002620002020001620002618004608 2 21 29 2 19 20 (.R 0 0x0 2 21 29 2 20 26 (.L 247 0x263c25004c24003c242640251e3e25203a25004074003e24003e14201275200a751f40251f4015201215004024201425004028201c292012291f4025201c251f4015201c15004038201e391f3a25260a251e0a25203c151f3c1500403c004c24003c24003a24004c14003c14203e7520303d201c3d203039203029181e292012292030251f3025260a251e0a251d0a25263a151f3a151e3a152030151f3015181e150e141500303c003038003028001c28003024001c24003014001c1400121400303b003027003a60003a24003a14003e78003e7400447f005088281689005288004074003c7400387a0038760056a400442c0038102b26a522562d1c20111c161100568800487000564c00442c0056100038100020100016101c4a912b4a890b4a892516712b004d25562d1c56111056110b56112b4a110056940056002b52952b22952b22010056940052940056442b00952900952b52012b28450052000056502926012b16512b164500567000524c00564000562c0056100416ad2b52712b16712b164d29164d2b52412b16412b522d2b461100527000524000522c00502c0046102946712916712910712904712946412b16412916412910412904412b462d29462d28462d25222d29102d28102d29042d28042d1c46091046090b4609230c1100467000464000462c00222c00562000522000502000461800380800200800201023167104264123164123042d11042d2b46212946212846212310191c160910160923041100282c00462000160800461000261000041004048d2520710b04512b464d29464d04164d2522412304212304190b5e09041609001610005e2c00202c00344000386800384000382c00487000004c004a10004a93005294004a90004a88004a5000005000464c004a44000044005e2c004620004618001008000c080b04bd10048d0b048d23267125045100045123044d25044500044523104123102d2304212304191128091c26091126091026090b2609082609062609002808002608 9 38))))) = true ∧
    ckA 12 1088 1 4 9 16916 60 0xb931a931b831983179317831593158318431842195116511b411a411841154113511521108410511a940b8409840794069409540b830a83098307930593094307520652094202930b510a5109510851075106510941084107410641054101930351052100940093004300520042004100832083304120413 [] [] [⟨true, true, 1, 4, 10, 11, 0, false, 3⟩, ⟨true, false, 1, 4, 6, 7, 0, true, 2⟩, ⟨true, false, 1, 5, 6, 7, 0, true, 2⟩, ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩, ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩] (.R 496 0x2289002271002265050e61040e61232a41222a4115283d2d0a2d0d242505242504242500222122321d1c321d18321d18061d290819120819190e15190e11290c11202c0d16220d065209112c010f28012222011c2201192201082201002c44002a40002a3c00283c002200001e00001a46001a42001a3e002638002434001c34001a2400321c00281c001a1c005218005a14002414005210002410000e0c040a492d142d19161d14161d0d161d2d0a1d1216192914191816151216152d14151810150b0e15291411080a1107120d00322c00282c00242c005a2800522800161c00121c003214001614001014000c040b64b50a64b50a64a532142d050e25040e250a0c2122221d1c221d19221d18221d09221d0b0a1d2d02191914150b14150914150814150a0c0d060805082201000c0c00567000547000546400642c00642800221c002418001018001414003210000c10002200001e000b6ac90a6ac93566c90b6ab53566b53158ad3158a92256a91c56a9274a8d2e028d2e02892344752b44710a16650416652a0065234455233a55233a511d2a512222510b1c51233a4d1d2a4d22224d222249223245142a45132a45122a4518184522324113284112284122323d12263d22323914243913243922323518163519303119182d18182d3516293202291222250d22250a1a25041a251930211918210a16210416211c1a1d191a1d111a1d101a1d18101d11101d22081d0b1419181615080e152208150a0815224a110d14110b1411061411080e110602112f720d0a160d11100d224a09325a05234a05224a05234401233a011132010f320108220100121400121000120c00120400120000442400242400222400222000220c003254003244003230003224003220000c04003200003864003860003a54003844003824001418001410001404003a00003800006acc005474004474004470004464004454004444005a28001628004424001614004400006ed70070dc00588c00568800548800468800467400642c001c2c001a2c001a28001a1c00720c0042080070e600488f003e860074e00070d8006ed80062b8005cb4004e94004a9000588c004a8c004a88003e78002a50002a4c00284c002a4800284800264800243800243400242c005a1c005a14005a10004a10000e0c005a04004a040038000032000076eb0068da0060c6005ebb0058b6004c97003a7a002e5b002e57002e53002e4f002e4b0074e00070dc0070d8006ed8006acc0068cc0066c80072bc0062b80066b40064b4005cb40062b00060b00062ac0058ac0062a80058a80056a80064a4005aa40054a000629c004e94004a90005c8c00588c004e8c004a8c005c88005888005688005488004a88004688003e78005674005474004674004474005670005470004470003a70005464004464003864004460003860003260004058004654004454003a54003254004450003a50002a5000444c003a4c00364c002a4c00284c004448003448002a48002848002648004444003844003244003044002c44002a44002844002644002444003240002a4000284000264000244000323c002a3c00283c00263c00243c00203c003238002838002638002438002038001e38003834003234003034002434002234002034001e34001c34003230003030002230006a2c00302c00282c00242c001c2c001a2c00182c006a28006428001a28001628004424003824003224002424002224001a24001424003220003020002220001820001620001420001220005a1c00441c00301c00161c00121c00101c001618001418001018005a14004414001414001214001014000e14005a10005210004a10004410001210001010000e10000c10000a1000760c00720c00660c004a0c00440c00300c00220c00180c00160c00140c00120c00100c000e0c000c0c006608005208004e08004c08004a08004408004208006404005e04005c04005a04004a04004604004404000c04000a04000804000604005400005000004600004400003a00003800003200002e00002c00002a00002800002200001e00 3 32 12 3 33 12 (.R 181 0x2638001420003018005e0c005c0c00140c0006041344392e02250a30211844191814190a300d2f020d2e020d031805031205090805080805005c44004438003028005c20004418001210001010001804115ab9085ab92e02752e0265222439221a392224351816292d22212224192214190932110832110938050c32050c30050330051d0805190805004448005a4400302c004428003028003a10003210003804003004011a71011a650b1a610a1a61011a6123444d221a492d0e45184435183235221a29220c2911281d1d0e11190a11090a111c0c05190c0500464c00444c004434003834003234004428003a1c00281c004418003818003218003214001214003a102e0271231e4d221e4d221e49221a4923443d221e39221e35220e351c0e35190e35220829011a251d441d1c441d19441d14441d2208191c08191908191944151938150938151d44111c44111944111938110938111c080500443c005a2000441c004414003814004410003810001a04050e89040e8923284d23443d23283d22283d0124350124252d062122381d2d081d1c0e151c0e112d0c112d0e0d180805004650004450005a1c00381c005a180030100024080006080024040652b5040a71232051222051221e5122204d221e4d222049221a4923444122203d2220392220351c301d22201d2d161d1c3015180e15180e11180a11034209120c09120c05004440005a2c00301c00521800241800301400301000420c000c08 3 47 0 3 46 0 (.R 125 0x1e080f2a09222209002a08002208022a45154e09004e542762550062543100550062003132010062641954c50062a83138a93132a9313865276255313a553138010062740062701d56c51c56c527265527464d0062ac004e8c004e54004e4c3144ad3138ad3144a93132a927628d31447531447131446531265527265527624d31444d31440100628c0062882358c52258c5313aad313aa9315c8d315c752e4675312655315c4d2e464d315c012e46010062b0005c8c3144b13138ad3132a92e3a8d314475313a5531265531444d313a012e3a01311e01006288006274005c7400627000626400623c315c892e44753138752e3875315c712e4471315c652e4465311e552e444d311e4d2e1e4d315c3d2e443d005c88005c70005c640062002e22892e22712e2265315c01005c44005c002e10452e1001005c20005c002e12892e12712e12652e12452e1221120c0d2e1201005c24000c0c2226391b26392e06252e06212e022106300d06140d0a100d080605005c0c 2 15 23 2 14 20 (.R 4 0x221c091b1c09131c09001c08 2 19 23 2 18 20 (.R 3 0x1a2409032409002408 2 26 15 2 27 15 (.L 15 0x22060900440c00440822040d036609034a0922260900660c004a0c00260833040d25040d133609003608000608 2 34)))))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_2012 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 16916 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_2012.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE_k : Ru n d b true false (3) (e) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_2012.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_AC_k : Ru n d b true false (1) (4) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_AC1_k : Ru n d b true false (1) (5) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_AC_k.sub (show 6 ≤ 6 by omega) (show k + 1 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  have h_Rf_CE1 : Ru n d b false false (3) (e - 1) (e + 1) (n - 2) (2 * (3) + 1 + 2) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ k by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_C : Ru n d b false false (2) (5) (6) (e - 2) (2 * (4) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AC1_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AC1_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_2012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_AC_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AC1_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_A1C1_C.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))))))

private theorem ok_a1r2_2032 :
    (iniOk 12 1 23 0xb931a931983179315931a4319431a4219421293184115411193135115211094105110833041204130832b411a411 ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10 && ckA 12 64 1 4 9 18452 23 0xb931a931983179315931a4319431a4219421293184115411193135115211094105110833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10) [] (.L 51 0x101e29002028001e280a22410f1c29002228001c28110e290f0e290e0e290e001d00223c00203c001e00001c0000221c001e1c00001c00181c001c30001e38001e040f0405001e080f000900000811001d00020900141c001a2b00203800203400244000264b00284c002a5000001c001632002c54002240002200001e00000200001624001220001018002c08000208000e14000210000c0c 10 16)) = true ∧
    (iniOk 13 1 24 0xc931a931983179315931a4319431a42194212931c41184115411193135115211094105110833041204130832b411a411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10 && ckA 13 2112 1 4 9 18452 24 0xc931a931983179315931a4319431a42194212931c41184115411193135115211094105110833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10) [] (.L 53 0x1120290022280020280a2445101e29002428001e28120e29100e290f0e290f001d002440002240002000001e0000241c00201c00001c00181c001e3000203c00200410040500200810000900000812001d00020900141c001c2b00223c00223800264400284f002a50002c5400001c002e5b001a07001a03001632002444002400002000000200001624001220001018002e08000208000e14001a10000c0c 10 17)) = true ∧
    (iniOk 13 1 25 0xc931a931983179315931a4319431b421a42194212931a41184115411193135115211094105110833041204130832c411b411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11 && ckA 13 1088 1 4 9 18452 25 0xc931a931983179315931a4319431b421a42194212931a41184115411193135115211094105110833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11) [] (.L 55 0x1220290024280020280a2649101e29002628001e28130e29100e290f0e290f1a1d002640002440002034001e3400261c00201c001a1c00181c001e3000223f002204110405002208110009000008131a1d101a1d00020900141c001c2b00243c002438002848002a53002c54002e58001a1c00305f00003700163200264800203c002200000200002634002034001624001220001018003008000208000e14000210000c0c 10 18)) = true ∧
    (iniOk 14 1 26 0xd931a931983179315931a4319431b421a42194212931d411a41184115411193135115211094105110833041204130832c411b411 ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11 && ckA 14 5184 1 4 9 18452 26 0xd931a931983179315931a4319431b421a42194212931d411a41184115411193135115211094105110833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11) [] (.L 56 0x1322290026280022280a284d112029002828002028140e29110e29100e29101a1d00284400264400223400203400281c00221c001a1c00181c002030002443002404120405002408120009000008141a1d111a1d00020900141c001e2b00264000263c002a4c002c57002e5800305c001a1c003263001c07001c3700163200284c002240002400000200002834002234001624001220001018003208000208000e14001c10000c0c 10 19)) = true ∧
    (iniOk 12 1 12 0xb940a9409840794059309430293009300832083379306930 ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6 && ckA 12 1056 1 4 9 18452 12 0xb940a9409840794059309430293009300832083379306930 [] (ini ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6) [] (.L 17 0x80009001008000008080209000209001000001220000e02001424000e18000c1400162b00081600100400020000080c001608 2 8)) = true ∧
    (iniOk 13 1 13 0xca40ba40a9408a407a405a30a4302a300a30093209337a306a30 ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6 && ckA 13 2208 1 4 10 18452 13 0xca40ba40a9408a407a405a30a4302a300a30093209337a306a30 [] (ini ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6) [] (.L 18 0x80009001008000008080209000209001000001223001424000e02001628000e18000c1400182f00081600100400020000080c001808 2 8)) = true ∧
    (iniOk 12 1 29 0xb940a940984079406940954094302930b51095108510751065108410741064105410351052100930043004200410083204120413083375206520 ⟨true, false, 2, 5, 6, 7, 0, true, 2⟩ 6 && ckA 12 1024 1 4 9 18452 29 0xb940a940984079406940954094302930b51095108510751065108410741064105410351052100930043004200410083204120413083375206520 [] (ini ⟨true, false, 2, 5, 6, 7, 0, true, 2⟩ 6) [] (.LM 74 0x2e18172c19161419002c28160e29002c1c16101d002c20162e21002e20171821002e30172031002e40171841171a31002e34172235002e44171a45171c35002e38172439002e48171c49171e39002e3c17263d00263c002438001e38002234001c34002030001a300018200c16210016200b0e210b141d16041d16020900141c000208172c3d0a0c1d010009002e5800141800305c00162800326300346400182c003668002c5400203000386f00284f00284b002847002843001256002c04000200002e4c002c3c00101c000e18001214003808000e08000c1000280c 6)) = true ∧
    (iniOk 13 1 25 0xca31ba31a9318a315a31a4312a311a310a410a31c51065105410351052100430042004100210093204120413093375206520 ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 6 && ckA 13 2176 1 4 10 18452 25 0xca31ba31a9318a315a31a4312a311a310a410a31c51065105410351052100430042004100210093204120413093375206520 [] (ini ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 6) [] (.L 84 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e21060009002240001e0800244700243f00264800262000141c00141000284c001628001620002a53002c5400182c002e58001a3000121800305f001c3700244400203c00282c00282400262400242000122000101c000018003014002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 13 1 25 0xca31ba31a9318a315a31a4312a311a310a410a31c51065105410351052100430042004100210093204120413093385207520 ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 7 && ckA 13 2112 1 4 10 18452 25 0xca31ba31a9318a315a31a4312a311a310a410a31c51065105410351052100430042004100210093204120413093385207520 [] (ini ⟨true, false, 2, 5, 6, 8, 0, true, 2⟩ 7) [] (.L 84 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e21060009002240001e0800244700243f00264800262000141c00141000284c001628001620002a53002c5400182c002e58001a3000121800305f001c3700244400203c00282c00282400262400242000122000101c000018003014002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 14 1 25 0xdb31cb31ba319b315b31b4312b311b310b410b31d510651054103510521004300420041002100a32041204130a3385207520 ⟨true, false, 2, 5, 6, 9, 0, true, 2⟩ 7 && ckA 14 4416 1 4 11 18452 25 0xdb31cb31ba319b315b31b4312b311b310b410b31d510651054103510521004300420041002100a32041204130a3385207520 [] (ini ⟨true, false, 2, 5, 6, 9, 0, true, 2⟩ 7) [] (.L 84 0x13242500264800242413084912082500241012161100161004222d00222c0b284513101100284400121000101014104504102504222100242c00222008264512142d00264400242811124d12222900222800222411102d111029111025112021002020101e21001e2008263d00263c0f124d0f1221001e240f04250012080b1421090c09001420000c0812102d1108291412210a0e21060009002240001e0800244700243f00264800262000141c00141000284c001628001620002a53002c5400182c002e58001a3000121800305f001c3700244400203c00282c00282400262400242000122000101c000018003014002008002210000e10001c0c 9 19)) = true ∧
    (iniOk 12 1 16 0xb940a94098407940694098307930693059309430293009300832083375206520 ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6 && ckA 12 1024 1 4 9 18452 16 0xb940a94098407940694098307930693059309430293009300832083375206520 [] (ini ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩ 6) [] (.L 45 0xa00090014000014080a04010a1a09001a080d12090012080900090012000904010918090018080c10090010080800090010000804010816090016080b02090002080b0e0501000900182000161c00182f001a30001a24001c3400142400122000101c000e18000c14001e3b000816001a28001824001620000e0400020000080c001e08000008 2 10)) = true ∧
    (iniOk 13 1 16 0xca40ba40a9408a406a40a9308a306a305a30a4302a300a300932093375206520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6 && ckA 13 2176 1 4 10 18452 16 0xca40ba40a9408a406a40a9308a306a305a30a4302a300a300932093375206520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 6) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩] (.R 24 0x816090016080b02090002080b0e0501000900161c00182f001a30001a24001424000e26001c34000e18000c14001e3b000816001a28001620000e0400020000080c001e08000008 8 2 20 9 2 26 (.L 12 0xa00090014000014080a04010a1a09001a080d1209001208090009001200090401001208 2 10))) = true ∧
    (iniOk 13 1 16 0xca40ba40a9408a406a40a9308a306a305a30a4302a300a300932093385207520 ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7 && ckA 13 2112 1 4 10 18452 16 0xca40ba40a9408a406a40a9308a306a305a30a4302a300a300932093385207520 [] (ini ⟨false, false, 2, 5, 6, 8, 15, false, 2⟩ 7) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩] (.R 24 0x816090016080b02090002080b0e0501000900161c00182f001a30001a24001424000e26001c34000e18000c14001e3b000816001a28001620000e0400020000080c001e08000008 8 2 20 9 2 26 (.L 12 0xa00090014000014080a04010a1a09001a080d1209001208090009001200090401001208 2 10))) = true ∧
    (iniOk 14 1 16 0xdb40cb40ba409b406b40ba309b306b305b30b4302b300b300a320a3385207520 ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7 && ckA 14 4416 1 4 11 18452 16 0xdb40cb40ba409b406b40ba309b306b305b30b4302b300b300a320a3385207520 [] (ini ⟨false, false, 2, 5, 6, 9, 15, false, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩] (.R 24 0x816090016080b02090002080b0e0501000900161c00182f001a30001a24001424000e26001c34000e18000c14001e3b000816001a28001620000e0400020000080c001e08000008 8 2 20 9 2 29 (.L 12 0xa00090014000014080a04010a1a09001a080d1209001208090009001200090401001208 2 10))) = true ∧
    ckA 12 1088 1 4 9 18452 53 0xb931a931983179315931943194212931b51195116511b411a41184115411193135115211094109310511b940a940984079406940954094307520652094202930b51095108510751065109410841074105410193035105210094009300430042004100832083304120413 [] [] [⟨true, true, 1, 4, 10, 11, 0, false, 3⟩, ⟨true, false, 2, 5, 6, 7, 0, true, 2⟩, ⟨false, false, 2, 5, 6, 7, 15, false, 2⟩] (.R 584 0x4a3c00520c00500c00100400060428023d25023d28022125022128021d29020d28020d0310050f0805080805070805001e10001010000e102e1e692f0c692e1e592802592f0c45300c352e0e2d2e062d2e1e1d2e061d1a22190d2219110c150f2c11082c11072c11160805005c3c002218002c10005c0c030ab92f0c652f0c592e0a59300c4d300c492e0a3d300c391134191924191624190e2419113415160a110f0a11080a1105100d003444002618002418002c14001e140010142f0c692802651a1a451334191234191a1a191634150f34151632150f32150832151634110f34111632110f3211083211190805003434003418003414003214003410003210050c69040c691a24351a3219190c15190c110034480032182f0c69040a651a1c491a1a491a1c451a1a451a1c35192a191a1c19192a15150c15003438002a18002a142f1e692f1e6530205d2f1e592f0e55050c553018411a26392f0e2d052021042021301e1d2f1e1d1a2c19192c19152c19150619160c15160c110e26010d24011a1e01191e01161e01071e0100603c005e3c002638002434001e34001c34001c20001e00001c00001a0000183e00183a001836002030002e24002c18002618002418002218001818002214002014002010000c0c30205d301441040a411720291720251014252e0a1d1614191314191214191114190c1419151415111415101415150e150a0c15070a1106100d002c28002628002428002228002028001418001018002c14001414000e14243255232c2d050c21040c211a1e19191e19161e19151e19081e190a0a191612150a12150812150712150f0c150f0c11071e01004864004664004658006030001e18001214002c10001e00001c00001a00015cc11a04bd305eb91a04b92f60ad3044952b4c912b4c8d1a488d19488d305e892d4a891a0489273a692434652f0c650914590414592f0c592300592432552f06550a204d0a20491a1e49191e49161e490a20451a1e451a2c3d12263d11263d15163d04123d300c3d2f0c3d050c3d040c3d1a2c39112439300c391a2c35300c35300c31232c2d2e0a2d2f062d1616291516292d0a290f1825250225101e210e1e21091821041821162a1d131e1d16161d09141d04141d30061d2f061d1918191618190f18190e18190d1819150e190f0e191a08191514150b1415070c151a08150908150c12110a1211070c1129580d305e092d42092542092242010f2c010e2c010d2c01071e0100101400101000100c001004001000003420002020001e20001e1c001e10002c4c002c3c002c2c002c20002c1c002c00005c94005a94004a8800608400325800325400323c003220005c08004208005c04004200003200005a97005a87005eb8005eb4005e8800346400345800344c00343c003420005e14001210005e08005e040012040034000060bc0048680046680036680014240060180014140060040062c300386f0064c4003a70003a680018280018240018180066c80056a0003c7400264800264400244400203000202800580c000c0c004e08004e04004404003200002c000068cf0054b20054ae0052a3004c9e003e7b00284f00284b0028470028430066c80064c40060bc0060b8005eb8005eb4005cb40060ac005eac005cac0058a40056a0005698005498006094005c94005a94005694005690004c9000568c004c8c00488c006088005e88005c88005a88005688004a88006084005a84004a84004484004680004e74003c74003a70005e68005c68005068004e68004c68004868004668004468003a68003668004864004664003464004658003458003258005e54003454003254002c5400344c002c4c003448003248002c48002648003444003044002644002444002e4000264000244000224000343c00323c002c3c002a3c00263c00243c00223c00203c002c38002638002438002238001e38002c34002434002234001e34001c34006030003230002c30002030001e30001c30001a30005e2c00342c002c2c002a2c001e2c006028002a28002628002428002228002028001828001628005a24001e24001824001424003420003220002c20002020001e20001c2000182000122000601c005e1c00341c002c1c002a1c001e1c00161c00141c00121c00101c006018005e18003418002a18001418001018000e18005e14005c14005a14003414001214001014000e14000c14003410001010000e10000c10000a1000680c00600c005e0c002a0c00160c00100c000e0c000c0c006008005e08005c08005a08005608004e08004a08004408004208003e08003408006004005e04005c04005a04005804005204005004004e04004a04004404003404000a04000804000604000404004600004000003400003200002c00002800002600002400001e00001c00001a00000400 3 41 0 3 40 0 (.R 259 0x3008022261114e09004e44270245002204273445271a45273435115c09115c05004e68005c44271e692e0a45004e3c0022142e5e45055e45015e45270e3d115e09005e44004e1c2710692f34452f1a4527103d2f343527101d005e68004e202f32692f6035302435270421005e64006048001008271a692f2a65301c492e34452e1a452e3435084409005c68005e54006038004e340044202f2c692e2c692e04692f2c652f2c5527043d302639270035221c2127041d1a1c09081c09005e58005c5800604c004e3c004438001e08001c08000e08004e002f16592e16592e00592f1655300e4d27003d22003927041d0f00090e00090700092e0401270401220401005e2c005c2c00601c005c000044000004002f56592e565902563d2b2c3d2f562d2e562d2256210256212b2c2130561d02561d2b161d2e5a012e56012256010256012b2c0100565800562c005a001646ad0b46ad2d4a01251e0125100100568c004a3c004a20004a002b328d2b2c8d2f56652b32592f565525563d02563d2b323d2b2a2d2556212256210256212b322102561d2b2a1d2556012256010256012b32010056640056541948ad1548ad270469221a392234352234210f34090e340908340900569000446800565400562c00561c0034080022082b34912b32912b348d2b2c8d2f56692e56692256690256692b34652b34592b34550256452b34452b1a3d221a392256352b34352b342d2256212b34212b341d2256012b3401005668000e081a4cad022c3d022c1d005698004420002c08001e08001c080010082b34992b32912b2c8d0256592b3445021a3d221a39021a392256350256352256210256212b1a0100566800566400565800563c0056340056202b50692b50652834652b50592834592b1a452b1a3d2b50352834352b5021283421005068005064005058005600281e69281e65281e591134052b500100503c003404005000280e3d1a1e05280e0100501c001e0400500028106928106528105928103d28101d0f0e05281001005020004e1c000e0428062128061d28021d27021d1a10050f100507100507060500500c 2 24 23 2 23 20 (.R 0 0x0 24 2 15 23 2 15 (.LM 67 0x1404015a29014a29255c052d2e050a2e05005c94005a5c005a28004a28002e280014040a60952e2e950a605d2d5c5d304a5d2d12290a2e05006094005c5c005a24002e04302e952e5e5d014a5d30445d30045d2d4a25304209006088006084005e5c004a5c004a240060081760bd302e95302e89302e852f445d2e445d2d445d25445d254429222e29254425222e25302e0917440500605c00445c302e8522425d30025d00425c002e043004852f045d2e045d2d045d25045d22045d21045d302e09170405002e08 1)))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_2032 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 18452 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨ (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2032.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE_k : Ru n d b true false (3) (e) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_k : Ru n d b true false (2) (5) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_A1C1_C : Ru n d b false false (2) (5) (6) (e - 2) (2 * (4) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show k + 1 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_2032.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_A1C1_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_A1C1_C.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))))

private theorem ok_a1r2_2130 :
    (iniOk 12 1 28 0xb831b421b511a5116511541135115211051184202830b51085106510541018303510341052104210083005200420041204130832b411a411 ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10 && ckA 12 64 1 4 9 6180 28 0xb831b421b511a5116511541135115211051184202830b51085106510541018303510341052104210083005200420041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10) [] (.LM 354 0x1e240014240f0e250f0a250a0a250f08250f0e11001e1c001e14001414091c1d0f0c1d0a1c150f0c150e0c150f0c11001e1c001c1c001e18001c18001e140012100f081d0e081d0f04190f08190e08190f0415091c11001e08001e10001c10041e390f32090f321100323c001e100f36650f02650f00650f36050f34050f00050f36010f34090f361100363c00343c0f306d0f306900303c0f30011a1c3d181c3d0034380030381a2439182439002438121a39071a391222350e221d0d221d0022380022341112391112350022241a3249180e39111825003248002224001824001c1c001a1c00121c123665120065123661123601110c250c0c250e0c1d0d0c1d090c1d18041d110e190c0e19183609003660003648002218001818000e18000c08000a0812306d12006d0f006d1230691b32610f006106044506043106041d06320905320900366400344800304800004800003c00320800361012006d04006d1230691200691b0065020065123001001c49181a49001449001c3d00123900102900122100360900300900321100360000340000320000304800004800003800303400002800002400002000301c0030080f04610e04610d04611b02011a04011904010f04010e040109040118224900224918044500044518183d00183d18183918163900163918183518163518043118182d00182d00182900102900082118041d180009000411003604003030000030003408000008000a08003610000e100004100f046d04046d1b04051b30011930010b04011b224900044518183d00183d121e390018391118391116391812391116351812350e1e3118043100043111182d18122d121a290010290f1c250f16250e16250c16250a0a2509161d090c1d18041d04041d0e16190d12190b12190212150a1015190c150608151a02090002091800090e1a09091609090c09050809020211090c11070c11000e18000c08000c10003218001c18001218001214003024001624001a2c001a28001a08003660003460003260001e38001c34001c2c001c2400161c003208001608003210002e66002e6200203f00203b003664003464003460003260003604003404003204003400003200003000000200002e58002c54002a5000284c00364800364400244400363c00243c002438002238001e38003034002434002234001c34002230001e30001c30001a3000302c00222c001e2c001c2c001a2c00182c000028001c28001a28001828001628003024001e24001c24001a2400182400162400142400002000142000122000221c001e1c001c1c001a1c00181c00161c00121c003218001a18001618001218000e18003214001414001214001014000c14003608000208000008002208001e08001c08001a08001808001608001208000e08000c08000a08003610003410003210000210000010001210001010000c10000a1000041000260c00200c 9)) = true ∧
    (iniOk 13 1 27 0xc83198317931783159315831a43194318431c421b421a4218421293184115411193135115211094105110833041204130832b411a411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10 && ckA 13 2112 1 4 9 6180 27 0xc83198317931783159315831a43194318431c421b421a4218421293184115411193135115211094105110833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10) [] (.L 47 0x142635002834002634140035130035001a00131e010d0e0100283c00263c001e0000001c0020001004010020080000080d141d10020900020900181c001c3000141c001a2b002438002634002c4c002a4800305b002e5700326000325c00346700224300163200284c002004002800000200001a28001624001220001018003408000208000e14002210000c0c 13 20)) = true ∧
    (iniOk 13 1 27 0xc83198317931783159315831a43194318431c421a42184212931a41184115411193135115211094105110833041204130832c411b411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11 && ckA 13 1088 1 4 9 6180 27 0xc83198317931783159315831a43194318431c421a42184212931a41184115411193135115211094105110833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11) [] (.L 47 0x142639002838002638141a39131a39001c341320350e0e35002840002640002034001a1c0000370022001104010022080000080e141d11020900020900181c001e3000141c001c2b00243c002638002c4c002a4800305b002e5700326000325c00346700163200284c002204000200002834001c28001624001220001018003408000208000e14002210000c0c 14 20)) = true ∧
    (iniOk 14 1 28 0xd83198317931783159315831a43194318431d421c421a42184212931a41184115411193135115211094105110833041204130832c411b411 ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11 && ckA 14 5184 1 4 9 6180 28 0xd83198317931783159315831a43194318431d421c421a42184212931a41184115411193135115211094105110833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11) [] (.L 48 0x152839002a38002838151a39141a39001c341420350e0e35002a40002840002034001a1c0000370022001104010022080000080e141d11020900020900181c001e3000141c001c2b00263c002838002e50002c4c00325f00305b00346400346000366b002447001632002a50002204000200002a34001c28001624001220001018003608000208000e14002410000c0c 14 21)) = true ∧
    (iniOk 12 1 18 0xb831983179317831b4219421842174218411541135115211051104120413083274116411 ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6 && ckA 12 1024 1 4 9 6180 18 0xb831983179317831b4219421842174218411541135115211051104120413083274116411 [] (ini ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6) [] (.LM 51 0x1c080e0209001c040e1e050f1205001e240f1625001e2c0f022d001e040f1405001e280f0029001e000f02010f0401001e040000080f20050014090020040014080f18250e16051004050a020900203c001824001604001400002243001a33001a2f001a2b001e38001e30001c2c00162400140400120400020000002000101c000e18000c14002208002008001e08000208001a10000a0c 2)) = true ∧
    (iniOk 13 1 38 0xc4217421542135215411351152110511ca40ba40a9408a406a40a54095405a3059309430a52094202930c510a510c41094105410193034104210094009300420093304120413093274116411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6 && ckA 13 2176 1 4 10 6180 38 0xc4217421542135215411351152110511ca40ba40a9408a406a40a54095405a3059309430a52094202930c510a510c41094105410193034104210094009300420093304120413093274116411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6) [] (.L 130 0x162845002c50002844163051143045003050002848002434001a20001008084809004820080091000e2100001c08409107420100402000421c074085200e2100401c201e1d00403c20163d00402c20262d00404c20224d004044113e811f164520161d00402c003e2c0b3e810b447d00442c22222d004444224845004844242445004848242e49002e4817304900304818224900485c003044242a5d241a49182645162645241c35004854002644004838004808150091154091244689244681112c810032551316452404391f262d131e2d0f1a2d00041d240209001e1c00263c00262c002c4c002c4400305800304c00326000325400346700448000447c00366800468800480000468000386c001e34001c08004a93004a8f003a7300203f00183a00183600488c00480400008400428000407c003e7800006400305c004058004054002e54002a50003e4c002844002444002434001c3400222c001a2c00182800142400161c00101c001218000008000e08003a14004a10000c10003c0c00200c001c0c 17 22)) = true ∧
    (iniOk 13 1 18 0xc931a9318a318931c421a421942184219411541135115211051104120413093284117411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7 && ckA 13 2112 1 4 10 6180 18 0xc931a9318a318931c421a421942184219411541135115211051104120413093284117411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7) [] (.LM 52 0x1c080e0209001c040e1e050f1205001e240f1625001e2c0f022d001e040f1405001e280f0029001e000f02010f0401001e040000080f20050014090020040014080f18250e16051004050a020900203c001824001604001400000200002243001a33001a2f001a2b001026001002001e38001e30001c2c00162400140400120400101c000e18000c14002208002008001e08000208001a10000a0c 2)) = true ∧
    (iniOk 14 1 37 0xd4218421542135215411351152110511db40cb40ba409b406b40b5405b30b430a430b520b420a4202a30d510b510a41054101a30341042100a400a3004200a33041204130a3284117411 ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7 && ckA 14 4416 1 4 11 6180 37 0xd4218421542135215411351152110511db40cb40ba409b406b40b5405b30b430a430b520b420a4202a30d510b510a41054101a30341042100a400a3004200a33041204130a3284117411 [] (ini ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7) [] (.L 119 0x162841002c50002840162e51142e41002e50002844002234001a2000100808460900462008008d000e2100001c083e8d074001003e2000401c073e811f0e21003e1c1f1c1d003e381f1639003e2c1f262d003e4c1f204d003e40103c7d1e16411f161d003e2c003c2c0b3c7d0b427900422c21202d004240104485004440102a89004454154289212455004248212e49002e48172249002e44172045002e40172641162641002640004608153e89173e85123c8523447d102a7d1316411e262d131c2d0e1a2d00041d230209001c1c00263800262c002c4c002a40002e58002e54002e4c003e5c00305c00326300427c00427800346400448400460000447c003668001c3400488f00488b00400200386f001e3b00183600468800460400008000407c003e78003c74003e54003c4c003c48002a4800244400224000202c001a2c00182800142400161c00101c001218000008000e08003814004810000c10003a0c001e0c 16 22)) = true ∧
    ckA 12 1088 1 4 9 6180 56 0xb8319831793159319431b421a4219421642154213521b5116511b411a411841174116411541135115211094108410511b940a940984079406940954094309520942084202830b51095106510941084105410183035103410921052104210094009300830052004200832083304120413 [] [] [⟨true, true, 1, 4, 10, 11, 0, false, 3⟩, ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩] (.R 536 0x265e0d255c0d245c0d005e0c005c0c0348bd0348b9031091004820240e2100481c07409120161d00402c0b468100462c0b5a8d005a2c0b48b50b46b50b488d0b488100482c0050180b5cb5064aa10b5c91005c2c004a180648952e222d2d222d24222d23222d20222d005c44005a440048440046440040440050380048200048181148b91140b91140b50e4aa113489511409108409111408d232e45202e45242645242045242641202e2124261d240c1d24261900465c00405c00484c004840004a381348950e489517488d174881241c4d241c4100485c00483806469506409506469106409124305d23225d24303924302d23222d0048600046440046180040180e40951840911040910e4091242a61201c612326452320452326412d222d232619201c1900485400464c005a44004640004040004038004a180048180046181346950e46950646951546911346911046910e46911046810e4681231c55231c4d2d26452d20452d2641241c41231c41241c19231c19005a4c005a40004640004a380048380046380e46950e4691105a8d0e5a8d2d1c4d2d1c41005a40005a382d1c412d2a39005a54155cb5005c541532b9005c64195ab90e2eb52d2e65005a5c2d345d24345d00345c1a2c5d31020d0034580006041a2a590e0c05030c05003454000c040700811a3055243445182a3930021906080500305400344400462c00302c00401c00261c000c10000e00195cb52d2c552d1c55231c55181c551a20452d303923303923302d181c2d200c1d130c1d000c1d202619061a11062601005e90005c64005a58005c54003440003038002618001a101948b91548b90b5cb51a48b51648b51a46b51846b51746b51646b50e46b51600b51340952f5c912e5a912f4a911846911532911a488d0e2e8d2550892750852546811700811100811000810e00810b00810600810e2e6120225d24345900205906224d05224d25004d24004d23004d050c452434411a2c412026411a2641202639182639202039132039002039101e31280431182e2d20222d121a290c082928042513221d132019121a150d1415061a110d14110d12110c12110602112a580d3144092844090c12092144050e1a050d12050c12050a0a05060a052440012340011026011722010b22010622011620010e200100100c00222000221c002218004e84002e44002e38002e2c00420800628800508800508400325c003254005030005024000c14005008000a040060a000346400346000345c00345800344c0034440024140014140014100066c0004880004680005a6800486800466800366800486000466000484c00464c001a28001a2400480000460000386f0068cc005a90005a8c003a70005a60005a54001e34001e30006ad3006cd4005eb8005cb40060a000589c00509c005e94005c90006288005088004e84003c7400264800404400404000264000224000243c002434005c2c001a1800181800580c006208005008001208005804004404002c00002200002000006edb0064c70064c30064bf0064bb0056b2004aa2004a9e003e7b00284f00284b001e46001e42006cd40068cc0066c0005eb8005cb40058a80062a40060a000589c00509c005e98005e94005c94005694005094004e94004c94005c90005a90004a90005a8c004a8c00488c006288006088005088005084004e84004484005c80005a80004a80004880004680003c74003a70005a68004868004668003668005a64004864003464005a6000486000466000406000346000465c00405c00345c00325c00305c004658002e58004654003054002c54005a4c004a4c00484c00464c00404c00344c00304c002648004044003444002e44002644004040002c4000264000224000243c00203c004038002a38002638002038002434001e34001c34005030001e30001a30005c2c005a2c00402c00302c002e2c00222c001c2c001e28001a28001828005024001a24001824002e2000222000261c00221c00161c00101c002018001c18001a18001818000e18001a14001414000c14001810001410001210000c10006e0c001c0c00100c000e0c000c0c006208005008004408004208003e08001808001208006404006204006004005804005404005004004e04004404004204001804001404001204000a04000804000604005a00004a00004800004600004000002e00002c00002800002600002200002000001c00001600 38 3 0 39 3 0 (.R 54 0x29620d00620c31040d00060803500900500c00060828420d03420900420c21020d004204214405220c05004418064a89252619004a4c13509528204d005040066089014e8528184127580500589c0050400050300060180650c10c0ca12c069d280c4d281c41280c39281231280225280c05005018004e0c1342a10642a1250619284a0d274a0d00424c004218004a0c210c4d210619214e0d25480d004e0c00480c 41 3 0 42 3 0 (.L 37 0x121e05002404001e040f18051214050f14050c1405120a05002414001804001404122615130215120215131c05121a050f1a050c1a050a1a05002614002604002404001e04001c04001a04011c4d011a49011a3d011c35131c150e02150e54050054380054042a06392a060500540c 1 18))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_2130 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 6180 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨ (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2130.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2130.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2130.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2130.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mt_AC_0 : Ru n d b true true (1) (4) (6) (e - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2130.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2130.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2130.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2130.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_2130.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mt_AC_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r2_2132 :
    (iniOk 12 1 28 0xb521b421542135213421b511a5116511541135113411521104310511b510a510b410a41094105410341042100420041204130832b411a411 ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10 && ckA 12 64 1 4 9 18468 28 0xb521b421542135213421b511a5116511541135113411521104310511b510a510b410a41094105410341042100420041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 11, 0, false, 3⟩ 10) [] (.LM 116 0x2a34153435151435003434002a281a2c35151829002c34002a300d0059161635151a31002a34000034002c2c15363500363516062d16360d00363400360c1b06351b1c0d0036381b20391b080d00364000080c1b3041041e0d003660001e101b04611b2a010f1c11003608003610003654001c101b00550e20110036000020101b34011b2c011b3441103011180411003400002c000034400030081a04011604011a04411800091000091000110004110034080000080c045518260118324d1a02090002091500090c1209020211001e0c00223c002038002e4400304000326000325c003454001a28001824002c0800160c00346700285a00285600102e00102a001026003668003658003458003404002a0000020000324c00284c00004c002648000040002440002038001e38001a30001a2c00182800101c000e18000c14000208000008001208003410000210000a10000410001c0c001a0c 13)) = true ∧
    (iniOk 13 1 25 0xc931a931983179315931a4319431c421b421a4219421293184115411193135115211094105110833041204130832b411a411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10 && ckA 13 2112 1 4 9 18468 25 0xc931a931983179315931a4319431c421b421a4219421293184115411193135115211094105110833041204130832b411a411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 10) [] (.LM 52 0x1e280f24290f1c29002428001c280a26490e0e290e001d00262800263c00243c001e00001c0000001c002000100401002008000008130e290f0e29131e1d100209000209001e1c00181c001c3000141c001a2b002438002434002848002a53002c54002e5800305f00224300223f00223b00163200264800263c001e38002004000200001624001220001018003008000208000e14002210000c0c 10)) = true ∧
    (iniOk 13 1 25 0xc931a931983179315931a4319431c421a42194212931a41184115411193135115211094105110833041204130832c411b411 ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11 && ckA 13 1088 1 4 9 18468 25 0xc931a931983179315931a4319431c421a42194212931a41184115411193135115211094105110833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 12, 0, false, 3⟩ 11) [] (.LM 52 0x2028102429101e29002428001e280a26490f0e290f1a1d002628002640002440002034001e34001a1c000037002200110401002208000008130e29100e2913201d11020900020900201c00181c001e3000141c001c2b00243c002438002848002a53002c54002e5800305f00224300223f00163200264800264000203c002204000200001624001220001018003008000208000e14002210000c0c 10)) = true ∧
    (iniOk 14 1 26 0xd931a931983179315931a4319431d421c421a42194212931a41184115411193135115211094105110833041204130832c411b411 ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11 && ckA 14 5184 1 4 9 18468 26 0xd931a931983179315931a4319431d421c421a42194212931a41184115411193135115211094105110833041204130832c411b411 [] (ini ⟨true, true, 1, 4, 10, 13, 0, false, 3⟩ 11) [] (.LM 53 0x2028102629101e29002628001e280a284d0f0e290f1a1d002828002840002640002034001e34001a1c000037002200110401002208000008140e29100e2914201d11020900020900201c00181c001e3000141c001c2b00263c002638002a4c002c57002e5800305c00326300244700244300243f00163200284c00284000203c002204000200001624001220001018003208000208000e14002410000c0c 10)) = true ∧
    (iniOk 12 1 28 0xb421742164215421351152110511b940a9409840794069409540693059309430942029309410193009400930083304120413083274116411 ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6 && ckA 12 1024 1 4 9 18468 28 0xb421742164215421351152110511b940a9409840794069409540693059309430942029309410193009400930083304120413083274116411 [] (ini ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩ 6) [] (.LM 96 0x2e1c17341d170c1d00341c002e181a0c1d1734190034181702191a12190112190034240002241a062501062500340c00020c0304690304051a102501102501342102160d0034200016081a16210b340900342c1a1e2d00343c1a183d1a1a310034340b30691a203500344000302c1a1a411a1c3518142d0034380030280e32691818291a041d0032380030300034080e2e650c2e611a305d19305d171a391a0209000e0800121c00121800162400162000160c00182c001828001e30001e2c00203c00203400224300244400326000305c00264800366b00366700366300284f00346400346000340400025c002e58002c54002e34001c34002e30001a30001828001628001420001220001018000e18000c08002814003610002a0c00120c 7)) = true ∧
    (iniOk 13 1 26 0xc421742154215411351152110511ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093274116411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6 && ckA 13 2176 1 4 10 18468 26 0xc421742154215411351152110511ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093274116411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 6) [] (.LM 81 0x2a1c15301d150c1d00301c002a18180c1d15301900301815021918121901121900302400022418062501062500300c00020c03046103040518102501102501302102160d0030200016081816210b300900302c0b2e61002e2c17142d002e280b006117182918041d002e3000002c0030080c2a5d182e5500102d000421180209000e0800121c00121800162400162000160c00182c001828001a30001c34001e3b00203c003000002e5400224000326300325f00244700305c003004000058000254002c54002a5000284c002a30001628001420001220001018000e18000008001008000c0800241400321000260c00120c 7)) = true ∧
    (iniOk 13 1 26 0xc421842154215411351152110511ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093284117411 ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7 && ckA 13 2112 1 4 10 18468 26 0xc421842154215411351152110511ca40ba40a9408a406a40a540a430a4202a30a4101a300a400a30093304120413093284117411 [] (ini ⟨true, true, 1, 4, 6, 8, 0, false, 3⟩ 7) [] (.LM 81 0x2a1c15301d150c1d00301c002a18180c1d15301900301815021918121901121900302400022418062501062500300c00020c03046103040518102501102501302102160d0030200016081816210b300900302c0b2e61002e2c17142d002e280b006117182918041d002e3000002c0030080c2a5d182e5500102d000421180209000e0800121c00121800162400162000160c00182c001828001a30001c34001e3b00203c003000002e5400224000326300325f002c0200244700305c003004000254002c54002a5000284c002a30001628001420001220001018000e18000008001008000c0800241400321000260c00120c 7)) = true ∧
    (iniOk 14 1 26 0xd421842154215411351152110511db40cb40ba409b406b40b540b430b4202b30b4101b300b400b300a33041204130a3284117411 ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7 && ckA 14 4416 1 4 11 18468 26 0xd421842154215411351152110511db40cb40ba409b406b40b540b430b4202b30b4101b300b400b300a33041204130a3284117411 [] (ini ⟨true, true, 1, 4, 6, 9, 0, false, 3⟩ 7) [] (.LM 81 0x2a1c15301d150c1d00301c002a18180c1d15301900301815021918121901121900302400022418062501062500300c00020c03046103040518102501102501302102160d0030200016081816210b300900302c0b2e61002e2c17142d002e280b006117182918041d002e3000002c0030080c2a5d182e5500102d000421180209000e0800121c00121800162400162000160c00182c001828001a30001c34001e3b00203c003000002e5400224000326300325f002c0200244700305c003004000254002c54002a5000284c002a30001628001420001220001018000e18000008001008000c0800241400321000260c00120c 7)) = true ∧
    ckA 12 1088 1 4 9 18468 42 0xb421a4219421842164215421b511951185116511b411a411741164115411351152110511b940a9409840794069409540943094202930b51065109410541019303410421009400930042004100832083304120413 [] [] [⟨true, true, 1, 4, 10, 11, 0, false, 3⟩, ⟨true, true, 1, 4, 6, 7, 0, false, 3⟩] (.R 348 0x3e0c1f200d003e401f4641004640230241102405002404122205122005002204002004111e05101405001e040014041f08411218051118051018050f18050a1805002010001804100a110c0c05002014002010000c04040a41280229280219101415120e05110e05100e050f0e050c0e050a0e05060e050f06050a060506060500141400500c000e04000604271849271841270c2928021d2718191018150a181528020d030e05070a05004e30003828004e18001814000e140a4a712802412802312702312802292802192702190718151010150c10150a10150618051010050c10050a1005004a280034280020200018200014200a48692802452520291024210c24211022210c22210a22210f2205111005004a4000482800242000222010489d0a489d0a48991048950a4895081249242029122225111221004840002224081245251e41241e41111e25004a3c00483c001e2410329510329125223d24223d1a223d1a00311920291220251120250f2025101221004a68004a44004844003444003244004a4000324000483c0020240018001134951034950f34951134910f34912642892548690c48690748692536692236691c36692536652236651234651134651a24451a24412400411a00411900411a223d1220310f1431081231240e312400311a0031192029111e291116251016250c16251014250f14251210250c12210a12210f0c1d0a0c1d1f460d10140d0c2001101801000e14000e0c000e0400481c00241c00181c00181800181400203000202800202000201c00200c00200000484000224000223c00223000222800221c00244400244000243000241c00344800324800264800284f002a50001624004e90004c90004a90005088004e84004484004c74004a6c004868003a54002c54004e48004844004840001a2c00460c0046040020000018000052a300529f00529b00529700529300408e00408a004086003676002e5b001c37001632004e90004c90004a90005088004e88004c88004e84004c8400448400467c005078004c74004a70004a6c00446c00426c00406c00386c004868004468003868003668004864004464003664003464003260004254003a54002c54002a50005048004e4800364800344800324800264800344400324400244400324000244000224000243c00223c00203c002430002230002030001e3000222c00202c001a2c00182c002a28002428002228002028001e28001828002424001e2400182400162400142400242000182000142000122000241c00221c00201c001e1c00181c00141c002418001e18001818001418000e18001014000e14003e10000a1000240c00200c001e0c00140c000e0c000c0c002e08005204005004004e04004604003e04002404001004000a04000804000604004800003400003200003000002000001c00001800 3 31 0 3 30 0 (.R 114 0x3a0c1d140d003a281d4c291d2a291d4c0d004c28002a28004c0c264229154229260c2926062926421926061926420d00422800421800420c21242921241921240d00424812368500426c21246d004248214e49004e48272049004e40004228004218004c0c00420c27144121062921061926440d21440d004e2800440c27444127442922140d0044400044281032890a3289004464222265222065222241221e29221e0d00444400443c1134890f348900446800443c00442800440c22246922226922246522206527444922244522244122243d22242922240d00444812368900446c22246d222269222065004448004444004440225049225045282445225041282441005048005044282049282045005040281441005028281849281845281841281829005030280c31005018280e49280e45280e41280e31280c29280e1900501c28061d00500c280629280619283c0d003c0c 3 29 0 3 28 0 (.L 19 0x2434190048180034182434191a18190034300034181a14311a0e1900342800341c1a38291a061d1a4a0d003828004a0c1c062925380d00380c 6 36))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_2132 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 18468 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = e + 1 ∧ k + 1 = n - 2) ∨ (k = e + 1 ∧ k + 1 < n - 2) ∨ (e + 1 < k ∧ k + 1 = n - 2) ∨ (e + 1 < k ∧ k + 1 < n - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2132.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2132.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2132.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2132.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mt_AC_0 : Ru n d b true true (1) (4) (6) (e - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_2132.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2132.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2132.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_2132.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_2132.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mt_AC_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r2_3012 :
    (iniOk 10 1 10 0x8421542135215211052104120413063294118411 ⟨true, true, 1, 4, 8, 9, 0, false, 3⟩ 8 && ckA 10 160 1 4 7 16920 10 0x8421542135215211052104120413063294118411 [] (ini ⟨true, true, 1, 4, 8, 9, 0, false, 3⟩ 8) [] (.L 15 0x9000900120800000809020900020900120400102600101c001200000200000e18000c14000208000210000a0c 2 9)) = true ∧
    (iniOk 11 1 11 0x842154213521a4115211052104120413063294118411 ⟨true, true, 1, 4, 8, 10, 0, false, 3⟩ 8 && ckA 11 672 1 4 7 16920 11 0x842154213521a4115211052104120413063294118411 [] (ini ⟨true, true, 1, 4, 8, 10, 0, false, 3⟩ 8) [] (.L 16 0xa00090014080000080a020900020900140400122a000e07001220001400000200001018000c14000208000e10000a0c 2 10)) = true ∧
    (iniOk 12 1 11 0xb8409840794059309430293009300832083379306930 ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6 && ckA 12 1056 1 4 9 16920 11 0xb8409840794059309430293009300832083379306930 [] (ini ⟨true, false, 3, 9, 6, 7, 0, true, 2⟩ 6) [] (.L 16 0x80009001008000008080209000209001000000e02001220000e18000c1400142700081600100400020000080c001408 2 8)) = true ∧
    (iniOk 13 1 12 0xc940a9408a407a405a30a4302a300a30093209337a306a30 ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6 && ckA 13 2208 1 4 10 16920 12 0xc940a9408a407a405a30a4302a300a30093209337a306a30 [] (ini ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩ 6) [] (.L 17 0x80009001008000008080209000209001000001223000e02001424000e18000c1400162b00081600100400020000080c001608 2 8)) = true ∧
    (iniOk 12 1 29 0xb931b8319831783158318431842184110841b8409830793059309430b520952029308410541034104210093004100833041204130832b830a830 ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩ 10 && ckA 12 576 1 4 9 16920 29 0xb931b8319831783158318431842184110841b8409830793059309430b520952029308410541034104210093004100833041204130832b830a830 [] (ini ⟨false, false, 3, 8, 10, 11, 12, false, 3⟩ 10) [] (.L 51 0x1b24090036480024081b38491c00491200090038000000081c020100260900380400260800047112166d1c0405121a2d13020900260000020000240200244400360800346e00204600346400203c001e30001a2c003066001c3700142e000e3200386c00305c002e58002c54002a5000260400004800243400362c001424001220001018003808000208000e08002814002614000c10001c0c 2 27)) = true ∧
    (iniOk 13 1 37 0xc931b931c831b83198317831583184318421c411b41184110841c840b8409830793059309430c520952065205420293084105410341042100930043004100833041204130832b830a830 ⟨false, false, 3, 8, 10, 12, 12, false, 3⟩ 10 && ckA 13 2624 1 4 9 16920 37 0xc931b931c831b83198317831583184318421c411b41184110841c840b8409830793059309430c520952065205420293084105410341042100930043004100833041204130832b830a830 [] (ini ⟨false, false, 3, 8, 10, 12, 12, false, 3⟩ 10) [⟨true, true, 1, 4, 10, 12, 0, false, 3⟩] (.R 84 0x42000036082104011b0809020011000c11000018004208000e19212a0900425400001c002a08214655230055001c1d150009004600000038000008004685230201001a39000435002c1d002c09004604002c1c002c0800048d1518850704592304051520310e141d1b4409160209002c00000200002a02002a50001c34001c2800440800408a00265200407c002648001e3800243400203000488f003c7e002e5b00224300223f001632001036004684003c74003a7000446c003864003260002c04000054002a4000423000162800142400141c001218000e18004808004608000208001a08001008000e08003014002e14003610000c1000220c 2 27 0 2 26 0 (.L 6 0x2134010042680034002104691a0401003408 0 33))) = true ∧
    (iniOk 12 1 37 0xb931a9319831683158318431842184110841b8409840794069409540b830a8309830793059309430b520a520952029309410641054103410421009300410083204120413083379316931 ⟨true, true, 3, 9, 6, 7, 36, false, 2⟩ 6 && ckA 12 1024 1 4 9 16920 37 0xb931a9319831683158318431842184110841b8409840794069409540b830a8309830793059309430b520a520952029309410641054103410421009300410083204120413083379316931 [] (ini ⟨true, true, 3, 9, 6, 7, 36, false, 2⟩ 6) [⟨false, false, 3, 8, 10, 11, 12, false, 3⟩] (.R 64 0x19040101044d182439151e150f1815210209050209133409002234000284002e44002e38002c0800285a00440400326000325c00305c00344c00284c00304800326300244e004688003464002444002234001e3000488f00366b00203f00203b001432000e3600008400428000407c003e78003c74003a7000324c002a3c00243800223800002c001628000024001424001220001018004814000214001a14001814000e14000208000008003e08003808003608003408003208000c1000200c 5 21 12 5 22 12 (.LM 61 0x16240b04250016080b020900022c01262d00262c13322d00322c192e2d002e2c0b3e5d003e5c1f405d00405c0b006520305d00006400406000024c003065004261204261011c4d0042600002382104610104390e3009002638003008130439181c09001c080e2e09002e08172209002208111c090e1209001c240e2e25002e24172225002224110425002208111a09003e2c001a080012080b047d0b00090900090d0a09000008000a08014209004209052c09004208 9))) = true ∧
    (iniOk 13 1 39 0xca31ba31a9318a31693159319431942194110941c940a9408a406a40a540c930b930a9308a306a305a30a430c520b520a5202a30a41064105410341042100a30041009320412041309337a316a31 ⟨true, true, 3, 10, 6, 8, 39, false, 2⟩ 6 && ckA 13 2176 1 4 10 16920 39 0xca31ba31a9318a31693159319431942194110941c940a9408a406a40a540c930b930a9308a306a305a30a430c520b520a5202a30a41064105410341042100a30041009320412041309337a316a31 [] (ini ⟨true, true, 3, 10, 6, 8, 39, false, 2⟩ 6) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩, ⟨false, false, 3, 9, 11, 12, 12, false, 3⟩] (.R 61 0x1046d00046d192439161e150f1815220209050209143609002234000288003044003038002e08004607002a5e00488c003260003650002a50003248003467002452004a90003668002444002234001e30004c9700386f00203f00203b001432000e3600008800448400428000407c003e78003c7400324c002c3c00243800223800002c001628000024001424001220001018004c14000214001a14001814000e14000208000008003a08003808003608000c1000200c 5 22 12 5 23 12 (.R 28 0x133209003208191c09001c080e3009003008182209002208111c090e1209001c240e3025003024182225002224110425002208111a09001a080012080b00090900090d0a09000008000a08004409052e09004408 19 2 20 20 2 26 (.LM 22 0x16240b04250016080b020900022c01362d00362c0b006d00006c00446d00446c22026d00026c01126d0002240036241b2825010425092809002824140425002808 9)))) = true ∧
    (iniOk 13 1 43 0xca31ba31a931793159319431942135219411521109410521c940a9408a407a406a40a540c930b930a9308a307a305a30a430c520b520652054202a30a41074105410341042100a30041009320412041309338a317a31 ⟨true, true, 3, 10, 6, 8, 39, false, 2⟩ 7 && ckA 13 2112 1 4 10 16920 43 0xca31ba31a931793159319431942135219411521109410521c940a9408a407a406a40a540c930b930a9308a307a305a30a430c520b520652054202a30a41074105410341042100a30041009320412041309338a317a31 [] (ini ⟨true, true, 3, 10, 6, 8, 39, false, 2⟩ 7) [⟨false, false, 3, 9, 11, 12, 12, false, 3⟩] (.R 75 0x1b0401010475000475050461010455142435172015101815270209050209153a0900243400020000029c003248003008002c62005004003464003a54002c54003850001c2400386b0026560026520052a0003a70002648001e380024340020300054a7004c9e003c7700224300223f00143200142e000e3600009c004c94004a9000488800468400448000427c003664003854003650002a50004648002848002e4000003800002c000024001424001220001018005414000214001a14001814000e14000208000008004608004008003c08003a08003608000c10003e0c00220c 5 23 12 5 24 12 (.LM 68 0x16240b04250016080b020900022c013a2d003a2c0b0075000074004e75004e74270275000274011275003a241d2a25000224002a24012a25151c25002a381538390038381c12391538250038241c28250028241c2839141c250028381436390036381b12390036240e006d09006d09005100365100006c00025400326d012855000064000250002465010051000050000048124601001a51000449121a0900008c000034001a0800120800048d0004350b00090900090d3009003034000008180a35004e09003014004e08 9))) = true ∧
    (iniOk 14 1 39 0xdb31cb31ba319b317a315a31a431a421a4110a41da40ba409b406b40b540da30ca30ba309b306b305b30b430d520c520b5202b30b41074105410341042100b3004100a32041204130a338b317b31 ⟨true, true, 3, 11, 6, 9, 42, false, 2⟩ 7 && ckA 14 4416 1 4 11 16920 39 0xdb31cb31ba319b317a315a31a431a421a4110a41da40ba409b406b40b540da30ca30ba309b306b305b30b430d520c520b5202b30b41074105410341042100b3004100a32041204130a338b317b31 [] (ini ⟨true, true, 3, 11, 6, 9, 42, false, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩, ⟨false, false, 3, 10, 12, 13, 12, false, 3⟩] (.R 61 0x1046d00046d192439161e150f1815220209050209143609002234000288003044003038002e08004607002a5e00488c003260003650002a50003248003467002452004a90003668002444002234001e30004c9700428a00386f00203f00203b00143200142e000e3600008800428000407c003e78003c7400324c002c3c00243800223800002c000024001424001220001018004c14000214001a14001814000e14000208000008003a08003808003608000c1000200c 5 22 12 5 23 12 (.R 28 0x133209003208191c09001c080e3009003008182209002208111c090e1209001c240e3025003024182225002224110425002208111a09001a080012080b00090900090d0a09000008000a08004409052e09004408 19 2 20 20 2 29 (.LM 22 0x16240b04250016080b020900022c01362d00362c0b006d00006c00446d00446c22026d00026c01126d0002240036241b2825010425092809002824140425002808 9)))) = true ∧
    (iniOk 12 1 30 0xb840984079406940954059309430b5209520852075206520942064202930841074106410541019303410421009300410083204120413083372106210 ⟨false, false, 1, 2, 6, 7, 12, false, 2⟩ 6 && ckA 12 1024 1 4 9 16920 30 0xb840984079406940954059309430b5209520852075206520942064202930841074106410541019303410421009300410083204120413083372106210 [] (ini ⟨false, false, 1, 2, 6, 7, 12, false, 2⟩ 6) [] (.LM 128 0x323419283519003519260100325000324c191a5119204d002640002834193441131841140035131a31003440002634001a001a04411304350d04011a2a09002a08001a08021c350e38091532090038380032081c0439191c09001c081510090e1009002a20001c201a12411530210e30210034240030201a3025181221003024183225003224192e25142601002e24002600171e25130201001e24002604191c350f2225130405003238002224002608000208001008192a39182a391922391720251120251114251318011318090e02090d02091000090c0009010009080009002228003054002e44002e3c00326000325c00324400346400346000345400202400366b00386c002440002a38002630003a73002c57002c53002c4f002c4b00305c00325400284c002a44002e40002240002e3c00223c002238001c34002030001a3000182c001e28001624001424001c04001a0400200000180000020000122000002000141c001018000e14003a08003808000208000008000c10002c0c 13)) = true ∧
    (iniOk 13 1 41 0xc931a9318a3189316a31593194319421941109418a90c940a9408a406a40a5408a306a305a30a4306430c520a5206520a42054202a303520a4103410521042100a400a300410093204120413093372106210 ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩ 6 && ckA 13 2176 1 4 10 16920 41 0xc931a9318a3189316a31593194319421941109418a90c940a9408a406a40a5408a306a305a30a4306430c520a5206520a42054202a303520a4103410521042100a400a300410093204120413093372106210 [] (ini ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩ 6) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩, ⟨true, true, 3, 10, 6, 8, 39, false, 2⟩] (.R 118 0x173409280a09003408000a081a2409050c09000c14002408061015123209001018003208080419192009082009002008102409121209002424122c25002c24161625002c2c16322d00322c192a2d002a2c151c2d001c2c0e122d001c240e0425103c090e3c09003c08000c081e0209061409004450000208001208140489221651151e2d141e2d0e1a251838092802092602091400090100090a0009090009001014001820002030002020002c48002a40002a38001418003258003254003240001a28001a24005094003464003860003448001e34001e2c005014004ea200366b002c62004e9400386c002c5400244000223c002a38002038004696003a7300264b002647000e3a004c9400468800448400428000407c00345c003248003c40002a3c00283c003c38001c3400442c005004004c04003c04002800000200000028001624000024001218000e14004408003e08003a08003808000008000c1000260c 23 2 20 24 2 26 (.R 6 0x4c08264a09004a08255009005008003008 2 38 39 2 36 39 (.L 10 0x182809003050002808180451144809004850144491004888240489004808 2 24)))) = true ∧
    (iniOk 13 1 30 0xc940a9408a406a40a5405a30a430c520a520952085206520a42054202a3094108410741054101a30341042100a300410093204120413093382107210 ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩ 7 && ckA 13 2112 1 4 10 16920 30 0xc940a9408a406a40a5405a30a430c520a520952085206520a42054202a3094108410741054101a30341042100a300410093204120413093382107210 [] (ini ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩ 7) [] (.L 120 0x1b18090036300018081b26310c260900364c0026081b1a4d021a4d1b32350d3209003234192835003250191a510028341400351b1a31003634002634001a001b38351304350d0401003834001a081c1c35021c350e38090038380032081c0439191c09001c080e1009001c200e3021003020181221003024183225003224192e25142601002e24002600171e25130201001e24002604191c350f2225130405003238002224002608000208001008192a39182a391922391720251120251114251318011318090e02090d02090c0009010009080009002228003054002e44002e3c00326000325c00324400346400202400366b00386c002440002a38001c34002630001a30003a73002c57002c53002c4f002c4b00163200366400325400284c002e40002240002e3c00223c002238001e28001624001424001c04001a0400180000020000122000002000141c001018000e14003a08003808003608000208000008000c10002c0c 2 27)) = true ∧
    (iniOk 14 1 41 0xda31ba319b319a316b315a31a431a421a4110a41da40ba409b406b40b5409b306b305b30b4306430d520b5206520b42054202b303520b4101b303410521042100b400b3004100a32041204130a3382107210 ⟨false, false, 1, 2, 6, 9, 12, false, 2⟩ 7 && ckA 14 4416 1 4 11 16920 41 0xda31ba319b319a316b315a31a431a421a4110a41da40ba409b406b40b5409b306b305b30b4306430d520b5206520b42054202b303520b4101b303410521042100b400b3004100a32041204130a3382107210 [] (ini ⟨false, false, 1, 2, 6, 9, 12, false, 2⟩ 7) [⟨true, false, 3, 11, 6, 9, 0, true, 2⟩, ⟨true, true, 3, 11, 6, 9, 42, false, 2⟩] (.R 114 0x183609280a09003608000a081b2609050c09000c140026080610151334090010180034080804191a2209082209002208112609131209002624132e25002e24171625002e2c17342d00342c1a2c2d002c2c161e2d001e2c000c080f222d06140900445400222c00120815048922165502184516202d15202d11202d11182d193a092802092602090c02091500090a0009090009001014001a20002234002230002220002e4c002c44002c3c00141800345c003458003444001c2800509400366800364c00203800202c005014004ea200386f004e94003a70003a64002440004696003c77002e6600284f00284b004c9400468800448400428000407c003660002e5800344c002644002c40002a40002240002c3c00223c001e3000442c00182c005004004c04001804002a0000002800162400002400181c001218000e14004408003e08003c08003a08000208000008000c1000280c 24 2 20 25 2 29 (.R 6 0x4c08264a09004a08255009005008003208 2 38 42 2 36 42 (.L 10 0x192a09003254002a08190455154809004854154491004888240489004808 2 25)))) = true ∧
    (iniOk 12 1 25 0xb84098407940694095407930693059309430b520652094205420293019303410421009300410083204120413083378306830 ⟨true, false, 3, 8, 6, 7, 0, false, 2⟩ 6 && ckA 12 1024 1 4 9 16920 25 0xb84098407940694095407930693059309430b520652094205420293019303410421009300410083204120413083378306830 [] (ini ⟨true, false, 3, 8, 6, 7, 0, false, 2⟩ 6) [] (.L 96 0x112090002240012080118250218250c0209000230012c31002c30160031161231012c25000030002c24002a31160025002a30000024152231151231002a25002230002a24112831152225002830002224141231112825002824142025002c04002a00002024000208160005020005152c01101625002c09002c000016241626010b1a25002600001a24002c08162401130401141a310d18250d1425000425100425132e09162409120009100009001a2800203400202c002844002840002834002a50002c48002a44001824002c57002e58002e4c001c3000305f001e3b002c54002c4c002648000200002400002444000040002240001a3000202c001a2c00162800142400122000141c001018000e14003008002e08001208000c10001e0c 2 1)) = true ∧
    (iniOk 13 1 53 0xca31ba31a9318a316a315a31c511a5116511c411b4115411351152110521ca40c940a9408a407a406a40a5407a306a305a30a430c520a52095206520a42064202a309510a4109410841054101a3034108210621042100a400a3004200410093204120413093379306930 ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 6 && ckA 13 2176 1 4 10 16920 53 0xca31ba31a9318a316a315a31c511a5116511c411b4115411351152110521ca40c940a9408a407a406a40a5407a306a305a30a430c520a52095206520a42064202a309510a4109410841054101a3034108210621042100a400a3004200410093204120413093379306930 [] (ini ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 6) [⟨true, true, 1, 4, 11, 12, 0, false, 3⟩, ⟨true, false, 3, 10, 6, 8, 0, true, 2⟩, ⟨false, false, 1, 2, 6, 8, 12, false, 2⟩] (.R 398 0x2f5ab92d52a12d529d1f509d19049514048d2f08852a04812f08812a08812a047d2a087d2342751f40752a0475230475213a01230401234071203e712a0471230471283e6d233e6d282c6d272c6d2a046d23046d203e650238652504651b2c5d1b285d0236591732592f1a590a1a59280659270659192e551d28552836511d3651023651172a51300a512f0a5120324d1f324d16324d1f2c49071049213e45203e452132452032451f32451c32451f2c45192839300a392f0a391b2a35162a35032a35161c35141c35031c352114352014351f14351d04351c04351b04351820312146292046291f4629143629121a29111a290e1a29031a291d04291c04291b0429162821161c212f0a211f0c1d1f041d1f46192b5c152146092046091f4609213a092000091f00091d00091c00091b0009190009180009160009140009130009070c092146112046111f46111d00111c00111b0011000411284e0d203e0d02000d00360d20320d00320d152c0d122c0d0e2c0d0d1c0d00121c00121800121400121000120c003e2400242400242000241800324c002c48003244003238002c38002c24002c2000386400365800385000365000364800360c0060bc0060b8003e70003e6c003e64003e58003e48005e34003e24005e10003e0c0062c30062bf0064c400528000507c004e7c00407c004274004070004064002a50002a340044870044830066c80060b8005cb4005aa800468800468400528000468000467c00325c002e5400324c003244003040004628004618005c14005408005c1000461000360c002c0c001c0c0068cf0058ba0058b60056ab00488f00346700346300345f001e4a001e46001e420066c80064c40060bc0060b8005eb8005eb4005cb4005cac005aa8005aa40058a4005aa00052a0005a9c00529c00509c004e98005a9400468800468400548000528000468000428000547c00527c00507c004e7c00467c00427c00407c004678004278004204003c04004674004274004074003e74003c74004000003e00003c00000200003a00005070004670004070003e70003a7000007000506c004e6c00466c003e6c003a6c00006c00386c004264004064003e6400006400386400006000326000365c00325c004e58003e58000058003658003258002e58006054003654003254002e54002c54006050005e50004650003e50000050003850003650003250002e50002c50002a50003e4c00024c00004c00324c00304c002c4c003e48003648002c48002c44002644006038005e38003e38003238002c38002838002438005e34004234004034003e34002834002634002434002234001e34001c3400203000602c004628004228004028003e28002428002228001c28001a28003e24003624002c24002424005e20002c20002820002420001c20001220003e1c00141c00121c00101c004618003e18001418001218001018000e18006814006014005e14002814001c14001214001014005408004a08004808004608004208004008003e08000208000008001a08001408000e08000c08005e10005c10005610005410004610004210004010003e10000e10000c10000a1000041000500c004e0c004c0c00400c003e0c00000c00360c00340c00320c002c0c002a0c00260c00040c 29 2 20 30 2 23 (.R 222 0x3218005614005414001210000a102a08492a08252a0821190e19110e192b08152a0815051211120c11090c11080c11003c5400321c00221c0032180024180012180010182a0859211a551e1a551d1a551e42351d4235193e1d113e1d193e19123e19113e19093e19122c19092c19082c19160c11040c0d004234003e1c003e18002c18000c0c060e7d060e49213a35211435213a291f2c1d122c1d160e19060e0d004054003a34003a28002c1c002c18000e0c000c0c060e59201a551d40351d402916321d1f221d161c1d19141d11141d071c0d061c0d004034004028003228002228001c1c001c182f1a812f1a652f1a592f1a4d2f1a45060e39203835202635162635201435203829193829113829191a29111a29060e251f241d16241d0e241d09241d0e101d120e19080e1907240d00383400323400263400223400382800322800241c00101c1c3e35193e35133e35113e351c3e29193e29113e2908241d16141d12141d07140d003e34003e28002c2800242800140c2f24592f10512f10391f36351f14351f36291636291236292f24210e141d0a360d005e48003634003628001c281d2e5521404d213e4d203e4d2f1a491b28351b28290e2829141a29134009003a5c00424c00404c003e4c0028340024340028282304792f08752f08712a08712a086d2504651d365d2836510a1a5121224d20224d1f224d0a1a49213e45203e451f2c351b2c35142c35122c351d14351c14351b14351414351d46291c46291b4629144629161a29004609194009163e091d46111c46111b461102400d0a1a0d00467400460000547000467000546c00506c004e6c00466c00365c003a54004650003e44003a34003834002c34003a28003828003628002828004208004008003e08003c08003a10003810003610001a0c00140c 5 43 0 5 42 0 (.R 231 0x5e70004054006050005e4c0018083032811532813032712f2871156065303251301c512f224d01044d3032391330090c3009006064005e50005e4400300800040c2f32812f3271305e652f2c512f3245183209022c0d005e64005e58003208002c08303281303271305c652f1c650232592f1c592f1c51194a09005c64004a64005e382f5a652e5a65255a652f5a592d32592f5a392d3239005a64005a58005a380e06b5305c712d06652d06592d4e0d005a9c005c702d369d2d069d2f5a712e5a712e5a652d38652d36592f5a512d28392d360d005a70005a6c005a501c50b51b50b51450b5305c81005aa0005c80005c78005a50005a38003c102d3ea12d36a12d3e9d2d069d2e08852f5a812e5a812e08792e5a752d40752e08752e5a712d3e712d3e6d2e5a652d3e652d3e592d3e512d3e391e42111d42112d3e0d005a80005a7c005a740042102052b51f52b52d38a12d069d2d54812d54752a40752d38752a38752d54712a40712d54652a4065213a112d540d2a400d005aa4005480003a102d3ea52d36a12d069d2a38812a32812d3e712e08712d3e652e08651d40111c401119401113401104400d2d320d2a320d2d2c0d005c80005a7c005c74005a70005470005a6c005a64005464005a58004010005a0c2e3e812d547d2e3e752e3e712a3e712d36712a36712d546d2a3e6d2e3e652a3e652d2c652a2c652d54592a3e592038112032112d540d04320d005c7c00547c005c7000546c005c6400545800381000321000540c2a247d2e087d2e08712a246d2e08652a24591c3e11193e11133e112a240d005448003e1000080c2a10491f241104240d00542000241000540c2a127d2a087d2a126d2a12592a12492a12211f2211121011110c112a120d0054240022180010102a08652a08592a0a252a0a212a08211132191632111f1211121211081211190c11080a1104120d005414 12 2 12 11 2 12 (.LM 91 0x410022611002610130609133c11130611003c4c00260c1e044d13040d00260813020900024c01424d01044d13420913421100424c21004d1e004d003c0000004c1e420100424d00420400420021040521040101044d000209000208023c051e4609013c09004678003c08236079026079006078305c79005c78003c102e5e79045e79304279006084006078005e78305e85303a85305e792f42792e4279303a792f3a792f1a79305e75305c752f42751e2a35005e84005c84005c74003c542f3a852e3a852e5e753040751e4255006080005e74004254305e813038812f40752f38752f4071213a55005e80006074006070003a542316c10216c12f38813028753028711d4055045e4d23042d001608 4))))) = true ∧
    (iniOk 13 1 48 0xca31ba31a9318a315a31c431a4319431c521c421a421942154212a313521a511951194111a3152110a4109410a3109310521c940a9408a40a9308a307a305a30a4302a902a301a903410421032100a3004100210093204120413093389307930 ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 7 && ckA 13 2112 1 4 10 16920 48 0xca31ba31a9318a315a31c431a4319431c521c421a421942154212a313521a511951194111a3152110a4109410a3109310521c940a9408a40a9308a307a305a30a4302a902a301a903410421032100a3004100210093204120413093389307930 [] (ini ⟨true, false, 3, 9, 6, 8, 0, false, 2⟩ 7) [⟨true, false, 3, 10, 6, 8, 0, true, 2⟩] (.R 276 0x654a52756912b52910b52912b5091253c7d274a79264a790a4a7909326d06326d1b2a512504512404511b04512508512226492404491f04491e04491a04491524052404051528452404451d04451a04451504451422012504012404011d04011b04011a040119040118040115040113040112040124081d1b0e191d3209142a09122a09142209110009060e09244a11142a11110011000411004a78004478003a68004a64003a64003224004a1c003218003208004a100044770044670054a400529800529400529000528800526400522c0052280052aa0056a40056a00026000058af005ab000444c003a4c002a48002648002a4400284400264400244400024400541800204a002046005cb4005498004e94004c94005290004e90004a90003654004a50002a5000203c004838001e34004830003c3000482c004c28004a28003c28001624004a1c00481c004a10004810002a10005ebb00469a004696004692002c57001036005cb4005ab00056a40054a40056a000569c005498005298005294004e94004c94005290005090004e90004a90005288004a88004888004684004e7c004a7c00407c004c78004a78004878004478003e78004074003c7400427000406c003a6c003c68003a68003668005264004a64003a64003664003a6000366000346000326000385c003654004a50004850003650002a5000484c00444c003e4c003c4c003a4c00344c004448002a48002848002648003a04003204002804002404003a44002a44002844002644002444000244003a0000320000300000260000240000020000220000203c004838003c38003038002638002438001e34004830003c30003030002630002430001c3000522c00482c00182c005228004c28004a28003c28003628001828001628003624003224002424000224001624001424004a1c00481c003c1c003a1c00361c00341c00161c00141c005418005218003618003218002418000218001c18000e18005e14001014004a08004808003e08003c08003a08003608003408003208003008002c08002a08002808002608000208000008001c08001808001608001208000e08000c08004e10004c10004a10004810003c10003a10002a10002810001410000e10000410002e0c 17 2 23 18 2 26 (.LM 398 0x182c0b5231005230294c312948310b4831291431004c30004830001828001424001218264a31244a310a4a31091419004a30001418001218263c31253c310a1c19091c19003c30001c2c001c24001c180014181e3a312508312408311e083129142d240e2d0e0e2d250e290e24250e0e250b141d09141d0e0e190a0e1900141c003a30005228004a28001c28002424001c1c0018101d30310e142d0e36291b1c290e36250e32250e30251214250e321d0e081d0e36190e32110c3011191c110030380036380032380030300036280024280e306d0e30651936391b26391836311b26311236291b242918362500366000364c00364800303800301013346d12346d0e3a61043a611b0461180009003010003a6000344c0034480030000036300036240036181b04611a224d1a004d1b044d1a22491a00491b04491834011b04391b04311b04251b0419003628003608003a6c0034440034001d006d1a3a451a3a01003a44003a001d40451d400100404400400020284520004520360120280100406c0040501b028120286d20006d2002512000511d40452002451d4001200201004004200405004004004008012481200451202649200445200401180e3120260900404c00301c133a810734611d1c4d003a3800341c0e3c750e0e75073a691d18391d0e31003c38003a30003630003a1c133e81123e810e4a790c4a790e44790c32750732750c326d0730690c3261073261200051202a45250e31240e311e0e311b0e31190e310c0e11004054003e4c003e48004000004a38004438004a3000321c00301c00181c0018100e48950e08950e08910e48892004552004511f004d1f00492004452004011f0401250e310c1c1d19081d18081d203e09194a11184a110c1c11004a64004a60003e00004838001c1c003e08001c100e14950e52910e1479254c65254c612632611f28012224390e141d1f28090e1411004c64003e50004448005238001c280e14a5124a89133c7d123c7d134a79124a792652652652612932611f4a512502512500512504512524052524012504012524390e2429252409005264004c64004a4c004a48004a040024281916a519149913149512149501149519162913162912162901162900322c00262c00242c00022c134895124895143e8119042d13042d12042d01042d003e5000484c0048480016081f005124224d24004d2422492400491d04451f4e011d04010b1209004e7c003648003604002404004844000244004800003a08003208001208000c08273c7d1b02491b00491b28051b00052428451d04450104452428011b28011d0209190209090209060209004e78004850003650002804004e00000208273c7d2748792400511b0051250851140005020005240201270401274809002809140011004830003c30001c3000181c001c33004e90004804000244003600002800004838002638002630002608001c08001808275691015291142205290c05012a452404451a04451d08451b32011424012404011a0401180401290c39112a09002a091128091324090124090e24090c2409092409062409112a1100569c005690002a04004844003444002a44004a00003600003200002a00002600002400002438005218002808002408002208002210000010 11))) = true ∧
    (iniOk 14 1 60 0xdb31cb31ba319b319a316b315b315a31d431b431a431b521a5216521a42154213521d411c411a41152110b410a410521cb40da40ba409b406b40b5409b306b305b30b430d520b520a5206520b42064202b30b410941054101b30341092106210421032100b400b30042004100a32041204130a338a307a30 ⟨true, false, 3, 10, 6, 9, 0, false, 2⟩ 7 && ckA 14 4416 1 4 11 16920 60 0xdb31cb31ba319b319a316b315b315a31d431b431a431b521a5216521a42154213521d411c411a41152110b410a410521cb40da40ba409b406b40b5409b306b305b30b430d520b520a5206520b42064202b30b410941054101b30341092106210421032100b400b30042004100a32041204130a338a307a30 [] (ini ⟨true, false, 3, 10, 6, 9, 0, false, 2⟩ 7) [⟨true, true, 1, 4, 12, 13, 0, false, 3⟩, ⟨true, false, 3, 11, 6, 9, 0, true, 2⟩, ⟨true, true, 3, 11, 6, 9, 42, false, 2⟩, ⟨false, false, 1, 2, 6, 9, 12, false, 2⟩] (.R 483 0x20ae91722e10222e13a70d90f70d90870d90570d93a70d50f70d50870d50570d53768d50452d50a1cc91304c9326ac13668bd355abd0e5abd306ab53a64b53564b50f64b50e64b50864b50564b53562b53a64a53564a513049918048d15048d09048d05048d1804851504851304851204850f048508048535088532088526427d26047d264279290479260479290879260471210471213e6d1f3c6d26046d21046d213c69260469210469213e611f3c61023661230461210461213c55023455321c550b1c5523045521045502344d213c49023449212a491e2a49182a49022a49071049210449022e4502343d1a263d18263d02263d380a3d360a3d350a3d320a3d1a2839152839151e39131e392f16391e16391a04391722351e422d13342d121c2d0f1c2d1b042d1a042d3216290234253a0a25330a252304250234211a2621182621152621022621181e21151e21380a21360a21350a21320a211e0c1d1e041d1e42193874153274152a66151c34150234151a2615181e15151e151210152304153762093562091f42091e42091d42093a00093900091f00091e00091c00091b00091a00091800091700091500091300091200090f0009090009080009050009070c093252111e4211122a0d0f2a0d00121c00121800121400121000120c007424003c24000024003024002424002420002418002414003048002a4800303c002a3c003024002a24003020002a20003014002a140064b40064a400649800648400366000345400344c00344800643c00343c00643800642c00642800342400642000342000661c00641c0066140064140034140066100064100064ce0070d80070d4006cd4006cd00074c8006cc8006ac8006ac4003c6c003c68003c60003c54003c48006a38003c24006a100070db0070d70072e00072dc003e78003e6c003e6000703c00283800702000701400407f0074e40074e00072dc0070dc0074c80074c00064b40060b4006484004c8400428000427c004278004274006e5c002c50002e44005a3800422c001c28004218005208004210002a0c001e0c0076eb0068de005cc2005cbe0058b60054a700448700367600326300325f00325b00204a0020460074e40074e00072e00072dc0070dc0072d80070d8006ed80072d40070d4006ed4006cd4006ed0006cd0006ad00074c8006cc8006ac8006ec4006ac40068c4006ac00064c0006abc0068bc0064b40062b40060b4005eb4005cb00058ac0066a80074a4006aa40064a40060a4005aa000569c006498006098005094004e9000608c004c8c006484005e84004c84004280004c7c00427c005278004c78004278003e78004274007400007200003e00003c00004270003e7000007000426c003e6c003c6c00006c00386c004268003c68000068003868003668004260003e60003c6000006000366000725c00005c00305c004254003c54000054003454003054003450002c50002a5000424c00004c00344c00304c002a4c004248003c48000048003448003048002a4800704400743c00703c006e3c006c3c006a3c00643c00423c00003c00343c00303c002a3c00263c00243c006a38006438005e38005a38003c38002638002438002038001e38002234006c3000642c005e2c00422c003c2c00242c001e2c001c2c006428003a28001c28001628007424003c24000024003424003024002a24002424007020006c20006a20006420004220000020003420003020002a20002620002420001e2000122000661c00641c003c1c00161c00121c00101c004218003c18001618001218001018000e18007614007414007014006c14006a14006614006414000014003814003414003014002a14002614002414001e14001214001014006e08006408006208005e08005208004c08004a08004608004408004208003e08003c08000008001c08001608000e08000c08006a10006610006410005410005210004210003c10000e10000c10000a1000480c00320c00300c002a0c 28 2 20 29 2 29 (.R 199 0x3018005414005214000a10320849290849350825320825290825290821180e192a0815290815051211120c11090c11080c1100301c003018002418001218001018320855290855183c1d183c19123c19093c19122a19092a19082a19080819150c11003c1c003c18002a18001010060e79363055303055060e490412211e2a1d122a1d150e19096611006c60006060006c54006054006624002a1c002a18185ed9155ed9185ac1155ac1060e55330e25320e2515301d151e1d18161d005e60005a60005e54005a5400302c001e1c00121c351c612f1c612d1c61321c552f1c552d1c5515303918362d181c2d060e251e241d15241d0f241d09241d0f101d120e19080e1900303800362c00302c00241c00101c183c391b3c2d183c2d08241d15161d12161d006c84003c38003c2c002a2c00242c2960e9215ed9300a3d1e34391e16391e342d15342d12342d300a210f161d307415006c300074c0006cbc005e8400603c00343800342c001e2c0060200060143a5ac10f5ac1085ac1055ac1366abd216abd0e6abd351c49321c491a26391a262d0f262d131c2d006abc0060b400263800243800262c355abd306ab532147526427126426d26426923046123045526424d0b1c4d0b1c491e2a391a2a39132a39122a391a16391316391b422d1a422d13422d151c2d2304251c4209183e09153c09123c09093c09006a84006a38006a100074b4006ab400427000426c00426800424c005a3c005e38002a3800362c00342c00262c006428006624005a20005a14004614007408007208007008003e08003c08003a08003808001e08001008000a08 5 42 0 5 41 0 (.R 196 0x1a081842091542090f4209392e09382e09372e090d2e0900426000425400423c002e0821046121045521044921043d210421173009122a09092a093a1e09081e09051e09004c70006c54006c48006c3c006c24006c20006c14003008002a08001e08263e71263671263e6d263e6136305502305536304936303d02303d363025363021363015184609004c7c004c6c006c60004c6000466026307d263c6d26346d26306d263c69366a61266061236061263c61262a61260661263c55263c49262a49263c25262a25232a25262a21262a15232a15004c78004c68006a60006060004c54004654004c0c262a79262a69262669351e61301e61266055236055266049302a49266025236025302a2526600d302a0d301e0d006054004c4c006a3c00603c30645526645526644d322a4d306a49262a49306a3d35243d30640d26640d006454004c54006a4800640c004c0c321e55261e55293c49292a4935104930104930103d300a3d293c25266021266015321e0d261e0d00527800525400643c004c3c006a20006020006a14006014292479322455292455321e4d26644935124926643d32243d35103d350a3d306a25306a21351221350a21306a1535121532240d006448005248006a24006024321049291049261049356425306425266425266421006424004c2400642000522000640c29127932125529125532104d32124929124932103d325225320a25260a2532522129122126641532520d29120d0074a40052240064143a0aa5290855320a3d290a25320a21290a21290821325215153011180c11080a11005214 13 2 12 12 2 12 (.R 29 0x365e09005e082304153a6a09396a09386a09376a09366a092f6a090f6a09086a09056a09366409356409006a08006408356409323a09006474324275006484216cc9211049216c21006c842118d90218d9210431001808 54 2 42 56 2 42 (.L 71 0x260a09004c08004c24004c14264625262425261015004c48004624004c20264249260449230a25230425264221212421260421210421230415124209092409082409052409004248004614002408210449260a25230425263815263015262a15230415125209095209003814003014002a14005208001208000a081c04151804151504152974090974090574090074083a7209007208396e09371e09006e3c006e0837043d2304252304153a70093970093770093a6c09396c09376c09156c09126c090f6c09096c09086c09056c09007008006c08 2 38)))))) = true ∧
    ckA 12 1088 1 4 9 16920 56 0xb931a9319831793159315831943184318521842184110841b8409840794078406940684095408540b830a83098307930783069306830593058309430b520a520952085206520942054202930851094108410541019303410821042103210094008400930042004100832083304120413 [] [] [⟨false, false, 3, 8, 10, 11, 12, false, 3⟩, ⟨true, false, 3, 8, 6, 7, 0, false, 2⟩] (.R 340 0xb6acd2666c92466c90918c52404c1335cbd0c5cbd3362b90c62b93360b93260b92604b93302992e549533029102407d244c75274a712a4e5d2a4a5d274a5d132a5d0b1a5d0a185125284d1c244d1a244d264845272e45252e452a4a412a28412528412a1e41050c412a4a3d274a3d272e3d252e3d1c2e3d25283d04223d1a24351a2631142631141a31121a312f1431271431251431171e2d2754292554291018290f18290d18293114252a4a1d274a1d26481d272e1d252e1d2a1e1d171e1d25101d1424190f2019141a1927081525081527541125541122300d18200d07100d100c0d27540926540924540920540927540525540500101400101000100c001004004a2000202000201800221000201000200c002c44002840002e3c002e34002834002c2c0028200028180062b800385c0036580034500038480034480036440034400034340062280062240066c40066c0004a7000486c004a68004a5c004858004a50004844004a4000483c006630004a2000481c0066040068cf006ad0006acc004e94004c90004e70004e5c00264800263000460800529f00509b00428e006cd40054a40054a000549c005498005494005490005480004280002e58002e4c002a4c002e4400304000543c002e3c00203c005c30005428001824005410005404006edb0056ab00388200326300325f00325b003257001c42001c3e006cd4006ad0006acc0066c80066c40066c00064c00066bc0064b80062b80060b8005eb8005cb4005ab0005ca80054a40054a000549c005c98005498004e98005c94005494004e94004c94006090005490004c90004a9000548000428000407c005478004e78004c74004874003c74004e70004a70003c7000486c003a6c004a6800386800446000545c004e5c004a5c00385c004858003658002e58002e54005450004a50003450002e5000344c002e4c002a4c00284c003848003448002848002648004c44004a44004844003644002e44002c44005440004a4000344000284000483c00283c00223c00203c003434002e34002834002434002034006630006230005e30005c30004e30004a30002430002230002030001e30001c30001a30006a2c00662c005e2c002c2c001e2c001a2c006228005e28005428004e28004a28002028001e28001a28001828006224003a24003624001824001424004a20002820002020004c1c00481c00201c001e1c00101c002818002418002018001e18001a18001018000e18004e14004a14001414001014000e14000c14005410004e10004a10001410001010000e10000c10000a10006e0c00200c00100c000e0c000c0c006008005c08005808005608005408004e08004c08004808004608006604005404004e04004c04004a04004804000a04000804000604000404003200 3 34 12 3 35 12 (.R 0 0x0 2 31 0 2 29 0 (.LM 355 0xc08060e09060609000e08000608070209030209000404024c05262205004c08002204263a09062009112c0500201c000e18003a08002008002c04023c75012e5910541d0754192a20190220192a1e19021e191e54091054090f540917540500547800545c00544000543c2a02792a025d2a02412a023d2a021d260e05004c1c005404264e1d074e052a0e0500541c004e1c2a041d27041d071009021005020e05001008000e08003c0402101d0858091e4e05174e05114e05164805005820004e040048042c2021273805272e05241e05240e05005840003804002e04001e04000e04105ab11c4a05174a05114a05104a050f4a05074a05005a40004a042d28412520051e0805005a50003c10002004145cb51e0a11250e05100c050f0805070805005c50003c14003c10001e10000e10000c042e4a511e4e151e4e110f2e11072e111c2e052510051010050610051c0805170805060605005c94004e14004e10003810002e10001004000604255eb9040a9d2f1e95040a1d273815272e15071e151e14151c0a11170a110f0a11031005100805080805060805005e3c003c28003814002e14001e14003810002e10002010001010000c102f163d1e18291c4a15174a150f4a15074a151c4a11174a11104a110f4a11084a11074a11102811082811062811003c30005e2c004a14004a10002810040a95040a411e26312f2c2d252815102815140a11005e58003c4c0028140028102f3659040a511e4e4d1c2e15142e15251e15141a151714150f1415005e6c004e4c003c4c003c30003c28002e28001e28001a141b5cbd1b60b92f186d27384d272e4d27184d1e184d1c184d17184d1e4e311c4e31174e311b2c312f1e2d1e4e29174e291738290f3829040a212520151420150d20150820151c14150d0c15100a11060a11005e9400606c005e5800384c002e4c005e3c004e30002c30004e28003828002014000c140a189d2f189530486d2f186d2f18591c4a4d174a4d2f183d273831272e312722311b2231162231251e311c18291718290f18290620151414151014150d1415006090004a4c003830002e30002230001e30003828002e28002828002028001a282464c125184d1c4a31174a31114a310f4a311c4a29174a29144a29104a290f4a291434291034290d3429006490004a30004a280034280a1895324c912534311a1829006498004c44003430001008265cc90c66bd0b66bd2e3a99303a91303691303a6d2e3a6d0a1869264e45274a451a24310206210066bc006074005c74004e44004a4400483c002430002c2c00481c0006081d5cc11b5cc1335cbd1d62b91b62b93112753004752e047531126d25344d271e45251e450a18412a4a3d274a3d244a3d2528311a2831122831102831162e2d1418292a4a1d274a1d264a1d244a1d0706190346090066b800384c00344c004a3c005e30002830002e2c006224004a1c00460c000e0c003a08 2))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma bx_a1r2_3012 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 16920 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  have h_Rt_AC_0 : Ru n d b true true (1) (4) (e + 1) (n - 2) (0) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_3012.1 [0, 1, 2, 3, 4, 5, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.1 [0, 1, 2, 3, 4, 5, e - 1, e, k, k + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Mf_CE_k : Ru n d b true false (3) (e) (6) (e - 2) (0) true x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = e - 2) ∨ (k + 1 < e - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_3012.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
  have h_Rf_CE1 : Ru n d b false false (3) (e - 1) (e + 1) (n - 2) (2 * (3) + 1 + 2) false y' := by
    refine mkRu X hn (by rw [X.hxy'.2.2.1, X.hxy'.2.2.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k + 1 = n - 2) ∨ (k + 1 < n - 2) by omega) with hc | hc
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, k, k + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ k by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
  have h_Mt_CE_n : Ru n d b true true (3) (e) (6) (e - 2) (2 * (n - 2) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp true (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
  have h_Mf_AA_C1 : Ru n d b false false (1) (2) (6) (e - 2) (2 * (3) + 1 + 2) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mt_CE_n.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))) w1 w2 n1 n2 z1 z2
  have h_Mf_CE1_0 : Ru n d b true false (3) (e - 1) (6) (e - 2) (0) false x' := by
    refine mkRu X hn (by rw [X.hxy'.1, X.hxy'.2.1]; decide) (X.gp false (by omega) (by omega)) (fun k hk1 hk2 p₁ p₂ w1 w2 n1 n2 z1 z2 => ?_)
    rcases (show (k = 6 ∧ k + 1 = e - 2) ∨ (k = 6 ∧ k + 1 < e - 2) ∨ (6 < k ∧ k + 1 = e - 2) ∨ (6 < k ∧ k + 1 < e - 2) by omega) with hc | hc | hc | hc
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .nl) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_CE_k.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 6 ≤ k by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show k + 1 ≤ e - 2 by omega) rfl) (.nl)) w1 w2 n1 n2 z1 z2
    · exact cS X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [0, 1, 2, 3, 4, 5, 6, k, k + 1, e - 2, e - 1, e, e + 1, n - 2]
        (by exact .cs (h_Rt_AC_0.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_CE_k.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mt_CE_n.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.cs (h_Mf_AA_C1.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl))))) w1 w2 n1 n2 z1 z2
  exact cB X hpm ok_a1r2_3012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .cs (h_Rf_CE1.sub (show e + 1 ≤ e + 1 by omega) (show n - 2 ≤ n - 2 by omega) rfl) (.cs (h_Mf_CE1_0.sub (show 6 ≤ 6 by omega) (show e - 2 ≤ e - 2 by omega) rfl) (.nl)))

private theorem ok_a1r2_f0 :
    ckA 12 1088 1 4 9 65521 12 0xb41054103510341052104210052004200510041004120413 [] [] [] (.LM 14 0xa04000804000604000404000e14000c10000e0c000c0800121c00101800142400142000162b001600 1) = true := by decide +kernel

private lemma bx_a1r2_f0 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 65521 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f0 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f1 :
    ckA 12 1088 1 4 9 61951 20 0xb8309830793078305930583094308430942084202930283094108410094008400930083008320833 [] [] [] (.LM 22 0xa04000804000e14000c1000161c00141800060400040400120f00100b001a2c001828001a24001820001e34001c3000223f00203b00244400244000264b002600 1) = true := by decide +kernel

private lemma bx_a1r2_f1 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 61951 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f1 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f10 :
    ckA 12 1088 1 4 9 65423 14 0xb5206520b42054203520b5106510b410541035105210052004120413 [] [] [] (.LM 16 0x1a00001600001000000c0000183600142e000e22000a1a001828001424000e14000a1000120c00080c000608000404 0) = true := by decide +kernel

private lemma bx_a1r2_f10 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 65423 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f10 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f11 :
    ckA 12 1088 1 4 9 10228 35 0xb8409840784068408540b930a930b8309830793078305930583094308430952094208420b5109510841054103510341052104210084005200420051004100832083304120413 [] [] [] (.LM 53 0xe04000c04000a0400080400141c001218001414001210001828001624001a30001a2c001c37001e380f2639002638132239002644132e45002e44172a45172845132439002438002a48002a44002e54002e5000325f003464003868003a73003a0800440800360800428a00346e004280003460003e82002c6200203f003e78003c50002c50002e4c00264800284400263c002238001c2000100c002000 1) = true := by decide +kernel

private lemma bx_a1r2_f11 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 10228 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f11 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f13 :
    ckA 12 1088 1 4 9 43039 29 0xb940a9409840794069409540593094308430b5209520b42094208420b5109510b410941084105410341042100940084004100832083304120413 [] [] [] (.L 43 0x121e29121a29001a28001c37001c0000260000244e00243c122c3d16283d002c50162e5112143d002200002046002e5000283c002428002028001e28001414000a0c000c0c00161800243400202c002c48002a40002e58002e5400305c00326300346400366800180000386f00123200122a00122000101c000e10003808000804 10 18) = true := by decide +kernel

private lemma bx_a1r2_f13 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 43039 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f13 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f14 :
    ckA 12 1088 1 4 9 18404 30 0xb931a9319831793159319431b421942129312831841154111831351152110841093108310511b5106510541035105210052005100832083304120413 [] [] [] (.LM 38 0x2c50163051162251162645003050002844002230001808001c08002638002c4c002e5b001a08002e04000a04000804002a37003058003054000c14000c10003260000e1800346700366800101c00386c001220003a7300244e00142700264400244000203c001e2c003a0c001600001400 20) = true := by decide +kernel

private lemma bx_a1r2_f14 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 18404 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f14 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f15 :
    ckA 12 1088 1 4 9 43055 29 0xb940a9409840794069409540593094308430b5209520b42094208420b5109510b410941084105410341042100940084004200832083304120413 [] [] [] (.L 43 0x121e29121a29001a28001c37001c0000260000244e00243c122c3d16283d002c50162e5112143d002200002046002e5000283c002428002028001e28001414000a0c000c0c00161800243400202c002c48002a40002e58002e5400305c00326300346400366800180000386f00123200122a00122000101c000e10003808000804 10 18) = true := by decide +kernel

private lemma bx_a1r2_f15 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 43055 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f15 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f17 :
    ckA 12 1088 1 4 9 12280 52 0xb841984179417841694168419541854194318431b5216521b4219421842154213521b5116511b411a4118411541135115211094108410521b930a930b8309830793078305930583094308430b5209520942084208410541034104210084004100832083304120413 [] [] [] (.L 72 0x111829002228001828111e29111c290c12290c1625001624001e2c001e2800223c00223800264700284c002c50002e5b002e08003408003208003e68003c68003c64004c7c004a78005698005494005aac0058a800407f001026005eb4005cb000101c000e18000c10002a080040040008040062bf0060bb0028560064c40064c0002848005204004e040044040066cb0050a600489e00489a00428a003a7a00204a001a3300509000488c004274003a7000466c00386c00366000203800223000182c001c2800142400121400660c000a0c003000001a00 10 17) = true := by decide +kernel

private lemma bx_a1r2_f17 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 12280 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f17 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f18 :
    ckA 12 1088 1 4 9 39160 39 0xb8319831793178315931583194318431b5216521b4219421842154213521b5116511b411a411841154113511521109410521b940a940984079406940954094309420941009400832083304120413 [] [] [] (.LM 44 0x283c00263c00365000344c00406c003e6800448000427c00488b004687004a90004a8c004c97004c0c00080c000a10000c14000e1800101c001220002a53001427001628002a0400182c003c04003804002e04003a7a00327200326e002c5e00244e001a33003a64003260002c48002444003040002240002038001e08001a08001c00 15) = true := by decide +kernel

private lemma bx_a1r2_f18 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 39160 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f18 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f19 :
    ckA 12 1088 1 4 9 19960 39 0xb931a93198317931593194318431b52195216521b4219421842154213521b51195116511b411a411841154113511521109410521b930a930b8309830793059309430293009300832083304120413 [] [] [] (.L 62 0x1e3449003c68003c481e44691e2c49004468002c482242692240691e3649161c4916263900448000426800406800364800344800243800263800364c00426c004484002c4c001c0800180800140800468b00284f00163200122a00488c001624001220002804000e22004a90000e18000c14003e04003804002e04004c97003a7e00327200326e002a5e002a5a00224a000816004478003c6c003a64003260003c58002a4400224000303c00203c001e34004c0c00080c001a00 18 30) = true := by decide +kernel

private lemma bx_a1r2_f19 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 19960 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f19 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f2 :
    ckA 12 1088 1 4 9 45823 24 0xb8419841784168418541b8319831783158318431842184110841b8409840794069409540943094209410094008320833 [] [] [] (.LM 25 0xc14000a1000080c000608000404000e18002e04002404002c5e00224a00101f002c54002240001220002856001e4200142700284c002638001e38001c34001a3000182c001600001400 5) = true := by decide +kernel

private lemma bx_a1r2_f2 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 45823 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f2 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f3 :
    ckA 12 1088 1 4 9 54527 20 0xb831983179315931943129310931b930a93098307930593094309420293094100940093008320833 [] [] [] (.LM 21 0xc1000080c000604000404000a0b000e18000e1400101c00260400244e00122300244400142400204600203c001e38001628001a3a00182f001a00001800 4) = true := by decide +kernel

private lemma bx_a1r2_f3 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 54527 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f3 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f4 :
    ckA 12 1088 1 4 9 10226 33 0xb8409840784068408540b930a930b8309830793078305930583094308430b42094208420841054103510341052104210084005200420051004100832083304120413 [] [] [] (.LM 38 0xe04000c04000a0400080400141c001218001414001210001828001624001a30001a2c001c37002038002640002a4c002e5700305c00346000366b003608004008003208003e82003066003e78003058003a7a00285a002243003a7000384800284800243c001e38001c2000100c002200 1) = true := by decide +kernel

private lemma bx_a1r2_f4 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 10226 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f4 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f5 :
    ckA 12 1088 1 4 9 47282 46 0xb8319831793178315931583194318431b4219421842154213421b411a411841154113411421109410421b940a94098407940694095409430b42094205420352094108410541034105210421009400840052004100832083304120413 [] [] [] (.LM 53 0x3e68003c6800487c004678004e90004c8c00529c0050980056a70054a30058ac0058a8005ab3005a0c000e0c000c0c001a1c00181800203400203000163200244000162800142000101000080400407f002648004004000a0400284c001214002a53002c54001c24002e58001e38004a04004496004492003a7a00305f00224300223f004484003a7000426c00386c003664003408003008003200002200 26) = true := by decide +kernel

private lemma bx_a1r2_f5 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 47282 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f5 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f6 :
    ckA 12 1088 1 4 9 19890 40 0xb931a931983179315931943184319521b421942184215421293134219511b411a4118411541134114211094109310421b8309830793059309430b4205420293035205210093005200832083304120413 [] [] [] (.L 61 0x192e49192c4900325c003258194059004058203a59004074204675004674234475234275203c59004684004474004274003c58003a58002c48002e48003c5c00240800220800305f00364700447800446c003004000804004688000c10001e0800488f001c3e004a90001c34000e18001836004c9400182c00162000121c003e04004e9b00387e00387a002a5a001427000a22004680004078003868004064002a5000344c00284c002640004e0c000a0c002000001400 18 25) = true := by decide +kernel

private lemma bx_a1r2_f6 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 19890 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f6 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f7 :
    ckA 12 1088 1 4 9 65323 15 0xb4215421352152110521b42054203420b410541034104210042004120413 [] [] [] (.LM 16 0x1a3000182c001628001400001200000c00001c37001026000a1a00101c000a10000e0c00080c000608001c04000404 12) = true := by decide +kernel

private lemma bx_a1r2_f7 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 65323 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f7 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f8 :
    ckA 12 1088 1 4 9 62031 44 0xb8419841784168418541b931a931b8319831793178315931583194318431952194218421b511951184115411351134115211421108410521042105110411b840984079406940954094309420941009400832083304120413 [] [] [] (.LM 63 0x2000001e00001c00001a0000264000243c002638002434002a4c002848002c54002c50002e5b00305c18385d00385c1c345d0038681c4069004068203c69203a691c365d00365c003c6c003c68004078004074004483004688004a8c004c97004c0c00080c000a10000c14000e1800101c00122000560c00480c0054ae0046920014270054a40046840016280050a6003e8600326300182f00509c004e74003e7400407000386c003a6800386000345c002e44002208001808003204 0) = true := by decide +kernel

private lemma bx_a1r2_f8 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 62031 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f8 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_f9 :
    ckA 12 1088 1 4 9 43087 29 0xb511651154113511521105210511b940a94098407940694095409430b4209420b410941084105410351052100940084005100832083304120413 [] [] [] (.LM 32 0xa0c001414000c0c001a28001618001c37001a2c001c00001e34002e00002c0000305c00305800203c00326000224000244700346400264800366800284c00180000386f002a5300123200122a00122000101c000e10002a08003804000804 3) = true := by decide +kernel

private lemma bx_a1r2_f9 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 43087 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_f9 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_h7 :
    ckA 12 1088 1 4 9 6164 25 0xb83198317931783159315831a43194318431a42184212931b411a41184115411193135115211094105110832083304120413 [] [] [] (.L 38 0x122235002434002234121635111635001a2c111e2d0d0a2d0d101500243c00223c001e2c001614001414001c28001014001a23002038002234002844002640002c53002a4f002e58002e5400305f00182f00122a00244400242c001a2000121c000e18000c1000300c000a08001804000800 13 18) = true := by decide +kernel

private lemma bx_a1r2_h7 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 6164 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_h7 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)

private theorem ok_a1r2_h9 :
    ckA 12 1088 1 4 9 22605 14 0xb511651154113511521105210511b410541035105210051004120413 [] [] [] (.LM 15 0x1000000e0000122000121c00142400162800182c000c00001a33000a1a000a1000080c000608001a04000404 0) = true := by decide +kernel

private lemma bx_a1r2_h9 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) (hpm : PmFor 22605 1 4 e (b x) (b y) (b x') (b y')) : False := by
  have he := X.hac.2
  have hen := X.hen
  exact cB X hpm ok_a1r2_h9 [0, 1, 2, 3, 4, 5, 6, e - 2, e - 1, e, e + 1, n - 2] (by exact .nl)
private lemma cov_00 : cvL [65535] = true := by decide +kernel

private lemma lay_00 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e = n - 2) : False := by
  obtain ⟨M, hM, h⟩ := cvL_ok cov_00 (lt_lt2 (b x) (2 * (0) + 2) (2 * (3) + 2)) (lt_lt2 (b y) (2 * (0) + 2) (2 * (3) + 2)) (lt_lt2 (b x') (2 * (3 - 1) + 2) (2 * (e - 1) + 2)) (lt_lt2 (b y') (2 * (3 - 1) + 2) (2 * (e - 1) + 2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl
  · exact bx_a0r0_all hn X hr h

private lemma cov_01 : cvL [65535] = true := by decide +kernel

private lemma lay_01 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e = n - 3) : False := by
  obtain ⟨M, hM, h⟩ := cvL_ok cov_01 (lt_lt2 (b x) (2 * (0) + 2) (2 * (3) + 2)) (lt_lt2 (b y) (2 * (0) + 2) (2 * (3) + 2)) (lt_lt2 (b x') (2 * (3 - 1) + 2) (2 * (e - 1) + 2)) (lt_lt2 (b y') (2 * (3 - 1) + 2) (2 * (e - 1) + 2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl
  · exact bx_a0r1_all hn X hr h

private lemma cov_02 : cvL [16914, 16916, 16920, 8191, 42815, 19964, 20460, 65423, 65521, 43263, 19955, 65442, 44879, 31431] = true := by decide +kernel

private lemma lay_02 (hn : 10 ≤ n)
    (X : Cx n N d b 0 3 e x y x' y') (hr : e + 1 < n - 2) : False := by
  obtain ⟨M, hM, h⟩ := cvL_ok cov_02 (lt_lt2 (b x) (2 * (0) + 2) (2 * (3) + 2)) (lt_lt2 (b y) (2 * (0) + 2) (2 * (3) + 2)) (lt_lt2 (b x') (2 * (3 - 1) + 2) (2 * (e - 1) + 2)) (lt_lt2 (b y') (2 * (3 - 1) + 2) (2 * (e - 1) + 2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx_a0r2_1012 hn X hr h
  · exact bx_a0r2_2012 hn X hr h
  · exact bx_a0r2_3012 hn X hr h
  · exact bx_a0r2_f0 hn X hr h
  · exact bx_a0r2_f1 hn X hr h
  · exact bx_a0r2_f10 hn X hr h
  · exact bx_a0r2_f11 hn X hr h
  · exact bx_a0r2_f12 hn X hr h
  · exact bx_a0r2_f2 hn X hr h
  · exact bx_a0r2_f4 hn X hr h
  · exact bx_a0r2_f5 hn X hr h
  · exact bx_a0r2_f6 hn X hr h
  · exact bx_a0r2_f8 hn X hr h
  · exact bx_a0r2_f9 hn X hr h

private lemma cov_10 : cvL [54783, 65521, 64047, 65458, 58878, 47695, 20463, 55964, 11260] = true := by decide +kernel

private lemma lay_10 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 2) : False := by
  obtain ⟨M, hM, h⟩ := cvL_ok cov_10 (lt_lt2 (b x) (2 * (1) + 2) (2 * (4) + 2)) (lt_lt2 (b y) (2 * (1) + 2) (2 * (4) + 2)) (lt_lt2 (b x') (2 * (4 - 1) + 2) (2 * (e - 1) + 2)) (lt_lt2 (b y') (2 * (4 - 1) + 2) (2 * (e - 1) + 2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx_a1r0_f0 hn X hr h
  · exact bx_a1r0_f1 hn X hr h
  · exact bx_a1r0_f10 hn X hr h
  · exact bx_a1r0_f2 hn X hr h
  · exact bx_a1r0_f3 hn X hr h
  · exact bx_a1r0_f5 hn X hr h
  · exact bx_a1r0_f6 hn X hr h
  · exact bx_a1r0_f8 hn X hr h
  · exact bx_a1r0_f9 hn X hr h

private lemma cov_11 : cvL [18452, 16914, 16916, 6180, 18468, 16920, 65521, 61951, 19791, 65423, 10228, 43039, 61999, 43055, 12280, 39160, 19960, 45823, 54527, 10226, 47282, 19890, 62031, 47183, 6164] = true := by decide +kernel

private lemma lay_11 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e = n - 3) : False := by
  obtain ⟨M, hM, h⟩ := cvL_ok cov_11 (lt_lt2 (b x) (2 * (1) + 2) (2 * (4) + 2)) (lt_lt2 (b y) (2 * (1) + 2) (2 * (4) + 2)) (lt_lt2 (b x') (2 * (4 - 1) + 2) (2 * (e - 1) + 2)) (lt_lt2 (b y') (2 * (4 - 1) + 2) (2 * (e - 1) + 2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx_a1r1C hn X hr h
  · exact bx_a1r1_1012n hn X hr h
  · exact bx_a1r1_2012n hn X hr h
  · exact bx_a1r1_2130 hn X hr h
  · exact bx_a1r1_2132 hn X hr h
  · exact bx_a1r1_3012 hn X hr h
  · exact bx_a1r1_f0 hn X hr h
  · exact bx_a1r1_f1 hn X hr h
  · exact bx_a1r1_f10 hn X hr h
  · exact bx_a1r1_f11 hn X hr h
  · exact bx_a1r1_f12 hn X hr h
  · exact bx_a1r1_f14 hn X hr h
  · exact bx_a1r1_f15 hn X hr h
  · exact bx_a1r1_f16 hn X hr h
  · exact bx_a1r1_f17 hn X hr h
  · exact bx_a1r1_f18 hn X hr h
  · exact bx_a1r1_f19 hn X hr h
  · exact bx_a1r1_f2 hn X hr h
  · exact bx_a1r1_f3 hn X hr h
  · exact bx_a1r1_f4 hn X hr h
  · exact bx_a1r1_f5 hn X hr h
  · exact bx_a1r1_f6 hn X hr h
  · exact bx_a1r1_f8 hn X hr h
  · exact bx_a1r1_f9 hn X hr h
  · exact bx_a1r1_h7 hn X hr h

private lemma cov_12 : cvL [16914, 6210, 18498, 16916, 18452, 6180, 18468, 16920, 65521, 61951, 65423, 10228, 43039, 18404, 43055, 12280, 39160, 19960, 45823, 54527, 10226, 47282, 19890, 65323, 62031, 43087, 6164, 22605] = true := by decide +kernel

private lemma lay_12 (hn : 10 ≤ n)
    (X : Cx n N d b 1 4 e x y x' y') (hr : e + 1 < n - 2) : False := by
  obtain ⟨M, hM, h⟩ := cvL_ok cov_12 (lt_lt2 (b x) (2 * (1) + 2) (2 * (4) + 2)) (lt_lt2 (b y) (2 * (1) + 2) (2 * (4) + 2)) (lt_lt2 (b x') (2 * (4 - 1) + 2) (2 * (e - 1) + 2)) (lt_lt2 (b y') (2 * (4 - 1) + 2) (2 * (e - 1) + 2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx_a1r2_1012 hn X hr h
  · exact bx_a1r2_1230 hn X hr h
  · exact bx_a1r2_1232 hn X hr h
  · exact bx_a1r2_2012 hn X hr h
  · exact bx_a1r2_2032 hn X hr h
  · exact bx_a1r2_2130 hn X hr h
  · exact bx_a1r2_2132 hn X hr h
  · exact bx_a1r2_3012 hn X hr h
  · exact bx_a1r2_f0 hn X hr h
  · exact bx_a1r2_f1 hn X hr h
  · exact bx_a1r2_f10 hn X hr h
  · exact bx_a1r2_f11 hn X hr h
  · exact bx_a1r2_f13 hn X hr h
  · exact bx_a1r2_f14 hn X hr h
  · exact bx_a1r2_f15 hn X hr h
  · exact bx_a1r2_f17 hn X hr h
  · exact bx_a1r2_f18 hn X hr h
  · exact bx_a1r2_f19 hn X hr h
  · exact bx_a1r2_f2 hn X hr h
  · exact bx_a1r2_f3 hn X hr h
  · exact bx_a1r2_f4 hn X hr h
  · exact bx_a1r2_f5 hn X hr h
  · exact bx_a1r2_f6 hn X hr h
  · exact bx_a1r2_f7 hn X hr h
  · exact bx_a1r2_f8 hn X hr h
  · exact bx_a1r2_f9 hn X hr h
  · exact bx_a1r2_h7 hn X hr h
  · exact bx_a1r2_h9 hn X hr h

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e ha hc hce hen hem full x y x' y' hxy hxy'
  subst hc
  have X : Cx n N d b a (a + 3) e x y x' y' :=
    ⟨bd, rev, tri, anti, isl, fit, ⟨by omega, hce⟩, hen, fun s u v k g1 g2 g3 g4 g5 g6 g7 => full s u v k g1 g2 g3 g4 g5 g6 g7, hxy, hxy'⟩
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rcases (show e = n - 2 ∨ e = n - 3 ∨ e + 1 < n - 2 by omega) with hr | hr | hr
    · exact lay_00 hn X hr
    · exact lay_01 hn X hr
    · exact lay_02 hn X hr
  · rcases (show e = n - 2 ∨ e = n - 3 ∨ e + 1 < n - 2 by omega) with hr | hr | hr
    · exact lay_10 hn X hr
    · exact lay_11 hn X hr
    · exact lay_12 hn X hr
