import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1

-- Credit: @JasonZhu314
-- Credit: @bigdegenenergy for the rooted checker, its soundness proof, and the parent tables.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fe81623e3d2fda04332e5fbd04428e34b775190/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H4.R1.H2.R1.H3.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fe81623e3d2fda04332e5fbd04428e34b775190/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H4.R1.H2.R1.H3.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381281 (H1 encoding)
-- The source lists select T18 positions 1866 through 3100.
-- For each parent graph the bits index all possible new neighbourhoods.
-- Each bit has a pattern witness, a violated premise, or a table isomorphism.
-- The kernel checks the coverage and the ordered list of parents separately.

namespace OMA.Extension1182F

open SimpleGraph Finset

private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private theorem edgeBit_symm (p i j : ℕ) : edgeBit p i j = edgeBit p j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [edgeBit, max_comm i j, min_comm i j, h1, h2]

private theorem edgeBit_self (p i : ℕ) : edgeBit p i i = false := by simp [edgeBit]

private def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

private theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have e : tb m n = Nat.beq (m >>> n % 2) 1 := rfl
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

private noncomputable def lorB (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.lor (f n) ih) N

private noncomputable def allB (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) N

private noncomputable def lorL (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

private noncomputable def fc {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

private theorem fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

private theorem lorb {a b s : ℕ} (h : (Nat.lor a b).testBit s = true) :
    a.testBit s = true ∨ b.testBit s = true := by
  have h' : (a ||| b).testBit s = true := h
  rwa [Nat.testBit_or, Bool.or_eq_true] at h'

private theorem landb {a b s : ℕ} (h : (Nat.land a b).testBit s = true) :
    a.testBit s = true ∧ b.testBit s = true := by
  have h' : (a &&& b).testBit s = true := h
  rwa [Nat.testBit_and, Bool.and_eq_true] at h'

private theorem lorB_spec {f : ℕ → ℕ} {N s : ℕ} :
    (lorB f N).testBit s = true ↔ ∃ n < N, (f n).testBit s = true := by
  induction N with
  | zero => simp [lorB]
  | succ n ih =>
    have e : lorB f (n + 1) = f n ||| lorB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases h : a = n
      · exact Or.inl (h ▸ c)
      · exact Or.inr ⟨a, by omega, c⟩

private theorem allB_spec {f : ℕ → Bool} {N : ℕ} (h : allB f N = true) : ∀ n < N, f n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ n ih =>
    have e : allB f (n + 1) = (f n && allB f n) := rfl
    rw [e, Bool.and_eq_true] at h
    intro a ha
    by_cases h' : a = n
    · exact h' ▸ h.1
    · exact ih h.2 a (by omega)

private theorem lorL_spec {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : (lorL f l).testBit s = true) :
    ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons a t ih =>
    rcases lorb (show (Nat.lor (f a) (lorL f t)).testBit s = true from h) with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hh⟩ := ih h
      exact ⟨b, by simp [hb], hh⟩

private theorem condb {c : Bool} {x s : ℕ} (h : (cond c x 0).testBit s = true) :
    c = true ∧ x.testBit s = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem one_bit (u v : ℕ) : (Nat.shiftLeft 1 u).testBit v = decide (u = v) := by
  change (1 <<< u).testBit v = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

/-- Force the values `f 0, ..., f (k-1)` to literals and pass their list on. -/
private noncomputable def mk (f : ℕ → ℕ) (k : ℕ) (c : List ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) c (fun n ih l => fc (f n) (fun x => ih (x :: l))) k []

private theorem mk_eq (f : ℕ → ℕ) (k : ℕ) (c : List ℕ → Bool) : mk f k c = c ((List.range k).map f) := by
  have go : ∀ (k : ℕ) (l : List ℕ),
      Nat.rec (motive := fun _ => List ℕ → Bool) c (fun n ih l => fc (f n) (fun x => ih (x :: l))) k l =
        c ((List.range k).map f ++ l) := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      change fc (f k) _ = _
      rw [fc_eq, ih, List.range_succ, List.map_append, List.append_assoc]
      rfl
  have := go k []
  rw [List.append_nil] at this
  exact this

private theorem getD_map {f : ℕ → ℕ} {k u : ℕ} (h : u < k) : ((List.range k).map f).getD u 0 = f u := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ### Sets of neighbourhoods as numbers with 2^k bits -/

private def full (k : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1

private theorem full_bit (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  have e : full k = 2 ^ (2 ^ k) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]

private noncomputable def fX (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
      (fc (ih u) (fun x => Nat.lor x (Nat.shiftLeft x (Nat.pow 2 k))))) k

private noncomputable def fY (k u : ℕ) : ℕ := Nat.xor (full k) (fX k u)

/-- Sets whose part inside `M` has at least `t` elements. -/
private noncomputable def fC (M k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun t => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) t)
    (fun k ih t => cond (tb M k)
      (Nat.rec (motive := fun _ => ℕ) (full (Nat.succ k))
        (fun a _ => Nat.lor (ih (Nat.succ a)) (Nat.shiftLeft (ih a) (Nat.pow 2 k))) t)
      (fc (ih t) (fun x => Nat.lor x (Nat.shiftLeft x (Nat.pow 2 k))))) k

private theorem shl_bit {x k s : ℕ} (h : (Nat.shiftLeft x (Nat.pow 2 k)).testBit s = true) :
    ∃ d, s = 2 ^ k + d ∧ x.testBit d = true := by
  change (x <<< (2 ^ k)).testBit s = true at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨s - 2 ^ k, by omega, h.2⟩

private theorem lt_of_bit {d k u : ℕ} (hd : d < 2 ^ k) (h : d.testBit u = true) : u < k := by
  by_contra hh
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (not_lt.mp hh)))
  rw [this] at h
  exact Bool.noConfusion h

private theorem fX_succ (k u : ℕ) : fX (k + 1) u = cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
    (Nat.lor (fX k u) (Nat.shiftLeft (fX k u) (Nat.pow 2 k))) := by
  change cond _ _ (fc (fX k u) _) = _
  rw [fc_eq]

private theorem fX_bit (k : ℕ) : ∀ u < k, ∀ s, (fX k u).testBit s = true ↔ s < 2 ^ k ∧ s.testBit u = true := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu s
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [fX_succ]
    cases hb : Nat.beq u k with
    | true =>
      have := Nat.eq_of_beq_eq_true hb
      subst this
      constructor
      · intro h
        obtain ⟨d, rfl, hd⟩ := shl_bit h
        rw [full_bit, decide_eq_true_eq] at hd
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
        rfl
      · rintro ⟨h1, h2⟩
        have ge : 2 ^ u ≤ s := Nat.ge_two_pow_of_testBit h2
        change (full u <<< (2 ^ u)).testBit s = true
        rw [Nat.testBit_shiftLeft, full_bit]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    | false =>
      have ne := Nat.ne_of_beq_eq_false hb
      have lt : u < k := by omega
      change (Nat.lor _ _).testBit s = true ↔ _
      constructor
      · intro h
        rcases lorb h with h | h
        · obtain ⟨a, c⟩ := (ih u lt s).mp h
          exact ⟨by omega, c⟩
        · obtain ⟨d, rfl, hd⟩ := shl_bit h
          obtain ⟨a, c⟩ := (ih u lt d).mp hd
          exact ⟨by omega, by rw [Nat.testBit_two_pow_add_gt lt]; exact c⟩
      · rintro ⟨h1, h2⟩
        change (fX k u ||| fX k u <<< (2 ^ k)).testBit s = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        by_cases hs : s < 2 ^ k
        · exact Or.inl ((ih u lt s).mpr ⟨hs, h2⟩)
        · right
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, (ih u lt _).mpr ⟨by omega, ?_⟩⟩
          have e : s = 2 ^ k + (s - 2 ^ k) := by omega
          rw [e, Nat.testBit_two_pow_add_gt lt] at h2
          exact h2

private theorem fY_bit {k u s : ℕ} (hu : u < k) (h : (fY k u).testBit s = true) : s.testBit u = false := by
  have h' : (full k ^^^ fX k u).testBit s = true := h
  rw [Nat.testBit_xor, full_bit] at h'
  by_contra hh
  rw [Bool.not_eq_false] at hh
  by_cases hs : s < 2 ^ k
  · rw [(fX_bit k u hu s).mpr ⟨hs, hh⟩] at h'
    simp [hs] at h'
  · have : (fX k u).testBit s = false := by
      by_contra h2
      rw [Bool.not_eq_false] at h2
      exact hs ((fX_bit k u hu s).mp h2).1
    rw [this] at h'
    simp [hs] at h'

/-- Number of elements below `k` of the set `f` that lie in `M`. -/
private def cn (M : ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cn M f k + (if (M.testBit k && f k) = true then 1 else 0)

private theorem cn_congr {M : ℕ} {f g : ℕ → Bool} {k : ℕ} (h : ∀ i < k, f i = g i) : cn M f k = cn M g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cn]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem fC_spec (M k : ℕ) : ∀ t s, (fC M k t).testBit s = true → s < 2 ^ k ∧ t ≤ cn M s.testBit k := by
  induction k with
  | zero =>
    intro t s h
    cases t with
    | zero =>
      have e : fC M 0 0 = full 0 := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC M 0 (t + 1) = 0 := rfl
      simp [e] at h
  | succ k ih =>
    intro t s h
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have up : ∀ d, cn M (2 ^ k + d).testBit k = cn M d.testBit k := fun d =>
      cn_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
    have top : ∀ d, d < 2 ^ k → (2 ^ k + d).testBit k = true := fun d hd => by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]; rfl
    cases hM : tb M k with
    | false =>
      have e : fC M (k + 1) t = Nat.lor (fC M k t) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
        change cond (tb M k) _ (fc (fC M k t) _) = _
        rw [hM, fc_eq]
        rfl
      rw [e] at h
      rcases lorb h with h | h
      · obtain ⟨a, c⟩ := ih _ _ h
        exact ⟨by omega, by simp only [cn]; omega⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, c⟩ := ih _ _ hd
        exact ⟨by omega, by simp only [cn, up]; omega⟩
    | true =>
      cases t with
      | zero =>
        have e : fC M (k + 1) 0 = full (k + 1) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e, full_bit, decide_eq_true_eq] at h
        exact ⟨h, by omega⟩
      | succ t =>
        have e : fC M (k + 1) (t + 1) = Nat.lor (fC M k (t + 1)) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e] at h
        rcases lorb h with h | h
        · obtain ⟨a, c⟩ := ih _ _ h
          exact ⟨by omega, by simp only [cn]; omega⟩
        · obtain ⟨d, rfl, hd⟩ := shl_bit h
          obtain ⟨a, c⟩ := ih _ _ hd
          refine ⟨by omega, ?_⟩
          simp only [cn, up, top d a, ← tb_eq M k, hM]
          simp only [Bool.and_self, if_true]
          omega

/-- Intersect `acc` with the members of `T` selected by the bits of `a`. -/
private noncomputable def sel (T : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun x _ ih a acc => fc (Nat.div a 2) (fun a' =>
      cond (Nat.beq (Nat.mod a 2) 1) (fc (Nat.land x acc) (fun z => ih a' z)) (ih a' acc))) T

private theorem sel_spec {s : ℕ} (T : List ℕ) : ∀ a acc, (sel T a acc).testBit s = true →
    acc.testBit s = true ∧ ∀ u < T.length, a.testBit u = true → (T.getD u 0).testBit s = true := by
  induction T with
  | nil => intro a acc h; exact ⟨h, fun u hu => absurd hu (by simp)⟩
  | cons x T ih =>
    intro a acc h
    have e : sel (x :: T) a acc =
        cond (Nat.beq (a % 2) 1) (sel T (a / 2) (Nat.land x acc)) (sel T (a / 2) acc) := by
      change fc (Nat.div a 2) (fun a' => cond (Nat.beq (Nat.mod a 2) 1)
        (fc (Nat.land x acc) (fun z => sel T a' z)) (sel T a' acc)) = _
      rw [fc_eq, fc_eq]
      rfl
    rw [e] at h
    have b0 : a.testBit 0 = Nat.beq (a % 2) 1 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> rfl
    have rest : ∀ {P : Prop} {acc' : ℕ}, (sel T (a / 2) acc').testBit s = true →
        (acc'.testBit s = true → acc.testBit s = true ∧ (a.testBit 0 = true → x.testBit s = true)) →
        acc.testBit s = true ∧ ∀ u < (x :: T).length, a.testBit u = true →
          ((x :: T).getD u 0).testBit s = true := by
      intro _ acc' h1 h2
      obtain ⟨c, d⟩ := ih _ _ h1
      refine ⟨(h2 c).1, fun u hu hh => ?_⟩
      cases u with
      | zero => exact (h2 c).2 hh
      | succ u =>
        rw [List.getD_cons_succ]
        refine d u (by simpa using hu) ?_
        rwa [Nat.testBit_succ] at hh
    cases hb : Nat.beq (a % 2) 1 with
    | true =>
      rw [hb] at h
      exact rest (P := True) h (fun c => ⟨(landb c).2, fun _ => (landb c).1⟩)
    | false =>
      rw [hb] at h
      exact rest (P := True) h (fun c => ⟨c, fun hh => by rw [b0, hb] at hh; exact Bool.noConfusion hh⟩)


private def wt (b W i : ℕ) : ℕ := if i < b then W else 1


/-- Number form of the key of a vertex set. -/
private def ky (b W : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ :=
  W * cn (2 ^ b - 1) f k + cn (2 ^ 32 - 2 ^ b) f k

private theorem ky_eq {b W : ℕ} (f : ℕ → Bool) : ∀ k ≤ 32, b ≤ 32 →
    ky b W f k = ∑ y : Fin k, if f y.val = true then wt b W y.val else 0 := by
  intro k
  induction k with
  | zero => intro _ _; simp [ky, cn]
  | succ k ih =>
    intro hk hb
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega) hb]
    have h1 : (2 ^ b - 1).testBit k = decide (k < b) := Nat.testBit_two_pow_sub_one b k
    have h2 : (2 ^ 32 - 2 ^ b).testBit k = decide (¬ k < b) := by
      have e : 2 ^ 32 - 2 ^ b = 2 ^ b * (2 ^ (32 - b) - 1) := by
        rw [Nat.mul_sub, ← pow_add, mul_one]; congr 2; omega
      rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
      by_cases hh : k < b
      · simp [hh, not_le.mpr hh]
      · have : k - b < 32 - b := by omega
        simp [hh, this, not_lt.mp hh]
    unfold ky
    simp only [cn, h1, h2, wt]
    by_cases hh : k < b <;> cases f k <;> simp [hh] <;> ring

/-- The graph `p` with a new vertex `k` joined to `s`; the edges inside `s` are removed. -/
private def exb (p s k i j : ℕ) : Bool :=
  if i = j then false else if i = k then s.testBit j else if j = k then s.testBit i
  else edgeBit p i j && !(s.testBit i && s.testBit j)


private def St (b W : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < b ↔ j < b) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true) →
    (∀ v, b ≤ v → v < k → s.testBit v = false → ky b W s.testBit k ≤ ky b W (edgeBit p v) k) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → ¬ (i < b ∧ j < b) → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) →
    (∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < b ↔ x.val < b) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val)



/-! ### The kernel checker -/

private noncomputable def mat (k p : ℕ) : ℕ :=
  lorB (fun i => lorB (fun j => cond (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j))
    (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 i) j)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 j) i))) 0) i) k

private theorem tri_bit {p i j : ℕ} (h : j < i) :
    tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j) = edgeBit p i j := by
  have ne : (i != j) = true := bne_iff_ne.mpr (by omega)
  rw [tb_eq, edgeBit, ne, Nat.max_eq_left h.le, Nat.min_eq_right h.le, Bool.true_and]
  rfl

private theorem mat_bit {k p i j : ℕ} (hi : i < k) (hj : j < k) (hk : k ≤ 32) :
    (mat k p).testBit (32 * i + j) = edgeBit p i j := by
  apply Bool.eq_iff_iff.mpr
  unfold mat
  rw [lorB_spec]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨c, hc, h⟩ := lorB_spec.mp h
    obtain ⟨h1, h2⟩ := condb h
    rw [tri_bit hc] at h1
    rcases lorb h2 with h | h
    · rw [one_bit, decide_eq_true_eq] at h
      change 32 * a + c = _ at h
      have e1 : a = i := by omega
      have e2 : c = j := by omega
      rwa [e1, e2] at h1
    · rw [one_bit, decide_eq_true_eq] at h
      change 32 * c + a = _ at h
      have e1 : c = i := by omega
      have e2 : a = j := by omega
      rw [e1, e2, edgeBit_symm] at h1
      exact h1
  · intro h
    rcases lt_trichotomy i j with lt | e | lt
    · refine ⟨j, hj, lorB_spec.mpr ⟨i, lt, ?_⟩⟩
      rw [tri_bit lt, edgeBit_symm, h]
      change (_ ||| Nat.shiftLeft 1 (32 * i + j)).testBit _ = true
      rw [Nat.testBit_or, one_bit, one_bit]
      simp
    · rw [e, edgeBit_self] at h
      exact Bool.noConfusion h
    · refine ⟨i, hi, lorB_spec.mpr ⟨j, lt, ?_⟩⟩
      rw [tri_bit lt, h]
      change (Nat.shiftLeft 1 (32 * i + j) ||| _).testBit _ = true
      rw [Nat.testBit_or, one_bit]
      simp

private def rr (m v : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 32 v)) 4294967296

private theorem rr_bit {k p i j : ℕ} (hi : i < k) (hj : j < k) (hk : k ≤ 32) :
    (rr (mat k p) i).testBit j = edgeBit p i j := by
  have e : rr (mat k p) i = (mat k p >>> (32 * i)) % 2 ^ 32 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mat_bit hi hj hk]
  have : j < 32 := by omega
  simp [this]

private noncomputable def cr (M w k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => cond (and (tb M i) (tb w i)) (Nat.succ ih) ih) k

private theorem cr_eq (M w k : ℕ) : cr M w k = cn M w.testBit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : cr M w (k + 1) = cond (tb M k && tb w k) (cr M w k + 1) (cr M w k) := rfl
    rw [e, ih, tb_eq, tb_eq, cn]
    cases (M.testBit k && w.testBit k) <;> simp

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 5 i)) 32

private noncomputable def okF (k w N : ℕ) : Bool :=
  allB (fun i => and (Nat.ble (nib w i) k) (allB (fun j => not (Nat.beq (nib w i) (nib w j))) i)) N

private theorem okF_spec {k w N : ℕ} (h : okF k w N = true) :
    ∃ f : Fin N ↪ Fin (k + 1), ∀ i, (f i).val = nib w i.val := by
  have hh := allB_spec h
  have le (i : Fin N) : nib w i.val < k + 1 := by
    have := hh i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1)
  have ne (i j : ℕ) (hi : i < N) (hj : j < i) : nib w i ≠ nib w j := by
    have := hh i hi
    rw [Bool.and_eq_true] at this
    have := allB_spec this.2 j hj
    intro e
    rw [e] at this
    simp at this
  refine ⟨⟨fun i => ⟨nib w i.val, le i⟩, ?_⟩, fun _ => rfl⟩
  intro i j e
  have e' : nib w i.val = nib w j.val := congrArg Fin.val e
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact (ne _ _ j.isLt h1 e'.symm).elim
  · exact Fin.ext h1
  · exact (ne _ _ i.isLt h1 e').elim

private def con (m k x y : ℕ) : ℕ :=
  cond (Nat.beq x k) (Nat.shiftLeft 1 (Nat.add 32 y)) (cond (Nat.beq y k) (Nat.shiftLeft 1 (Nat.add 32 x))
    (cond (tb m (Nat.add (Nat.mul 32 x) y)) (Nat.lor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)) 0))

private def g0 (X : List ℕ) (u : ℕ) : ℕ := X.getD u 0

private noncomputable def pE (F : List (ℕ × ℕ)) (k m : ℕ) (X Y : List ℕ) (U t : ℕ) : ℕ :=
  fc (Nat.mod t 32) (fun x => fc (Nat.div t 32) (fun w =>
    fc (F.getD x (0, 0)).1 (fun n => fc (F.getD x (0, 0)).2 (fun q =>
    cond (and (Nat.ble (Nat.succ x) F.length) (okF k w n))
      (fc (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) 0
          (con m k (nib w i) (nib w j))) i) n)
        (fun c => sel X (Nat.mod c 4294967296) (sel Y (Nat.shiftRight c 32) U))) 0))))

/-- Refutations by saturation, domination, twins and the minimal key. -/
private noncomputable def pM (b W k m M1 M2 : ℕ) (X Y C D : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 4) (fun a => fc (Nat.mod (Nat.div t 4) 32) (fun i => fc (Nat.div (Nat.div t 4) 32) (fun j =>
    cond (Nat.ble (Nat.succ i) k)
      (cond (Nat.beq a 0)
        (cond (and (Nat.ble (Nat.succ j) k) (and (not (Nat.beq i j))
            (and (not (and (Nat.ble (Nat.succ i) b) (Nat.ble (Nat.succ j) b)))
              (not (tb m (Nat.add (Nat.mul 32 i) j))))))
          (Nat.land (g0 X i) (sel X (Nat.land (rr m i) (rr m j)) (g0 Y j))) 0)
      (cond (Nat.beq a 1) (sel Y (rr m i) (g0 Y i))
      (cond (Nat.beq a 2)
        (cond (and (Nat.ble (Nat.succ (Nat.succ i)) k) (and (not (Nat.beq (Nat.succ i) b))
            (Nat.beq (rr m i) (rr m (Nat.succ i)))))
          (Nat.land (g0 X (Nat.succ i)) (g0 Y i)) 0)
        (cond (and (Nat.ble b i) (Nat.ble (Nat.succ (Nat.add (Nat.mul W (cr M1 (rr m i) k))
            (cr M2 (rr m i) k))) (Nat.add (Nat.mul W (Nat.mod j 32)) (Nat.div j 32))))
          (Nat.land (g0 Y i) (Nat.land (g0 C (Nat.mod j 32)) (g0 D (Nat.div j 32)))) 0)))) 0)))

private def bq (a b : Bool) : Bool := cond a b (not b)

private theorem bq_eq {a b : Bool} (h : bq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- An edge of the extended graph for positions `j < i`. -/
private def ex (m s k i j : ℕ) : Bool :=
  cond (Nat.beq i k) (tb s j) (and (tb m (Nat.add (Nat.mul 32 i) j)) (not (and (tb s i) (tb s j))))

private noncomputable def pI (b k m : ℕ) (A : List ℕ) (len t : ℕ) : ℕ :=
  fc (Nat.mod t 2097152) (fun s => fc (Nat.mod (Nat.div t 2097152) 8192) (fun x =>
    fc (Nat.div (Nat.div t 2097152) 8192) (fun w => fc (g0 A x) (fun c =>
      cond (and (Nat.ble (Nat.succ x) len) (and (okF k w (Nat.succ k))
        (allB (fun i => and (bq (Nat.ble (Nat.succ (nib w i)) b) (Nat.ble (Nat.succ i) b))
          (allB (fun j => bq (ex m s k i j) (edgeBit c (nib w i) (nib w j))) i)) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private theorem exb_symm (p s k i j : ℕ) : exb p s k i j = exb p s k j i := by
  unfold exb
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), edgeBit_symm p i j, Bool.and_comm (s.testBit i)]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]

private theorem ex_eq {k p s i j : ℕ} (hk : k ≤ 32) (hi : i < k + 1) (hj : j < i) :
    exb p s k i j = ex (mat k p) s k i j := by
  unfold exb ex
  rw [if_neg (by omega : i ≠ j), if_neg (by omega : j ≠ k)]
  cases hb : Nat.beq i k with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true hb), cond_true, tb_eq]
  | false =>
    have := Nat.ne_of_beq_eq_false hb
    rw [if_neg this, cond_false, tb_eq, tb_eq, tb_eq]
    change _ = ((mat k p).testBit (32 * i + j) && _)
    rw [mat_bit (by omega) (by omega) hk]

private theorem g0_spec {f : ℕ → ℕ} {n u s : ℕ} (h : (g0 ((List.range n).map f) u).testBit s = true) :
    u < n ∧ (f u).testBit s = true := by
  by_cases hu : u < n
  · rw [g0, getD_map hu] at h; exact ⟨hu, h⟩
  · rw [g0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hu)] at h
    simp at h

private theorem pE_sound {F : List (ℕ × ℕ)} {k p s t : ℕ} (hk : k ≤ 31)
    (h : (pE F k (mat k p) ((List.range k).map (fX k)) ((List.range k).map (fY k)) (full k) t).testBit s = true) :
    ∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false := by
  unfold pE at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := condb h
  rw [Bool.and_eq_true] at h1
  obtain ⟨hx, hf⟩ := h1
  generalize Nat.mod t 32 = x at *
  generalize Nat.div t 32 = w at *
  have hx' : x < F.length := Nat.le_of_ble_eq_true hx
  have mem : F.getD x (0, 0) ∈ F := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  generalize F.getD x (0, 0) = c at *
  obtain ⟨n, q⟩ := c
  obtain ⟨f, ff⟩ := okF_spec hf
  refine ⟨(n, q), mem, f, ?_⟩
  obtain ⟨h3, sX⟩ := sel_spec _ _ _ h2
  obtain ⟨_, sY⟩ := sel_spec _ _ _ h3
  have key : ∀ i j : Fin n, j.val < i.val → edgeBit q i.val j.val = false →
      exb p s k (f i).val (f j).val = false := by
    intro i j lt hq
    have use (u : ℕ) (hu : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit u = true) :
        (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) 0
          (con (mat k p) k (nib w i) (nib w j))) i) n).testBit u = true := by
      refine lorB_spec.mpr ⟨i.val, i.isLt, lorB_spec.mpr ⟨j.val, lt, ?_⟩⟩
      rw [tri_bit lt, hq]
      exact hu
    have out (u : ℕ) (hu : u < k)
        (h : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit (32 + u) = true) : s.testBit u = false := by
      have := sY u (by simpa using hu) (by
        change (_ >>> 32).testBit u = true
        rw [Nat.testBit_shiftRight]
        exact use _ h)
      rw [getD_map hu] at this
      exact fY_bit hu this
    have inn (u : ℕ) (hu : u < k)
        (h : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit u = true) : s.testBit u = true := by
      have := sX u (by simpa using hu) (by
        change (_ % 2 ^ 32).testBit u = true
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, use _ h⟩)
      rw [getD_map hu] at this
      exact ((fX_bit k u hu s).mp this).2
    have ne : nib w i.val ≠ nib w j.val := by
      rw [← ff i, ← ff j]
      intro e
      have := f.injective (Fin.ext e)
      rw [this] at lt
      omega
    have xi : nib w i.val < k + 1 := ff i ▸ (f i).isLt
    have xj : nib w j.val < k + 1 := ff j ▸ (f j).isLt
    rw [ff i, ff j]
    generalize nib w i.val = x at *
    generalize nib w j.val = y at *
    unfold exb
    rw [if_neg ne]
    by_cases hx : x = k
    · rw [if_pos hx]
      refine out y (by omega) ?_
      unfold con
      rw [hx, Nat.beq_refl, cond_true, one_bit]
      exact decide_eq_true rfl
    · have bx : Nat.beq x k = false := by
        cases h : Nat.beq x k
        · rfl
        · exact (hx (Nat.eq_of_beq_eq_true h)).elim
      rw [if_neg hx]
      by_cases hy : y = k
      · rw [if_pos hy]
        refine out x (by omega) ?_
        unfold con
        rw [bx, cond_false, hy, Nat.beq_refl, cond_true, one_bit]
        exact decide_eq_true rfl
      · have yx : Nat.beq y k = false := by
          cases h : Nat.beq y k
          · rfl
          · exact (hy (Nat.eq_of_beq_eq_true h)).elim
        rw [if_neg hy]
        cases he : edgeBit p x y with
        | false => rfl
        | true =>
          have e : tb (mat k p) (Nat.add (Nat.mul 32 x) y) = true := by
            rw [tb_eq]
            change (mat k p).testBit (32 * x + y) = true
            rw [mat_bit (by omega) (by omega) (by omega)]
            exact he
          have c : con (mat k p) k x y = Nat.shiftLeft 1 x ||| Nat.shiftLeft 1 y := by
            unfold con
            rw [bx, yx, e]
            rfl
          rw [inn x (by omega) (by rw [c, Nat.testBit_or, one_bit]; simp),
            inn y (by omega) (by rw [c, Nat.testBit_or, one_bit, one_bit]; simp)]
          rfl
  intro i j ne hq
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [exb_symm]
    exact key j i lt (by rw [edgeBit_symm]; exact hq)
  · exact key i j lt hq

private theorem pI_sound {b k p s t : ℕ} {A : List ℕ} (hk : k ≤ 31)
    (h : (pI b k (mat k p) A A.length t).testBit s = true) :
    ∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < b ↔ x.val < b) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val := by
  unfold pI at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := condb h
  rw [one_bit, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 2097152) 8192 = x at *
  generalize Nat.div (Nat.div t 2097152) 8192 = w at *
  have hx' : x < A.length := Nat.le_of_ble_eq_true hx
  obtain ⟨f, ff⟩ := okF_spec hf
  have hb' : ∀ i : Fin (k + 1), _ := fun i => (Bool.and_eq_true _ _).mp (allB_spec hb i.val i.isLt)
  refine ⟨g0 A x, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_, ?_⟩
  · rw [g0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  · intro i
    change (f i).val < b ↔ _
    have := bq_eq (hb' i).1
    rw [ff i]
    constructor
    · intro h; exact Nat.le_of_ble_eq_true (this ▸ Nat.ble_eq_true_of_le h)
    · intro h; exact Nat.le_of_ble_eq_true (this.symm ▸ Nat.ble_eq_true_of_le h)
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        exb p s k i.val j.val = edgeBit (g0 A x) (f i).val (f j).val := by
      rw [ex_eq (by omega) i.isLt lt, ff i, ff j]
      exact bq_eq (allB_spec (hb' i).2 j.val lt)
    intro i j
    change _ = edgeBit (g0 A x) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [exb_symm, edgeBit_symm]
      exact key j i lt
    · rw [Fin.ext e, edgeBit_self]
      simp [exb]
    · exact key i j lt

private theorem pM_sound {b W k p s t : ℕ} (hb : b ≤ k) (hk : k ≤ 31)
    (h : (pM b W k (mat k p) (2 ^ b - 1) (2 ^ 32 - 2 ^ b) ((List.range k).map (fX k)) ((List.range k).map (fY k))
      ((List.range (b + 2)).map (fC (2 ^ b - 1) k)) ((List.range (k + 2)).map (fC (2 ^ 32 - 2 ^ b) k))
      t).testBit s = true)
    (ord : ∀ i j, i < j → j < k → (i < b ↔ j < b) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true)
    (key : ∀ v, b ≤ v → v < k → s.testBit v = false → ky b W s.testBit k ≤ ky b W (edgeBit p v) k)
    (mx : ∀ i j, i ≤ k → j ≤ k → i ≠ j → ¬ (i < b ∧ j < b) → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) : False := by
  unfold pM at h
  rw [fc_eq, fc_eq, fc_eq] at h
  generalize Nat.mod t 4 = a at *
  generalize Nat.mod (Nat.div t 4) 32 = i at *
  generalize Nat.div (Nat.div t 4) 32 = j at *
  obtain ⟨hi, h⟩ := condb h
  replace hi : i < k := Nat.le_of_ble_eq_true hi
  have xx : ∀ {u}, (g0 ((List.range k).map (fX k)) u).testBit s = true → s.testBit u = true := fun h =>
    ((fX_bit k _ (g0_spec h).1 s).mp (g0_spec h).2).2
  have yy : ∀ {u}, (g0 ((List.range k).map (fY k)) u).testBit s = true → s.testBit u = false := fun h =>
    fY_bit (g0_spec h).1 (g0_spec h).2
  have old : ∀ {u v}, u < k → v < k →
      exb p s k u v = (edgeBit p u v && !(s.testBit u && s.testBit v)) := by
    intro u v hu hv
    unfold exb
    by_cases e : u = v
    · subst e; simp [edgeBit_self]
    · rw [if_neg e, if_neg hu.ne, if_neg hv.ne]
  have new : ∀ {u}, u < k → exb p s k u k = s.testBit u := by
    intro u hu
    unfold exb
    rw [if_neg hu.ne, if_neg hu.ne, if_pos rfl]
  cases h0 : Nat.beq a 0 with
  | true =>
    rw [h0, cond_true] at h
    obtain ⟨c, h⟩ := condb h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have hj : j < k := Nat.le_of_ble_eq_true c1
    have ne : i ≠ j := Nat.ne_of_beq_eq_false c2
    have nb : ¬ (i < b ∧ j < b) := fun ⟨u, v⟩ => by
      rw [Nat.ble_eq_true_of_le (show Nat.succ i ≤ b from u), Nat.ble_eq_true_of_le (show Nat.succ j ≤ b from v)] at c3
      exact Bool.noConfusion c3
    have no : edgeBit p i j = false := by
      rw [← mat_bit hi hj (by omega), ← tb_eq]; exact c4
    obtain ⟨h1, h2⟩ := landb h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h2
    have si := xx h1
    have sj := yy h3
    obtain ⟨c, hc, e1, e2⟩ := mx i j hi.le hj.le ne nb (by rw [old hi hj, no]; rfl)
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · rw [old hi hc, si, Bool.and_eq_true] at e1
      rw [old hj hc, Bool.and_eq_true] at e2
      have := h4 c (by simpa using hc) (by
        change (rr (mat k p) i &&& rr (mat k p) j).testBit c = true
        rw [Nat.testBit_and, rr_bit hi hc (by omega), rr_bit hj hc (by omega), e1.1, e2.1]; rfl)
      rw [xx this] at e1
      exact Bool.noConfusion e1.2
    · rw [new hj, sj] at e2
      exact Bool.noConfusion e2
  | false =>
  rw [h0, cond_false] at h
  cases h1 : Nat.beq a 1 with
  | true =>
    rw [h1, cond_true] at h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h
    obtain ⟨c, hc, e1, e2⟩ := mx i k hi.le le_rfl hi.ne (by omega) (by rw [new hi]; exact yy h3)
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · rw [old hi hc, Bool.and_eq_true] at e1
      rw [exb_symm, new hc] at e2
      have := yy (h4 c (by simpa using hc) (by rw [rr_bit hi hc (by omega)]; exact e1.1))
      rw [this] at e2
      exact Bool.noConfusion e2
    · simp [exb] at e2
  | false =>
  rw [h1, cond_false] at h
  cases h2 : Nat.beq a 2 with
  | true =>
    rw [h2, cond_true] at h
    obtain ⟨c, h⟩ := condb h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨c1, c2, c3⟩ := c
    have hj : i + 1 < k := Nat.le_of_ble_eq_true c1
    have nb : i + 1 ≠ b := Nat.ne_of_beq_eq_false c2
    have eq := Nat.eq_of_beq_eq_true c3
    obtain ⟨u, v⟩ := landb h
    have := ord i (i + 1) (by omega) hj (by omega) (fun c hc => by
      rw [← rr_bit hi hc (by omega), ← rr_bit hj hc (by omega), eq]) (xx u)
    rw [yy v] at this
    exact Bool.noConfusion this
  | false =>
  rw [h2, cond_false] at h
  obtain ⟨c, h⟩ := condb h
  rw [Bool.and_eq_true] at c
  have hbi : b ≤ i := Nat.le_of_ble_eq_true c.1
  have lt := Nat.le_of_ble_eq_true c.2
  rw [cr_eq, cr_eq] at lt
  obtain ⟨u, v⟩ := landb h
  obtain ⟨v, w⟩ := landb v
  have k1 := key i hbi hi (yy u)
  have k2 := (fC_spec _ _ _ _ (g0_spec v).2).2
  have k3 := (fC_spec _ _ _ _ (g0_spec w).2).2
  have r1 : ∀ M, cn M (rr (mat k p) i).testBit k = cn M (edgeBit p i) k := fun M =>
    cn_congr (fun c hc => rr_bit hi hc (by omega))
  rw [r1, r1] at lt
  unfold ky at k1
  have k4 := Nat.mul_le_mul_left W k2
  change W * cn (2 ^ b - 1) (edgeBit p i) k + cn (2 ^ 32 - 2 ^ b) (edgeBit p i) k + 1 ≤
    W * (j % 32) + j / 32 at lt
  change W * (j % 32) ≤ _ at k4
  change j / 32 ≤ _ at k3
  omega

private noncomputable def one (b W k M1 M2 : ℕ) (F : List (ℕ × ℕ)) (A : List ℕ) (len : ℕ) (X Y C D : List ℕ)
    (U : ℕ) (d : ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  fc (mat k d.1) (fun m => Nat.beq (Nat.lor (lorL (pE F k m X Y U) d.2.1)
    (Nat.lor (lorL (pM b W k m M1 M2 X Y C D) d.2.2.1) (lorL (pI b k m A len) d.2.2.2))) U)

/-- One check for a batch of parent graphs; the bit tables are shared. -/
private noncomputable def bat (b W : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) : Bool :=
  fc (Nat.sub (Nat.pow 2 b) 1) (fun M1 => fc (Nat.sub (Nat.pow 2 32) (Nat.pow 2 b)) (fun M2 =>
  mk (fX k) k (fun X => mk (fY k) k (fun Y => mk (fC M1 k) (Nat.add b 2) (fun C => mk (fC M2 k) (Nat.add k 2) (fun D =>
  fc (full k) (fun U => fc A.length (fun len =>
    List.rec (motive := fun _ => Bool) true (fun d _ ih => and (one b W k M1 M2 F A len X Y C D U d) ih) ds))))))))

private theorem bat_ok {b W k : ℕ} {F : List (ℕ × ℕ)} {A : List ℕ} (hb : b ≤ k) (hk : k ≤ 31)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) (h : bat b W F k A ds = true) :
    ∀ p ∈ ds.map (fun d => d.1), St b W F k A p := by
  unfold bat at h
  rw [fc_eq, fc_eq, mk_eq, mk_eq, mk_eq, mk_eq, fc_eq, fc_eq] at h
  induction ds with
  | nil => intro p hp; simp at hp
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    intro p hp
    rw [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro s hs ord key mx
      unfold one at h1
      rw [fc_eq] at h1
      have hU := congrArg (fun x => x.testBit s) (Nat.eq_of_beq_eq_true h1)
      rw [full_bit, decide_eq_true hs] at hU
      rcases lorb hU with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inl (pE_sound hk h)
      rcases lorb h with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact (pM_sound hb hk h ord key mx).elim
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inr (pI_sound hk h)
    · exact ih h2 p hp

private theorem st_append {b W k : ℕ} {F : List (ℕ × ℕ)} {A l m : List ℕ} (h : ∀ p ∈ l, St b W F k A p)
    (g : ∀ p ∈ m, St b W F k A p) : ∀ p ∈ l ++ m, St b W F k A p := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

private def StQ (k : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  let w : ℕ → (ℕ → Bool) → ℕ := fun k f => ∑ i : Fin k, if f i.val = true then (if i.val < 8 then 32 else 1) else 0
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < 8 ↔ j < 8) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true) →
    (∀ v, 8 ≤ v → v < k → s.testBit v = false → w k s.testBit ≤ w k (edgeBit p v)) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → ¬ (i < 8 ∧ j < 8) → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) →
    (∃ c ∈ ([(11, 2286572151), (9, 0)] : List (ℕ × ℕ)), ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < 8 ↔ x.val < 8) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val)

private def patterns : List (ℕ × ℕ) := [(11, 2286572151), (9, 0)]

private theorem transfer {k : ℕ} {A L : List ℕ} (hk : k ≤ 31)
    (parents : List ℕ) (same : parents = L)
    (verified : ∀ p ∈ parents, St 8 32 patterns k A p) :
    ∀ p ∈ L, StQ k A p := by
  subst L
  intro p hp s hs twins weight common
  refine verified p hp s hs twins ?_ common
  intro v hv hlt off
  rw [ky_eq _ _ (by omega) (by decide), ky_eq _ _ (by omega) (by decide)]
  exact weight v hv hlt off

-- The three bytes of the header give the numbers of embeddings,
-- excluded neighbourhoods and relabellings. The decoder is untrusted.
private noncomputable def readFields (bits : ℕ) (decode : ℕ → ℕ) (count : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ rest q => fc (Nat.mod q (Nat.pow 2 bits))
      (fun v => decode v :: fc (Nat.shiftRight q bits) rest)) count

-- A relabelling preserves the two vertex classes. Its first eight
-- images use three bits each. The remaining offsets use four each.
private noncomputable def asPermutation (k packed : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i prev =>
    Nat.lor prev (Nat.shiftLeft
      (cond (Nat.ble i 7)
        (Nat.mod (Nat.shiftRight packed (Nat.mul 3 i)) 8)
        (Nat.add 8 (Nat.mod (Nat.shiftRight packed (Nat.sub (Nat.mul 4 i) 8)) 16)))
      (Nat.mul 5 i))) (Nat.succ k)

private noncomputable def relabel (k q : ℕ) : ℕ :=
  Nat.lor (Nat.mod q (Nat.pow 2 18))
    (Nat.lor (Nat.shiftLeft (Nat.mod (Nat.shiftRight q 18) 4096) 21)
      (Nat.shiftLeft (asPermutation k (Nat.shiftRight q 30)) 34))

-- The 390 different premise witnesses use a nine-bit index.
-- A witness occupies 15 bits in the dictionary. The soundness proof
-- checks every decoded witness against its own graph.
private def exclusionTable : ℕ := 0x2921d22fa457489e8e3d1bfa37746ce8a3d133848708fe11dc237846708be113c223838f070e0dfc1bb836f06ce0d7c1ab828f050e09fc13b825ecc8d95db2ab6546c91d921b23f6476c8dd919b22f6456c89d911b1c76386c6fd8ddb1b76366c6bd8d5b1a76346c51d8a1a333464e8add159a2af45568a9d151a247448688fd11da237446688bd115a2274446871d0e1a1bf437686dd0a388c0117822e045a08b0115822a045208a01138226044a0890111822204420880108820f041c0834106020b041408241040207040c081410202030404080410001f103e007b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003a207400e781cd0398072c0e501c90390071c0e301c50388070c0e101c1038006c40d801af035c06b00d581aa035206a00d381a6034a06900d181a2034206800c88190031e06380c6818b031406240c40187030c06140c20183030406040c0017102e005bc0b7016d02d805a80b4816802ce05980b2816402c605880b0816002a205400a7814e029a05300a581490290051c0a301450288050c0a10141028004c4098012f025c04b4096012b025404a00938126024a04900918122024204800888110021e0438086810c021604280848107020c041408201030204040408000f101e003bc07700ed01d803ac07500e901d0034406800cf019c033406600cb0194032406400b1016182c0057e0af015c02b405660ac015782ac05560aa015382a405460a8012382440486090011f823c047608e011b8234046608c0117822c045608a01138224044608800e381c4038607000df81bc037606e00db81b4036606c00d781ac0350069c0d201a00288050009e0138026804c009601280248048006200c0017802e005a00b0015802a005200a0008a01100210041008000f801e803c007400e401c0036006a00d00190031006000b8016802c005400a40140026004a009001100210040007400d0019002c00540090011001c00340050009000c00140010001

private def exclusion (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight exclusionTable (Nat.mul 15 i)) 32768

-- The two patterns need a single tag bit. Restore the five-bit header.
private def embeddingCode (v : ℕ) : ℕ :=
  Nat.add (Nat.mod v 2) (Nat.shiftLeft (Nat.shiftRight v 1) 5)

private noncomputable def unpackRow (k : ℕ) (row : ℕ × ℕ) :
    ℕ × List ℕ × List ℕ × List ℕ :=
  (row.1, fc (Nat.mod row.2 256) (fun a =>
    fc (Nat.mod (Nat.shiftRight row.2 8) 256) (fun b =>
    fc (Nat.mod (Nat.shiftRight row.2 16) 256) (fun c =>
    fc (Nat.shiftRight row.2 24) (fun q =>
    fc (Nat.shiftRight q (Nat.mul 56 a)) (fun r =>
      (readFields 56 embeddingCode a q, readFields 9 exclusion b r,
       readFields (Nat.add 26 (Nat.mul 4 k)) (relabel k) c
         (Nat.shiftRight r (Nat.mul 9 b)))))))))

-- A further byte counts the frequent embeddings. Ten bits per index
-- select their complete injection codes from this shared dictionary.
private def embeddingTable : ℕ := 0x1002538db27188010023315b2238e010403315b2238e008043315b2238e008043315a7938801040520dd2334e00804520dd2334e00804530e0793c800804628de794080080a418a476c0c008043311d279ca0204e230225940601002480cb2399e01040580c923bcc01040570cf223cc01040578cd2238e0188a408227940c0200a7309034b42010404315d21bce01048518227938c010403315d223ce01040620df22b8e0080e41890693ca01002678c9229dc0184c7102259388020022414c91c8e01002478cd22b8e020041494c81c8e00804339126520a0314e41856264800314e408163648400806520a27938c008066710b038a4008043315c793c80080a730a048ac600806239546944801040678cb2244e01040578cd2240e01040480cb23c4c010403311f271ca01040480cd22c4e008085189475c8c0304e0291435c840188a4081876c8c0290e6189816c80008062395866c88010460291876c8c010460395866c88010460399856c88008062291876c8c028ce2205866c80028ce2081866c88028ce2311816c800188e5081866c880188a7081866c880080c42896754860208666141209da028cc720a219340020402814d21bce020ca2081876c8c020022814d21bce028c8161852034e01040f195d281cc028cc4389816c80020c469140d09d80290c3389816c800104a43022793c6020ca6081876c8400805228de7718800808618987920a0284c72022393040184c71022592880208a730203920201040450cb239960188850820792cc0284e030a048c86020866594f2039400804438d46940a0284c320227938401880591c2f240c00806438966540a0080523106a81ca02002a115d259cc0081c818a3261d20208667941209e00080a438dc694440080873162393840384033161214480080cd38a4e41060188a4399816c80020ca2385866c800188859440d09d8008085399e394440080a4189e78c8c008085189074a8c0188877c0110964008043311074b0a0304e0189455c88008043311475a0a0290d138a5070060310e5185826c80020ca2081475c8c0290c7189816c800204a091c501c4c02044091cb01c4c0304e418a0594400304e32022594040104c42822793c60204c728e028c800104c5391e394400384510125070cc020c40614ed0c8c0384101125170cc020c02694ec0c8c038410291d2888c03841130dd2808a060c854b44a322400806489c5031640080a2391e6944602040581c5219a200808581c5219a2008045910d178ce0208a3081876c8c018885381866c8200808538a067c86008062291a7748c008046395846c860104063919268ca020cc5381425a0200804628e276488028a43785004c4c020ca6389816c800204c0395435c840080c428d475c84008086189475c8a04a14e8b1707c9a00808a289e659c6010410291d279cc0104c038de584880184a720a068c800080673120594440080a330a079448020c466141209d6018404814d2144e0080648144f31e40080a320a078c8c0184a020a078c8c0080d138e50708a020861614d202ce0180a23858694080188cb011ac91ca02900c309eb904601840591c9130a00080653920694440621691c950791a0208cb00e4c504a0188853018792c20184c71022592c80080879284f19560208a3385865c800184c51022792c80284e620223940401040339172618a00806639632140802841030df2890e01802530a0b89c8020cc128a2792c002846289c12240c0208a3381666482058883430cd2aa401888538166648201888508167648c00806638a25940800804580c91330e00806581c9230a2038cb1102507102038c5028251710200804438d86940a08c243701876bc208c00f3853260dc01840731212888a01040339112498a028c31010f2808c0204b200a2768cc0184879141011a2028c31110f2800c020412198b1688e008043311475c8a00806229207944c01888562cf2034c0100655064732c80184e5102068c88010061391465c8a02002c18972694c0208c70820593060104655024732c800806550a4732c800804339152594c008086395a374840188c5391e194000188c4385656480020c4562cf2034c01888b081a661ca02086562cf2034c010061291074c8c010061399054c88008043311074c8a0204c0389656486008086289676486008043399656488020ca2305475c800188a4399415c80008062395c69408018022395d23408018052094d0710e008066395d2140800806530a123b88030c8191c5003ca030ce520a0193c002840391890138e0080823162793860080c2292279386008092289a671c60188f2201e559820188d2081877948020ca63818282c2020ca73016283020080a638dc494040188a6381c48342028026389d281060080ae189a681c80284c0389c484860184a730224940402803010db271cc0080701164e510c028870391d2680c0080833162794040188808142e3c8c0204c0395838c84038643202062ac4020ca191851040e028870011b271cc0200c1395838bc400804490d072a8c0290c7081e384840200c128987928600806239a2594080080e66c08e13e400806638a2593c8018487316229400020cc281c0f09640080f210d66790a0204d210d87800a0204c028d87940402040638e50608a0184a730a04944004a142601a672e40080b038dd269880208665c41209d800806229147940c00804538e2693c80184e41020693ca0200d22898740460080721122651ca00808a2897161c60188b1301aa71c20188e5081a694480080e418966944a0080475448b28e40080f230a0459460188e643cae0364020405640f212cc0204c038d85848400808638d8584840200c13898584860188a6201c78c820184a7918502022028cf2005a68088028ce66c42e04240184c7202058c840314e4185e2944001041129872510e0188a63825171020188a730251690200808638a51614600808730a5159460288e3311a1944000807220a07514c00806590a063a8800805220e27514c09214d62c4f7012018886395818c8000805238d05518805a18f5488d889200805230e2551c800807220a07518a020871094f2580c018886385858c8000804690d253a880290c7101e38c82020cc70820594440310e5081e38c84008091389925986008043391468c8a028cc2385c4940000804331147944a05a18a7a44d892405a18a7c44d49240080b210da671c8062d41882044c9000806628a27940800807230a27510a0080913096a61c60080e428d669444018402810d239620080835c4ca132400806590a263a8800807228a2651c800807228a2751880310e5185e2944000805231470510e00805231471510e0080e59122332c4018487282269404062d04501e14c640080855c0ca132401041231471510e0080678104b3164028c463825071020080648184c396401047129147900c0310a71865178040080855a8d0132400809219590598e01848091c50344a0080f210d66810a0184a438226940405008192c502a1802040a3097261ca0080883096561c60080c5912033b040204f200a26594603041120dd2794e028cd2081c788880080e431563940407a60c6acc871e4008086289878a8606a1ca7c4ab48e404a14c6b80f59640188a7434cf03a40721aa7a4ac88e406a1cf5246b89640080b238d46408800804628d878c880188c773c2d04a20188858980e09e40080921896651ca00809228987518609212b629a17b8000804c39951596400805220d47414c0080448986c39640080912897261c600808731563944400808339a0593c40080868144e38e40080668144e39240080855c4ca13240184a239a249400018452214d0780e0184a63920294400204e3902262ac40080478906b3164030c871020f9142020cc538602944000808339a2593c403002f191cb408e020ca638981940001040e195b279cc01040f291b271cc0208a638e21940001040f391d2694c010460395c67c88008062395c67c8800804670cb2391e010061395c67c880780226a0c91adc0700226a069249e0080c4289e79386018885381c67a02018887315e193800304e3282249404018886395c193c0020402714f21bcc0304e520a038c80020c4f299d2400e0184c5392029440008085189c77c8c018887081a6938a018022399d2240a008047710ad30e400804720e26938a00804520cd289dc01040520cd289dc00806231207944a00804670c922a8e0188c708205934800804650cf2239a01040650cf2239a0184c51022793480680414b8c81c9403080391430690e00024f73503104010804728dc693c800804628da793c80100a120da7748c0080467147221da008047315c493460288e40820693860104c3282279348008045391a67486008043694f2238c010023694f2238c01848510207938c01002570cd23bc800804438e2693ca008085309c794460188853996193400080c418a476bca00804578cf2238c0080e418a466b8a0184c710225934800804638da5938800804620e0793ca0080a6189c79448008086189c793ca00804578cd2238e00804570cf223cc0284e62022392040188c708205938800804478cd22b8e0290e6189616480008086189e7938a00808618a07938a01040580cf223cc0314e4189014c800314e4189816c80008062399856c88028ce2305846c800204c028967548600804f195d281cc0310e028e029302008052191e7718a020405389ec81860184c51022792880188e5081e69408020022718b21a8e00804570c92320e0188867941209e0020ca2399816c800080e518a2694080188e6081e59408020ca2305876c800188c7291816c800188a4399e184800080a4189074c8c010061291475bcc0304e028d445c840080e6189455c880080e6291435c840080c7189455c880080c7291435c84028ce620a2194000314e4185826c80018885385465c800200c3385a5940400805220de7718a02040289cd21c0a020c41814d2044e020403814d213ce020023814d213ce00808530de7848403048590c11788e00804639604944600804530e2794080204a0399435c840290c3389415c800080c4189475c8a00808628d475c840204c028d475c8401040f39612710c010410391f2714c00808530a27940601046029167648c010460399656488008064814d2144e018402814d2244e0180a720a06930202846489c12140c01840591c5131200204a030d475c840204a038d465c8400806239166648a00804339172618a00804331167648a0080623962694080080653120794440208a339961648000806520a078c8c008064894f2140c0208a33856664800080f030e51708a0080c728dc494440184e4282269404038cd1005b0908a020ca23816664820184a6382245c040284e61822494040188a43056764800188a438166648201840581c9230a20184e0312058c840080433120b3b0a0184e0311455c8401040339512490c010460311475c8a010061315475c880188e5081c69408008087309a593060080853096793060200c138d65648402040c38972694c00808c289a659c60080ab1124c50cc010061395465c88008043315675488008043291475c8c008085734f213cc008087315e3934400808618967648a00808628d6764840314e4101c38c82010061391064c8a0290e6101c38c82010061395064c880310e5101c38c820290c7101c38c82008043395064c8800804339512490c010061311074c8a0080c418967648a0184e62822494040080a438d86940400806730a0593880104653022793880184e61020593c80204c328207938402024e115a141cc0080d210da571c80080522146e79cc0080d2189a571c80080522906e79cc0188f2081e559880200a73062393840080b2389c45186028c466c01209dc0188a6205c784800290c7081e39384010061315478b8802803020db271cc0280c1391c384840184c42822794040800a14b46a349c0188808182e3c8a0188869140e09e00080649444c2a8c0184c520a079440010460315478c8802841010db271c800806490a072a8c00808a3899159860188aa381d169820080863958384840204101157261cc0188a7311a19440008043399459448008062395469408028c4774810099a00807211207518a0080522154740cc0080444486c2a8c0080c538dc494040080658184e21e400806239945940805a18f5448d482400808628a3261c600808638a2860ca0314e3082048c84010460311478c8a010460391468c8a008062391468c8a02040728a32598600808638985944600805220e27418a0080523914640ca0080b210dc76988028c228180e21e400806428a27940c01009208e2641ca0188a6205c794400080912896a61c6018887081e6944a0288e3081a6944800804590e263a8800805220e2651ca00804489cab30e40288666c81109dc02003030d7261ca020403644f212cc00808638e50608a00808730e50588a018886385e5944002040a38992598a07a18e5a4cd89240080f220a065946028c52381d069820080c4395839404008086395839444028c46386517008028c4730651680802040638e51608a02040730e51588a00805228d6641c8020cd2081c77944020cb2081c7698405a18a7c84d89120184a620a0794400184a439a2294000188878940d30640080d2289e471c60080f2289e469860080e4289669446020ca638602944003002e189ea410a0080c53910373c4008047315a4938601040e395f2690c008045311c793c600808618a07934a00808e309af91c60188cf2018e91420780414a0cd1c9c0700414a08d1c9e00806520a07944c0188867941209dc02086f299d2400e020025389d2798603048590c10708e008062399c594080208039182f714e008092189a671ca01848610207938a030c2291caf04080080a7209a69386018886281879382008086709e53c860080ae309a491c6020cc51020e91c20188c4281ee91c20188a7201a6938200808628987938600808e3898591860290c7189e1944000804470cd22b4e00804568cf2238c00804530de793480680224a06a33dc0680224a06b339e0700224a06c3b5e00804468cb23bcc0288c408207934601040538db27188008085189c793cc00806720a26938a00804530e07938800804678c9229dc00804638dc593c80290c70812352040290e608163648400804520de7938c01040488cd23c0a0080a4399034c840204a038d064c8404a1ee8a9906c9604a1cf829916c9600804730dc592880080a730a048c860188e408206938a0080e418a26938a020c467941209e0008046910b078ce0200c728e0293420280c220de79342008086396039444020c41894f2040c0204068145219de008085189e7848c008085309e78486008085389e684860200a1189e7848c018885301876c82020ca6105475c800204c038d455c840080c438d455c8402040638d52588a00806681c4e21640384d100e50708a02841030df1910e00806229167648c020ca23996164800080a238e2694080188853056764800184068145221e20284e218226940803841030e51708a0188a408167648c00806731604944401840289c923160008067312058c8400804339112498a008062311475c8a008043395465c880184a7102068c8802040c18972694c02040b39592688c010061291475c8c010061399455c88008043399054c88010061315074c88010460311074c8a01046039166648a00804590cd0238e01888679c0d09640188a66c01209dc0080a6209c784860188a6081c784880188859180e09e0008087648481996018885648ea02cc018887305e594400290e6185e2940005a58f5408d406400806581c4d21a40080a66c85019dc00806690a053a88008086189878c8a00805228d07510c0080523114740ca028c2281c0d21a40080855c8d0130e05a18f5248d88240290e6185e2944000808628d87944400807220a27518a028c466c81009dc02003010d7261ca00809010d7261ca08040762cb11aa4080025628e91ae40188855c8d0030e00808628d878c84020cc538a2193c0008086389858ac6008087309658b0608a14b7480f0b1a00805219187518a018891094f2580c09216d628ee78920080a66c84f19dc0188a6081c794480080c5391c393c40080c4289077b8600804430d0773ca00804620d077b8a020c467941209dc0208667941209dc0284c33822494040188c53918193c000806620a07938a00808618a2793ca01040470cd22b4e01040570cd2234e00804570cd2234e0188a70822693c80188a60822793c801040478cd23b4a00804538dc66c8800804520dc7934c00804430de7940a0188c50820793880184c510227938800025183dc310401314e41896164800184e5102269388018886794f204220188a4081e7848c0290e6081836c840200268145219de0284c72022393c4008085389f281860080c7291c393c40104a73022493c60204c0189475c8a0080a730a2493c60184e520a068c800080a4189475c8c0080a4399435c840188a43856664800284e320a068c8000806538a26940800806438a26940a010460391465c8a00808b10da661ca008062311074c8a0204c038d6564840080877184d196402024e195a141cc028cc2385c48480028864740f2034c020cc50820794440188f2081a679480188f2301a479420204d010d87900a00804479cab30e4008043311478c8a00805220d07518a00808730965944600805238d06510a0188a66c81109dc00806690a253a8800808730d65944400807021547908c0200d23898540460621eb7248a89a40188a6438ef036400808752cd013240080865c85119d80184873020f91440080ef20a46594600808628de79444018886285e7944001888539a320bc0008087315e39384008086395c393c400804730dc5934801040468cb23bcc00804730de593880184e51022693c80080a4189e7848c0188c7291a192c0010460395666488008062395666488020ca2385666480008062399455c88008062391465c8a008043399455c88008062391064c8a008043291074c8c0184e51020693c80080a730da4940400806438a2693ca0080a36c0ca13a40200d218987404a0200265c84819d8020022648e81acc00807211207514c028c446c8d0038e05a18a7c80d891200808628d87940407a18b7248d89a4008086289879286028cf2081a68088020cd2101c77942020cb2101c7698200805228d875188018886381858ac2018887301658b020080b2209a671c601889208187598a0080b2309a471c600804578c923b8c0188c50818793c801002478cb2399c0188c5082079348008046395a493860001a73148310401184e41022693ca0188e50820693c80188873160194400080c728a0493c60184e51022694080184e22822694080080e628dc4940400804679c8d28e4028c44748f0034c0080923898f59860080a620dc7940400804339650510c00809238d90598a0310627c8b0038e0080b230d47408800805220d47594c0080862898794460188a63824f7102020cc538a0193c000804478cd23b4a02840381c52312202840489c5230e00188863960193c00080c428a0793c6010460391064c8a010460291074c8c0080c438d65648402848391810138e00806590a0732880080522914740cc0314e4185e29400008086530f012e4020cb2081a671c4018886081e7944a0080b220a0651c60080c7291a3938400806538a0693c80188e50820693880188853856664800184e410226940a008062291074c8c00806530a0793880080465488c28d000806481c4b316400805220d87518a0188920816661ca0188a73024f690201040478cb2399c01848510227938c0080c2391e59406008066396249404010460395465c88008062395465c88008062315475c88010460315074c88010460399054c880080d238944614600805228d07518805a18a7a40d89240080b2189c76988020cb2101a671c20080521916651ca0080cf28987910600804620de7938a010460315475c88008062395064c880080865c84819d800805230d07510a00808618987944a01888639581944000808638a4f614600808730a4f59460188b2201a671c20080c5391e394040184a6382249404010460291475c8c008062291475c8c008062399054c88008062315074c880002273148310401080a438de694040188857980c09e40188b2005c769880080923096551c6008092389855186010460395064c880188a77480f099a0188d2081c77948010460399455c880188b2005a671c800805230d6551c8018886081e7938a0080e41896693ca0080455a8c81b2400805219147594c0188b2201c769820284c32020793840080d23898551060080e428d6694040080b2189a671c80188e5081a693c800805220d6651ca0188e5311a193c00188a46c8cf038e0188857980e09e4008087189a6938a01888579c0d09a4008085648ea12cc0188b2081c769880080923096561c6008087315a3938400824418987328a00805228d6661c800809218987598a008244189663a8a0188a66c80f09dc00805238d8551880080865c84a19d8020ca66c80f09dc00809210d6661ca0188c5391c193c000809210d87598a0188b2081a671c80080922898759860080922896661c60080921896661ca0002473148310401001073148310401

private def frequent (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight embeddingTable (Nat.mul 60 i)) (Nat.pow 2 60)

private noncomputable def expand (k : ℕ) (row : ℕ × ℕ) :
    ℕ × List ℕ × List ℕ × List ℕ :=
  let n := Nat.mod row.2 256
  let v := Nat.shiftRight row.2 8
  let rest := unpackRow k (row.1, Nat.shiftRight v (Nat.mul 10 n))
  (row.1, readFields 10 frequent n v ++ rest.2.1, rest.2.2)

private abbrev Rows := List (ℕ × ℕ)
private abbrev parents (rows : Rows) := rows.map Prod.fst

private theorem verify {k : ℕ} {A : List ℕ} (hb : 8 ≤ k) (hk : k ≤ 31)
    (rows : Rows) (h : bat 8 32 patterns k A (rows.map (expand k)) = true) :
    ∀ p ∈ parents rows, St 8 32 patterns k A p := by
  have covered := bat_ok hb hk _ h
  rw [List.map_map] at covered
  exact covered

private def rows18_0 : Rows := [
(0x84310354419861e00cc3fc61984abab0000000,0x2a357ac18e7d5f08ab6069e932c182e347a44a47775474d91e1d8d47ef9020201825180a120a07928c180a720a06928220ca2399415c80308e3281a48c8230ce2201a58c82184e530a0494404a14c12df1249a184e030a0594484a04a8b48c91964a15212df1231a589434b4b1249018025908ea8188208a3399415a0058943430912a5a3082391c0d2162188c72822a6848180a2385469408188e6291a18ac03983100a4d7106188a4399415b40188e6291a18c80308e3201a58a02208a3305475a004a0525a8cc891a58943434912a643082391c0d29222900a08a4b7986180a438546940418406396512404001e1d1eb2d7602fcb07906),
(0x80c3180f00783a61d303c078166b3b30000000,0x5d9f0040a090885034205f409812694422124475cc4667e4442a3606080879344f195c204a0399a374841006131167620a0804339166634a08085189a772cc1006139965620820405309b271c60025162d4940c5080e4189a672ca18a46291004c4e080a4189a7748c08043315676488080a4399a3748400190d46f2e02),
(0xff6707ce0ec1c60e031c639f0f8f80000000,0xc2010181c120d08850342013254080a308e0291a374820804620da7720a080c27346921d0080c228dab71c8081a2399044b861040728db271880804628dab71c80804d520cb3b9220cc593c0b09e03002728daf7088080c228db271c80024e6a92810416802e520d13892000e0d00),
(0x1070c234126c2981b02b0461b8fff80000000,0x27552ab964c73fa000516ad7023608c269ac9892a73cac583617160d87a86cbc373018a18a0f453008100a060643e28030388102c456c98730a431c2088e4b11600910c2a4ca69610110c2c8ca6881018e25c985186221607038269020310e25959218e3140a4945c03020218e25c9832820218e26157218202c88259d461800b02cc7cc0657672f05),
(0x1cc07307807301cc021c21c7c1f067670000000,0xbe650080c0e0b0885c3a2356b49a83875168f6b86e4696a0404038a2300e470df208201148371dea3020128c583d6770a03048371dec102013883819472841018e3749e52020114e3721e6202011cc58124e18a23008371df2082013a0a2a0cf588329a51034276000941ee5a841040060303001),
(0x7061055406618783302a87f9f2f0f00000000,0x28cfe801133a715caf824162cd37246211098d03c802e1c0e8f631380a9eaf61635dd10a8d9780c0805030802c44369e41302010cc549d12202010ce444925302011103918e928a431c6070a51084008ce544924304008ce44492530c53904170e3200c43944170e3200a43984170e3200a431c4170e3200600a0851452730600a0a41452639280b4408314390009838c80c5db475da19c49470660a8480b),
(0x7071055406618783302a87f9f0f0f00000000,0xcb3fa0044cead67b815ce168c162d2769b92310884c688015170e0363a2d1ec3c312e1c174507abd9aee88546e212100008080604028180e394649442e040c314e4105c38c80314e4081c38c843106591c0e10623106591c2e1022310e5105c38c80310e5081c38c842906691c0e08a22906691c2e1022290e6105c38c80290679180e08a2290679180e1062290679182e1022290c7105c38c800804440e463a4a10464402463a4a10064406463a4a0806440a463a4a10465402473248100654064732480806540a4732480804540e4732484a00a189af60564a02d1016c80d428c8189c1011a430c8289c0f096428cf2102068848314672064e8804310672864e8804290673064e8804290663864e880408043315074a88290e6081c38c84290c7081c38c8408043399054a8808043395064a8808043391064c8a08043315074c88900226a06c3a54900226a06c325490022520ac1b52900225208c1b5200322a788c80c9e1781df19c9d470494743119b330a83e1233215dde775da479dc273311a),
(0x9340c2c4138c2e018c28c419a6ffcb0000000,0x157ac5b4b2639fd00028d57b45c4b06923e2e907b31211199539c6c38869ee1c4812188a06c02018100c0e064c1044837ca0538c1040a48c9e338c1044a3849e438c1380a28123218c1040447ca2538c1044437ca0539685484c790a968622182059d92282030ce489650102031df013872882019227140a6902020e07144b2302019227140b23020310e381651102019226140ac3a0033ce16392489621914c320b26962191ac2a0ca91621958a220cd90622ac04931413162215881a8cd90822ac039310130009c5b36cd73403),
(0x9640c2c4138c2e018c28c419a6ff9b0000000,0xabd62da63a100604af712c1a4e36134dc9179424164f648c646c3821c34745a871204862283a0d8040302038192040381c5229a22040581c72144c5a912131e32a5a2040281c722c4c204e028a068c86080d0191f1914e0808728a068c8608066890502c8e08066890b0148e8c244701876bc20806491cb030a208066890502b0e6b12450a038a1690c44530d10ada588666b0a822a418886285676480588656288833640806589c4e3124188ab0124c504c58986520652364308ab00e4c4048002815cdb37cd73404),
(0x9700c234126c2981b02b0461b8ff8f0000000,0xa9876543210fac6880eb04916af582c98e800102ab59ee0924111f174842232e7291dc5d0d18438623d310a8040c0e0a05619629690b5117c80204c018967648a188e03122594020808b189a661ca1882491c102c4c188e408206944a600245344934560824d3122c50d6388712820a710208087315a392c4080b210d71510e080b23897151060808562cf2134c38c5029232700c01220e195d9790c7ce1e306),
(0x8093605300d8056323337011846ffff0000000,0x544ae5d00814221781309c8f5834a65509864c664240d83044020307c83308e5505720081015cd3c84f30c3388a1511720081300e3695d21020310e3695d21083388a15197200813006269dd228203106269dd22862218a151d7200202186269dd22880098e26a9c51820218a369dd2116a344e2441c4182023462799c72862310e151572006221a4a044275820238a2799a718202b44493983306221ca054966086221cc5505720062310a151d7200833082051d7228006459e6ce5e503),
(0x80330c0f01998550154154781e0ffff0000000,0x27d3f0885c3aad8134207266949e0cd483caa5615170e08646372144833301c9eb178c46634ea7dc325cb85216f8a40d0b98284e3309846c80521690b22f70da521717a44d1b98184e5311826c80521717b04d70525216f8b00d70d25a8239301113da621af8a4ab0c14621b17a8eb80521002339152598a10464502463aca0806450a463aca184a7311826c8008062395465b084a16f8b1d0929a0804339552590c10460395465b080804331167548a4a1ee62a1193564a16f93150745a5216f1392464401040339152598a521710392663c428ce1209866c801002339552590c1002339152594c30a43202213b8a621af3c124544a621b12c12653ce0804339166548a20242285c333ce0804339152598a0026217a520cf33b2784a7a33a09d1f0cde70c),
(0x11070c234126c2981b02a0461b8fff80000000,0x54eae592dd00028b56b45e705613922eb261bda0ed58446654e71b46c5c6a361ea1a5a870c4784c63008100c0c870502b58024430a9329a58404430b2329a20c4581c31048c20cc538a21940020ca289c30048c188b2201e771820808b39592688c0808b19592688c0804c2924b41cc0804c2924b40cc002b0acf521194c97adea06),
(0x11150c234126c2981b02a0461b8ffea0000000,0x2a553ab964b74045ab5c0e192b45e70482a3e2eb261bd989089539c1e360a9a8b06c3d434601e1897098c600008080a0c870800ace5649a231886a64a23e0058c3388a18125101ac411408064959800914d120d258a130c8089e4b10c3394828865001ab505008924961602050d2a8d26062216070382690a101a432456239600914c320b26960091ac2a0ca90800b0e25c9a53080130a192d033000b03d2131ded7b065488c97af387ab3e0b),
(0x11450c234126c2981b02a0461b8ffba0000000,0x9a876543201fac6880eb029c2a7572c96e808b56ab9c32546b45e7056134dc917942c986f683a461119738d82a6a2c1b0f50d87078624c63364000205070800ace5649a2316a6c9280be2061887c92b1360650800ac65649a2308129cc088e4b108128cc089e4b120233ce3639049083388a181a5101ab505209122861612012d2a8d16083394c28865000a1012433456239610114d344ac9160099ac2a08a90202ac449314730800b0a26c9673004b0433d7b4c7488c97af387ab3e09),
(0x1150c704126c2981b02b04611effea0000000,0x9d54aae59a122d9ebf70a351eb159c21ce0f29158d41886968983500008140c0c87c4a280208a2533ce35b94190a131c8088e4b11886c92a03e045861398408965021898b5ea0a20659886a64a03e045820148851ae07306111e45046043080304e25959218803046259d9229886ae4903c905080098e25c98519a89248b831c0506201607238c19020112072b4c390800ac456c987300088407b7b73078f2f790c907),
(0x14070c234126c2981b02a0461b0ffff0000000,0xabd60b25ba000422e057bce0ac2942c986f6624223238351ea1b0e18c49ae040402818190e00881030a26c967318b5202d491f2018b5480d491e8098b535289102f018b028814492668c3140a4945e13883116070c41230c32062714810288328a270c0123083314e2886500020114c451e4c188331c2081632102022ce5649a23080098e25c1851820130a492d473020115841acf230201124c2ac6a300088473d4846531cc97adef7b9ea09),
(0x1450c704126c2981b02b04611effba0000000,0x4c53b29900a7c83a6069c41253aa955cc74245b3d7ee18a236090558ac922e7079dcf21886cbcb530260d456020402818191281188935ea0260659896a22a03e04596a63c91414cd924101d8d2c44b80813006259d9228622c8e07c1c60820218e558d921020310e2595921988935ea02e064880098e25c9851820218e25c9851a487b96a1360648800ac456c98730048c34581ef30790c978df07672f09),
(0x14151055406660783302a8781c0ffff0000000,0x2a35832cf822ae5fc524b04584162ce47ab95ab08848b8ad0c8e860f6312e0d09c80782d404060b00008080e0896853db0145814968535f004583496853da91446c8168535e90442c806129cc480a320168524307c5836a4119570234ea88e309a1103c4591286c96a73e2c80a33064704082886129c4081a2b22411820b3345150202146269e4a30e534481941c018402186161e4a2820188e55197021285b5f063a4a882010ce451972282010ce5545643040228c192d851800a051252809e7a5243289f7c83f7c44a0d1e8cf341cec4c12d1fd0123cfd2017),
(0x1c40c704138c2e018c28c4191eff3b0000000,0x27552ab964c6018123580e28ab05632848acd24363ba04d4791c9125f30240a8080604028322501089896a22a13e045883308e15959200a1044e37c9c6216a63c91414cd924219d8d2a02b802019ca4848513188935ea126065988935ea12e064860088a482cf13020190e28c8b032486c14913ceb702011607238c39082198e1649602820112032c4c760009038cbd0f42cdf3405),
(0x1c051055406660783302a8781e0ffff0000000,0x1468142ae0442e6b702fe290482b4dcad5848b8861e380f51034273c224f57b4b02aea86474bc9b6c8080c08050302010ce554964304100ce454966284100ce454965304100ce554964302010ce459952282010ce45496628201114391ccb284019141918eb28e589061401d030e589861401d02040184c451d722800a42de8ceb49d204a32b47d183f4934527ddd7889ecfde07a5f14834147f4048de777b441b),
(0x17051055406618783302a87f9f4f0f00000000,0x1468143ad044cead4eabe090569c62122c2005470312e0d09cf07a83dd11b2f0080c08050302010cc549d12202010ce449912282010ce54193020401950191cc92240105483346c4a40105482346c486129c4081a282000841f49d21e1d1c3119ddbd2b46474497cddc47b4527526271dd789e077f33ccb4048dde76b311d),
(0x9640c704138c2e018c28c4191eff9b0000000,0x55eb16d31d00028d68b8a2ac171c5a4eb1482ca0e9159b5610e71b1dcac798691a1c3b2e0907c5002018140c0e06461380c5812321061012072c8c2888230ce159592006100a272c8c481487c92b2b5c6608230c2059d92282011203344b23a003852e13c688a203852e23c6a802010e47244a68020192072c8c2882019cc5812321244199ac0a8515a42199ac0a090586221cc56864b008312c256c9873166291ea1306890c42ac0293141182019cc484a222966289e82306a90c22ac03931012020112072c4d2182011203344ac3800a45f35d374cd2f4205),
(0x8093605300d8056323323c380e0ffff0000000,0x2a61d950c843eb1a203b48c83a8dbcae5db08040a110baf9c0f18149a0d1894caa12fb974c4fb3219981105a87808322212818101f184e0315445c84184e0291465c8408086389aa71461840731152588a5a8483820f88c220405734f213cc188e0311455c8208043311475b4a080479288f28d608043311475b8a1880731152584a01240b799f42804b7c8340cc273283f4973927de50e)]

private def rows18_1 : Rows := [
(0x11450c704126c2981b02a04611effba0000000,0x1134eca68241f20e981d6090b454bb2a1810fd634407581447530eca86421f58d101d8010cd5eb0592dd0116be7044d7ed070c524a8d68bce090558ca164c37b41d22b3840d8d41836434b50e0f0c4980004030321c204a73022392c4621f24a84d8196204a33022792c4080473120593060804331207930a184e22920694409404f38d11601c0804c2906b81cc944af38d50591c1002438d92340a93c5028d11619c188a77c810099c590266c8aa0458600266c8482416310ab1024c51c22002b19592688c310ab1024c50c23004c2864b41c83004c2864b40c82002c289b259cc032b14161ed195eed39f51ef3e08),
(0x11540c704126c2981b02a04611effab0000000,0x2a757ac164b74000af99ee089c911ad179ac5c8c37b41d66e71b1de366a3ccb85f0d0dc38623c260083e28158398b2192803c2d51887c8ca810495820140a364644388102c65649a23000a011f6331f54a352d45277bd21d41ee7b122d3df00f),
(0x14540c704126c2981b02a046116ffff0000000,0x1530eca86421f58d101e010c8d1a392c4b08477e4407700383530eca86421f58d101de00a4d4c3b2a19087d63440770023353ac164b742008457ccf7044d5ef382b9186f68439cd42f86c38623c2644624020f8a0560e0804638d8594088c1cd1a2403bd262d4d3224023d20805028cd1610e2040b19592688c0804638d91240a042106d45f63334e195f54a1f7d49277bd21d41ee7b122d3df012),
(0x21940c704138c2e018c28c4191eff6b0000000,0xb152e4c8027a8519e0cc4822cd43b2a19087d610d078028a352abd60b263a1006048d6045582e347ac564c37b2cc6c56351b074487f09244500202014190e094502b284037c4f2138c284c0389e48c8620cc2385656480621a99284f811690867634a80ae0080c5209e78c8618886285676480080a6209e78c8608062316079448208c3381656202180223160b3c48080c5391e38c84080c5389e48c860804560cf1240c8bc1028532619c894cf0816e50e4590466b0aa1a24908646b02834166096d7a4702190284c0209e78c86284c0391e38c84208c338565648090887620b00ada621ab9244f24146a24a111cc49d6022519d0b37d4ccc4a73606),
(0x8093605300d805632303fd91e46dcdc0000000,0x572e8040a110bbc60526723d6312995424f931194c866888dcb0040a20026389aa714608086289a772060808538a4868cc6802e4a08c315e080c438da5748408086189a7748a081a57209233d2188869281109d608086389b271460808d189e671ca081ae4a092315e081a5711024bcc080b2209a74186081a57a092339218887315415c80188a68480a09e2080ad19112488c08086909a77146001912799e502),
(0x120830c704126c2981b02b04611effff0000000,0x74530eca821f58d101db063854ab059318040a115f33e4ce4943d967080c1b21b301eb75bce70402818190e094560203058a3308e179232016461a4a0142d88622982079e3220800958b3a84d302022c62699872862314e1792320166291ea0302888c42ac408b14308620c8c43c60028c5244225c94018c42ac608c94208c5244025bd411862291f13c80e30800ac456c58730202158b3c84d31662150a03c2c8820112072b4c390048444c7765e478c6505),
(0x10d0c544198c1e00cc30c41956fff20000000,0x27552ab965168d71239a4e361acdce0f1b100704486cbc743b240d4080604030320001088a431c628864b01886c92a1be0259886a64a1be0258a138cc480a510062290c059d9209621990d228ac91886ae491bc5050812ac02899e718203c8a27120618008025fa165f91e42f7e3554ab5409),
(0x1150c544198c1e00cc30c41956ffea0000000,0x9d548b26345c0d1ae260c5a4e8f69b520f1894acdce0f1b148706c868e876481a8100c0a0c8a0040e20ca23016764825a90d7a45191185a90f6a49190980024030d7587f4a17f0cdd5f55d512b7ec2fd58790e),
(0x1190c544198c1e00cc30c41956ffe60000000,0x27552ab964c68b812bdc48e6923d871859b99ce0f20158890d978ea603b240d4080604030322800009896a22a1be02596a4b5e814a2460a231c838864b0188935ea1a6045862290c059d9208a1048e27c604316230d4d2b0919188935ea1ae0448a119d620460430203c8a2712061a487b96a036044862214c059d92080090312c7eb577e1f94a8790bdfc09),
(0x1250c544198c1e00cc30c41956ffda0000000,0x9d54aae5931a2e068d60b49c6b169a4166e67383ccc383c9b21a3a1d8d4080805030322800009896c50a1be0258612924704450318893daa2a602588331ca28864b0083288c059d92096a4bda824a22616260d4d2988890c13c802895c3218893daa2ae02486129d640460230202c8c279e041a487c1492b40b708228cc059d9208008835fe7f355d67540bc797e12a09),
(0x1940c544198c1e00cc30c41956ff6b0000000,0x9d548b26300c0a488d57b45a51647b4e0f2959a486c52408e0ac793d0ea603b153b0080604028321f140096a435e914644616a43da924642602018a253c8903020194e481a32100098112d80e02804598035ad59ff09),
(0x1980c544198c1e00cc30c41956ff670000000,0x13aa9164c601812bdc48e6923e30b34910102563c9e8747c15018100a0c8945002625a88a86f809628411389f2810c2841010df2890e28411189f2810c08062914f1240c6224d7a8698116080b1189f2810c080478986e2164080a4309e794462841020e32788e080b020e32788e921b05246f3adc2802330a0b3c48080b120a0a78cc18885399616480001d0f4bf5b8052e04),
(0x1a40c544198c1e00cc30c41956ff5b0000000,0x27552ab964c601814911ae393a4166923320471301d9f054060403032251400820190e589a5011896c50a1be02596a4bda824a22618893daa2a602582019cc4848b11020214c379e51118893daa2ae024860094c482cf112486b96a3be024820198e58c8901062290e6585920000702d30d64a1165f9134ce8160409),
(0x1b00c544198c1e00cc30c41956ff4f0000000,0x27552ab964c60157b8a4cd247a41871859948cc563c9107448150100c0c0c87c4a28010896260d4d218a9896230d4d2b092896260d4d298898883288c159d92002011e26238a39020194c281e512060094c282cf12020194c2848f121621992d228ac896230d2d230aa886232c046b227282010e4534224386232ce48c9a02800803606338594c2012875c07),
(0x1150c4c4186c0780f03c058166ffea0000000,0x13aab964c74045afdc31446abd610547c1d66f77383c6c38219e4310d978790c721abd8000202018321f128a0100a5a9836c4467a646224d7a80980965a9e99206d8898080d239170688a1040339172614c28c5209891780e0804339172614c100613156764880804329167648c6224d7a80b80921002339172614c08043391865c8a921ee5a88d80922900681c4e18641006129167648c1002339172618a1006131167648a002911d7f5e28ca246e094c608d772e81c000c),
(0x1940c704198c1e00cc30c4191eff6b0000000,0x9d54aae5931806048d60c591eb1592486c812b1a8722a02018100a0c87c4a2801088a33048289e4b016a615b1219e9916a7a6482b624602019cc584851202010e453c6043188935ea12e044860088c582cf120201964289cd022486c14913ceb702011a07238a39020194e28c8d02062214e65859200007830cc284ced4e011660407),
(0x9130c4c4186c0780f03c050166ffec0000000,0xa8956743012b3e21a0f102916a61d950c843eb1a203c40a1522d5eb063a10040acf702bd1ef583acdee2c21960f4eb8686c3c86390080c1c188a62022b91c210465582463b080806558a463b08080a430a0b91c62046091450598e18885301e792c2080a681c4d19241040b39072614c0804b28e4661c80804b39072614c021c0a81c0002),
(0x9150c4c4186c0780f03c050166ffea0000000,0x2a61d950c843eb1a203d40a4aa9876543210fac6880f40291aa61d950c843eb1a203cc0a1aa9876543210fac6880f20285a6a1d950c807eb1a203c40a1322d5eb16731cfe8147703411aaf5823deb0683bddce0f218bcb07a75c34361e431c800040307061298808ae4710a1390c380a51004119560918ec204019561918ec202019562918ec202011563918ec208018645141663880106451c1663862214c079e4b082012ce41c985304102ce41c985302012ca39198720400ace41c985301488375e81c0003),
(0x9540c704198c1e00cc30c4191effab0000000,0x4d43b2a1900fc983607a81453350eca86403f340d81e8050cc54ab3a1810d8435f0788141b57ac18e7f4000c091ac171c5a4e8f58ac9a90794a4566e71b148ac6a868e88c3b241f10c3e283c5d47a75bb008060403038195a912231a5325e0804580cd1248e800e14b84f1a22880e14b8af1aa00804391c913160080b110df0910e188f23120b680a6296f6a4912a24908646b0282c16188a4399616480590a67a8481b245224d7b0cb711259182520a61be40804581c913486208cb00e4c404a188ec3120b680a032d107ddf64a127d834dd334b4c12e0a),
(0x80c3600f007807832c32cc26098ffff0000000,0x1530eca86421f58d101ec4641d46de572e8040a090885d7ce078c9a511984bee623c121f874020c8884a060507ca1380c3511721041180e5699d22020188e5699d22020188c569dd2202010ce4719aa296a220e083e250841180e6695d22041180c569dd22020290c25356718202146251d6e3041180a469dd230a4380625197208a401cc254961182039062519722820119cd23ca39020188e6695d2200474420b82b61340cf05),
(0x11150c4c4186c0780f038058166ffea0000000,0xa9876543210fac6880f80486aa757ac164b7407044d7ee18a4955f04584164e8f69bd60d0759b11ee362910cf21817c3460ec0f0c50c000201818190e089887c92a23602596a7a6481b6226040184e5599922020111632c8e660202146281e4c30202146282cec325023ce54458070a1390c380a510251334a7541637020130a41c166388008ce5648503080088e56487030622142079e4c30203c8826b206196a63da9144689180089b222070582021c6281a4c2862230c07ae450840099832c8e4586232c80931450840230c192d051804b0576228ca2d7f5e05),
(0x9150c544198c1e00cc30c41156ffea0000000,0x116af58b398e7f4245bc6068d57b89a52747b4e52b37383c6c383c860886c75c34743b430cd8e06040706020645140cb386129227048503083288e1619720062290e161972004020ce159a4828602856239a122060288e191970204022c23919072840248e159905180094243583533335323460c4af630bc000b),
(0x9190c544198c1e00cc30c41156ffe60000000,0x1134eca86241f340d81e805384c52b3a188110d4bf07b814d1530eca86421f58d101f2053254c3b2a19087d634407b8144a45abd60c73fa122de30368b89a4e358b4e52b3733ddce521c060d87a75c3474461da1866c702018100a080b220a0679c6945a271d81540c284e330a04944018885385865c80200ab08a4679c62846790811810c180a1588e6848818025908eb81881808b08a4641ca0425094b1fa0bc79d8c0006),
(0x9290c544198c1e00cc30c41156ffd60000000,0x89a76543120f9306c0f5029c2269d950c483e95a203e40a648a956743021213b3e0f9028962a559d0c086c21af83d40a0d22d5eb063a022de30281abda2e293239a4e358b4e0d284841d66e67bb9c1e790c1e9d70d1d118764819810101c208262822b91c6384d200e30708a945a271d81540c20ca2385865c80188a4385865c80941c7781a58a0218885385865c803841230a1170c81802530a0b41c8180a7588328188080b220a0679c6180419149032ce200ab389e6904604280dd81340bf6304)]

private def rows18_2 : Rows := [
(0x9580c544198c1e00cc30c41956ffa70000000,0x55eb16d31cfe8001812bda2e29323a2c8f58b0da9078c4a522f7739dcac6c869b87686199387e0403020141c140ac322228411309f2810e2841020e32788e2841120a1278ce28411189f2810e9350660dc254168c1c7781a592420804389c90348a0806281c91348a0804389c903164080a338a069448188cb3924c680a080a4389e694466296914911791a5a14d2312333e459182428a61be45224d7b0cb7112208cb38e4c500a59183520a613e420ccb00a4c404a20ccb38a4c400a002b14d6c597e52fd94a4813644c0000a),
(0x44d00c4c4186c0780f03c058046ffff0000000,0x2a352ac15cb201028457ccf7044d5f0458c5e52e621959062f3d2e062861a1d80406880226b0a81c160804558c9239a2080a418a07944c08043315878ac818885399e19280080f2289b181860822c18a1269560804660cb22456080a718a069448188b1301eb91021040660cb224560808681c4d1964188c40814792ca001e0d46e0902),
(0x9640c544198c1e00cc30c41956ff9b0000000,0x4c53b2a18817d2b4407c81453350eca86403f58d101f2050cc4d2b3a1890580b5f0790141b57ac1667f4200c091aaf68b8982e38b49d62d34824566e6738d8cc382b43474461d9210c2427141e2eb760100c080503038191840481c523162521b24accf7098800e14b8af1a221840589c523120880e14b88f1aa01802289cac34080808538de69444080b020d11788e6296924911689e521a992ccf70980809128d50788e621692c950689e184e030a058c88588c44286c2b640806730a258488521ab924cf13980809128e50788e1840730a128948588c55206c2364288cb00e4c4048080b020e51788e032d1549f66d834dd336406),
(0x9680c544198c1e00cc30c41956ff970000000,0x2a25d950c04be953203f812a4a9876543210fac6880fe04a62a25d950c04be953203f41225a9876543210fac6880fd048662a559cd0086c21af83e0120d8a956743021213b3e0f70289626959d0c48086a5f83dc0a198a956743021b086be0f302836a25d950c04be953203f002a4a9876543210fac6880fc00a62a25d950c04be953203ec0225a9876543210fac6880fb00866a61d950c843eb1a203e8020dabd60b263a000604af68b8a4c8e71c5962d3834a121078c245eee720198705686968dc3b430909c3f75bb008080507056193841020dd2898a38411289d281883841010dd2898a38411189d281889350660dc25416080f010dd2898a080f1189d28188080e228e2694083841030e32708a3841130a1270c8080e320a06944a188cb3924c680a08085389e6944690883530ed2c56908835302d2c56080f130a0a70c83803130a0a70c8080f130a1270c8208a330567648020ca2305676480080f030e32708a1888662c0d09640d2c16292044b93004),
(0x80cc603c0066061b20f2ac2a0a8ffff0000000,0x544ae5d008442f2471bd250c394c2233097dc32623c1e930fc3a0508804040407c61280c451d721083288e6685d200a1380c450d721061280e65117210a1380c2511721861280e45197210a138082519721861280e251972206138082519722820194c251d722061280c251d72202019cc551172102028cc251d722020194c451d72102019ca25197220201948251d7230202a8c289d64188228ce6685d2008228cc169dd2016a2c4e0441c3082028ce2519722060094c25356720201964a14487582019cc25496520602848251d6e3082334e3939802820290e389a4a10a3380825197208612808251d723062219cd03c259062290e6685d20061380c25157220007481f401),
(0x11150c544198c1e00cc30841956ffea0000000,0x152abd60b25ba022d9ef18140d1aaf60b49c71693a3d63078c4a566c47bb9c1e368d8e0ac4486919d83b3e08466c66c8000c0a140ac040e621f222a0202565a9b2122243258180243964c34042086661432381618041614d0910e003105da20e7f4a1334ce0d5fb4ca0cd9e0dd63564cc2f4ac7912),
(0x11190c544198c1e00cc30841956ffe60000000,0x1134ace6824042767c1fa0912cd43b2a1900fd634407e814d153abd60b25ba022d9ef18140d5ee2473062cb18330da92959b11ccf77383cf2443d43474ec1d9f10c0404064382220c46614323816288c720e2192c0284e330a049440180a120a07930c28412389f1810c2846758811810c9400f3851160dc288c720e2c0ac0080f218a0671485a98914911791a621e99280d8116208cb00e4c51ca20c0c30a4b41ca20c0c30a4b404a02290eda20e4b059dab697e934d97640a),
(0x11940c544198c1e00cc10c41956ff6b0000000,0x152a9d5cb25ba0006048d57b8982d28b49d63068c4a566c47bb59f0818d8e0ac79971108c7c3e890142815809886c84a810e9598b111a82a4725060094e28b2062020194c481e321020194c281e322082185653c80c306221cc56064b00009c1f714b603dc35a4a76fdba1080b6d83ca44bb6cdac59801ff13),
(0x11980c544198c1e00cc10c41956ff670000000,0x4c53b29a0816f626407f02549350eca86403f58d101fc053454eae592dd08030257b45c526473062c8f58b0da9078c4a566c47ba49acf8409e4883a3e091b008050643822621b24acef80d42841010df2890e28411389f2810c2802330a0b3c48080b010df2890e2802238e2c3408080b1189f2810c080478986e2164080a4309e794465a98914911791a621a352ce48264188866141209d6208666141209d6208cb38e4c504a20cec30a4b404a02270fd6f6bdc92f4d3652937108),
(0x11a40c544198c1e00cc10c41956ff5b0000000,0x1134eca68241bd89901fc094c454bb2a1810fd2a6407f014d157ac164b74200c091aaf71305a4e38b49d62b36239924d61b20470793e0918cd96c010100a060643822621b24a8ef809618881594f2030c0806439626940428ce120a069300180253120b3c44180243962c34040806639632240408067312122c440808530de794445a98924911689e621a9928ef8096621692c950689e208cb38e4c504a288ec30e4b4048208666141209d602250f16605d6773134a406),
(0x120830c4c4186c0780f03c058166ffff0000000,0x3a298765410fac6880f683132a558b9164c6010282422be57b460906733dcf22f3d06e607c26331bcfb7f81818190e094560205059621b22a020267840184c459d8a286202ca40c5873062344e45c94028622902079e323020398a468d701062290e6786320041180c559d922062219f10282590201198b234a39040184c459d91282032ce2931a418203c8c282da4182021a071346590049038a384a1103),
(0x8093605300d805632303fdb86e08f8f0000000,0x15ec201028442ee078c9a0d1894caa12fb970c6625e3ecc8666008086389aa7146184e0315445c84184e0291465c84690ce9200f0952080479288f28d6080623114d59ca188e0311455c820804730d455b8820025734e813cc188e5082069288691c64a0050be400170b799f42804b7c8340cc273283f4949fce5e50e),
(0x14150c544198c1e00cc30841954ffff0000000,0x1486a4f30c2103f4ac1fe00d254c3b2a19087d634407f8023552ac164b74008ab5e31381b8982e38b419870794acd88f773854f24436435d87c108cddf1200028502b010398b20d482b44f498b115481bc8d4860090e5930d010a33848281a320082199850c8e0586009202332472883114e1645603062016440acc760620164432ce160089c2768839fd334d10d76a4cb69284ce7ee0cd9e0dd63744cc2f4ac7915),
(0x11540b704126c2981b02a0461fe8f8b0000000,0xa9562e4592d8057ccf92235a2f382281c89050bda10e71b199d054344b4306c86c3862861e44856280804638d859408914c24a02e3ade59186920050b522002b19589688c2002b39589688c914c81896e485e002406d45f63334e195f54a1f7d49277bf507b122d3df010),
(0x44430c544198c1e00cc30c41950ffff0000000,0x2a3522b96402118144d5ed171305a4e38b2c60cc383b11cce795855d44436435703b241f10c273a449d89402018100a6216d7a4501aa2621691c550791a621692c550689e20861894d202ce18881594f2044c20c46614f2045658883430cd2aa2080f230a0a70c8188f13124b680a28ce120a06944008085309e79286588646b0aa3464188873162192c020866614f20456208c128d4792c0188cb39251680a002a104a8a402),
(0x214c14a819301bc02cc15c3388e87830000000,0x2a61d950c843eb1a204002249a7d5eb0533098c028d71349c68f502c584b283a89ccd61b14a145485959f644370ec907c78c9128954b0840c0805010181009894500208045311e79406080443160793c6290c3385024c8020cc5381024ac228cc4381024b0240c855244c32e440c855a4cc14940808730a25940640c855a84c349240ca46284b349228cc4385024c803087220110694201300c85614dda1334b7506),
(0x44c10c544198c1e00cc30c41854ffff0000000,0xa8d48ae5908ab6051381c955ed160b49c6b18330e0f1862399ce1586110d90d5c47c767c1993912040402883119850c81158a40c4c27ae4019885a471541e469885a4b1541a2786232c246c647286129c8281a5100612808281e513061288e08997020e00c8c2829c321885bda9240aa8962191ac2a8d19082199850c811588231ca35064b0082300a351e4b09885b5e91406a88e034823541c228009841fcd5df80bd3405),
(0x40700c5360d8047824c24c56158ffff0000000,0x4e8cb3fb08040a110eab648d1933d5ecd57b8b9d52e374c0bc713e8aa12190e0084a2828cc2385846c80188c5385846c80521717300d79925216e8a48d33d8188053859234480804438d52344a080f2309e5890628cc2391816c80080c4289475b064a14e6b1707c64521717240d0bd84a14e8b1f092da621b17244b1c14001f0dde9374d8d386217de77885b774d4010c),
(0x3700c5360d807f824c24c561588f8f0000000,0xac1967a01028442e1d7123d2091290b9d52e232e260f0814560d09064c8100a0c87d6a7312889a4f698849a0d5096e2948499eb601ae2128535eb349847062014e1648d120a3308e1611b20062314e1611b200622982061db221285a9ac239f231285b08a939af306209627240c09020310a251d6c19286b16a838b23020192272bcc291866c92812c6551465c9280342460a3308e4605b2000078477a4dd3634e18de777dee164d4010b),
(0x1419032c193183c021c218338ccd3d30000000,0x54ead582d984c75f08ab59e9e60b8dc8906a355cd2a5a3146c400aa0c88584206cf648879da46b57e018140002020180e128a05602104064149138de280c220de79302788a14c40e3224200c728e02930220cc5389816ac01040691471391e284c220de78c80304e428a039440104f10164f70cc20e47615405b4c104069149138de284c220de78b40288c120de78c80200c338585940408047315c493c620c069142d3898002f103537ddf07c0d84e06),
(0xc0980c78608e03382e02e04390effff0000000,0xac4f67e010181c22170eb3d60f4594a5f056350e8f6b87e9790f135d064100a104112161261cc10406830b21c5a5216e8b06d79920804620d876c8a080511960a61cc0804620da78b0a4a16e8b1f0929a0804530e27930820cc5381425b82621b17240b0c1452171724ad33d81040638e326148880cc10550415a0804690e276148001c0e86538dfb7804),
(0x83980c78608e07f82e02e04390e67670000000,0xa9876543210fab50810140e0ee6659ecfc0203038442e1d67a396092293a0ac79970e8f6965c44e0eb5040a0201188369e2c29285388b649a37820114c389e4c20201446582987304101a0c2c87169285486461dab7820118a461db218201188361db22a2033041541c56820118e4615b21943591c833cac4928549eb611ae19495c90f611ae19285c9e361daa208329cc078a4a082011a4389d85202011a0c2b871688329d4f3200b9004704b81e0219dfd3805),
(0x24a8309841701bc011c19c7f8ae87870000000,0x16269c08c51b57111c18c8149abd60c7420080c237881239a48f69a41651848b58811b21a0c8c5a7f090fc995db74e8960302026021041139212714c290c3389014c801041039632710c1040673c921c604a06c29172519a20ca6105074c800804620de7848a08051191c879cc800cf1050e59620804531207944691066620b113529146652090135228cc4381024a8220cc5381024b025250d7acb21c1820cc5389014c804a0656288b349a0804628e277c8828cc4389014c804a064530ab349a20ca7301a292020804690e0779480804673c8b1c6020ca7434cc026401241800),
(0x144c2398417063c011c2cc4390667670000000,0x2a61d950c843eb1a204081849a8d60ae65af004230268c113ec1692c584b272ca5aa9220428711d2c118f670198f57733322d40c08020302c19128a0400c065729e73041015f03c86e30a430ce1509720020290c289e501883534c5449225840304e37960c20a3310e150972002029cc28925019a35124859cac496322a482b0cd4820118e37961220a1008e4848d118c21c8a0541840804a8377f01)]

private def rows18_3 : Rows := [
(0x80c3600f007807832c03fda6698b3b30000000,0x570081412110bbc604f3934a2111984bee624a199f9110a8d8182010ce4719aa2841180e5699d22020188c569dd2206269a280482e4820290c25356719a21b928030268840184e6695c82041180a469dd230626b92804826884100ce46c9c6282010ce6695d220005c2f82d861a340cf05),
(0x80cc603c0066061b20c3fdaa6a8abab0000000,0xae010885e490471bd251298446612fb861c2623c2f0f4987e440da372c7cc28202a8c289d641820194c259d5220a009cc2521632061280c451d721083288e6685d200a1380c450d721061280e65117210a1380c2511721861280e45197210a138082519721861280e251972206138082519722861280c251d72202019cc551172102028cc251d722020194c451d72102019ca25197220201948251d72308228ce6685d201a221a481bcae48201964a144875860094c253567202028ce251972202038c825197228602848251d6e3082334e3939002820398a38124a1020290e389a4a1082334e34492028612808251d723061014c2549672062290e6685d20061380c251572206101cc25496520007089f401),
(0x4383238c4158636014c3fc4992670700000000,0xa794cc601028442e9c89a7980b272acc1e3663428711d123d4e86403008140c0c894102810061315074a88184e0315044c84184e0311054c84184e0291064c840808638a0879461840731112488a4092c1b40b09d4204057c0f2138c188aa219b259e208043311074bca080857c0f2138c080479208e28d200200c1985732049120670c83e08),
(0x10570308c4158636014c1cc49906ff8f0000000,0x544ae630081604af60345eae548b11ac43861b0f51e1d2161c707f09198cd6725a5a0806094042828cc2385445c80204c038de58484811e6920050b94080c4189e7848a188a6081475c8808086189e7848a200257c0e8138c0808628de7848420030115ca79cc080857c0f2138c080c438de58484518857a04b1a60188856180b09d4288645a8e8034c310b018152408208087315c394043148a08a124006310b01014f40c218807285928988188c5385445c8018a475b0910a9a8b1ab7484f19d23148a00a0b4046080f2309c58906188a45a8f2034c00231900),
(0x11150b544198c1e00cc308419feabaa0000000,0xa954eb1722c98d16f18140d3ce260b8e4ea061c1e5291513ddce0f3b9e0886c8686dd8483e084180003020322b010a083119850c8e05962611a8198aa4962311a82b0724962611a82986a4962311481b0ad488232c0343121288232ce3449202862218a049d6c08620164432ce16082030c392d072800a82a0e334d1da4ce7ed32d9c35287744cc2fda9340f),
(0x11940b544198c1e00cc10c419feab2b0000000,0x2a553ac5c8b25b00c093ce26949d41066a24544f7493e0ee372a1e10a7c3e891e0a706018100e0c8ac0410098a162611a8198aa4962311a82b0724962611a82986a4820194e281a322020194c281e32202031ca3711111062214c059d89086221cc56064b0000a023714b77083e034ab5adbf6e84202db4a44bb6c1676b801ff13),
(0x78076087308e03c01e02e05c1feffff0000000,0xcb5c0080c0e090885034207c1e90cde954245e04104066acf21b98290667c41209e0104075b4d21b1c20ca6106078c800804730da572c8080466ace81b980804638d656348080e228da673c8080c228d676408104e028da6748820ca638202944220cb1101e681c208046291676486525106adf28b9800120e00),
(0x7c1830b818f0073811c11c4390effff0000000,0x146b9600080c0e110b874d6f46a3123a85871799a76848cd360a0700841044853c9e33020118a38aa072020118e481632182011ca38b1e620c2044650ca0438832998a3c80d584138e209188f2820119f11a087816a195cc220d2684130e2091c9028832b16a3ba466800642e1c86d3803),
(0x7c073087188e07c01e01e05c170ffff0000000,0xca010181c12110bbc588798ea161c3c88336124c4d810410198a3c86d58201316a3a1a670410316a3c9a6702011cc3615aa204101dcc3486a6820118e35156c2041019ca3c86c5883299f104827802011dcc33c6a6841300a351d722020119ca3c06c5841380a3619b2200050300101),
(0x115144c191981e030c20c39866ffea0000000,0x9d54eac5b30a2d1ac060c9d1ee559b141e521c912603b989886a06050383825140082c22284c32022793c420402794f21c0c28cc720a2193005aa321b1c23a5a8a96c3c9266b8608082794f21c0c6b043428892c96204a0189e7834c2040530a0c79c60020094f8d835e2087e1e294d63561d4f7854f13b4eb84e0d3912),
(0x3f1830b818f007f811c11c4390ee7e70000000,0x51b000406070885c3a9f61b516652354750b0e66c24667610411214f278cc08046292078c860804628e2a81c80804728e2c79883081119432810e104e38824623ca104c388247240a0024d62d4941070015088721b02),
(0x50b4398410e62381e03fc5c16067640000000,0x1530eca86421f58d1020c0528d4c3b2a19087d63440828142b530eca86421f58d102080324d4c3b2a19087d634408180c1b4f2995e800145af9c0af6038a4c9f584151f0683ace112a4939e562c292d98e433ca954d0d188ece43f323d9ae0202018101639068281327082288c70822494061840239152320a500226ac6c3220080503955258cc104066a8b21c16080466a8b21c16500266ac6c12200804530e079288808cb0822d6154290c3389e194400804730da592880814d3091060d6080673090592880804450ca839a4042d0f00),
(0x54c4398410e62381e03fc5c16067230000000,0xa9876543210fac688107029466a1d9508c07eae0444180a15102765438a9f9ca81103019266a1d950c807eb1844410060da7d46e4532bd0002ad5f382488d603893eb082a3e0d0748c2146e7958d8eee82a31d4a9586cbc623b430a8c92d010100c0839069281117082080a730a24940628402392123446800226acac3454104103955258cc104066a8b21c16080466a8b21c16800266acac14540804620d475c8a0804530e0792880820d30a2b615420cc5389e192000804730da59288508cb0810d60e0188c7081059288042c0f00),
(0x140b4398410e62381e03d05c16067670000000,0x2a3582b98c02115f33dc0af6038a4c9f584151f0659c225492201496ac6219e5290c0c25460311d8fded1f03008080c0b0644a22080463915258ca5002262cc81c1a0804620d67828a8040262cd22a9a0820d30a4b615450402634d21ae0288269101180ce104103955258cc288c4082279406288c7082249406080466a8901c9691067720d113d20804a20db259cc0806a28a50610c002e0e00),
(0x24834c8c41261a981b03fc398e0acac0000000,0x12a25d58c8435ec8500b980611978504326ad7b0540b020516a61d950c843eb08684202891a8d62e463a10040a11bca715aaf82499c9078431458b5854b02a43528e4b83d3226dec02030202616128ac141f28c447c4f2038c28cc2385e48c80188c5381e48ac281026920112b5208090195b241cc080866a0b21412188a6081e78c88400266a44c22a00808638a0a414618a4e31551585e2040638d12488a2040638a1241460804f2147051cc0804731072520a188859180f09e2188c5385e48c8018a477ac8e0c5418805385f232885a9cf6c84919d8810c80822d61520804438d12328a080523107051ca08072310f0508a0804451cad30e403281800),
(0x8e0142c073183c021c20c0f9a667670000000,0x27553ab16cc201924991d2747b11ab19629490238361e8b42a03020080a0e0940422080433162793c80804620de7944a0805128dd279c81041128dd279c80804620df22c4e1040620df22c4e1040f3963270cc290c3385826c800804f3963270cc1003128dcc79c80804450ccd3962288c30818793c8001e0c00),
(0x7831343401e1e183c02f07f8f83c3c0000000,0xc665a05080205048455acf7038a0d1a170c03c3b6e181128079ba2144a8800862219c53c81088c1380a34113210c138062415322062206053481138832882071e1230c138d00910a91020398a349112102031ca3491121128030e653da15883119c53c81088c1380a440d3210622902071e123020398a440d32102031c824152c18203986241532202031d882a852482031d881a85248007046214fc7d03),
(0x184c142c073183c021c20c599a667670000000,0x55aaf5830d7c021157b013eb060a3da6e48bca164e594b11cd1949100866a221e8b8623235c742103020080a06038803846281a2828a0090c28b0ef18a23048379e4c008100a072c8713183691682c8ca498369148348ab49a361148348ab482011143334eb28a3130049354130c313004935612800a42b8988b88e1d40e184e07),
(0x1854142c073183c021c20c559a667670000000,0x156abd60b663af80422af4fac1c68f6139164e594b11cd194910102432c1ea1c482e1f0c4508135c74a7108181004050303e28158083822080a238de6944808062914ef244c288c120de793003803110e0a710a380301122b70cc3841120dd2808a4a06d9122b51d83841110e12710a0804b391f0714c384101123270cc00310ae378c34868e2f8a06),
(0x2429142c073183c021820c7f9a467670000000,0x22a5d84114cbdd1a2040009c8a9d5cb66108ab5e2af68bcd3e8f724a1ab2a49100a4810a8e8b50f88ac96ad77c8c81004070703e25140ac040a290c3385826c80208a191871030e304e428e028c806b064520cb2c926b064520d22ad28c0e4720d20ad2204e628e028a0010480618ef1c4a2040281cb11c8c104c72822493c608082698ef1c0a2044089cb01c8c20cc5385826c80204e628e028c80910676201113522040281c712c8c20e47615024b4c20c406142d3c8c08044316501bce208c338585944020c026942c3c8c10404316511bce01281613942507948907c88f93e4b91e4036e3f8e0e),
(0x2829142c073183c021820c6b1a667670000000,0x54ea9582d974c211a3b81e2d179a7d828f69c5e50b261b9a332a20204706a970623c3a3d878b832030200004050301c1c0f8a05602208a191871030e2040281c712c8c20e47615024b4c208c3385859440002f0450941e539389392e47900db8fe38000c),
(0x2831142c073183c021820c671a667670000000,0x2a754abd60b65d308457ce078abda29f5838d1ed359355cd199524880811c1a8303a2d1ec3c7c6bba0640604000080a06038381f104c538de49440188c7292219300104c32822793c8691924a0b030d660db24a0b13114912076a0030ad290e27620440a92288723018f5102188b230591510e28092305af58c4200b2305b058ce20c026942c39a4002e0ce5942e54361a141e2e2450f90e38000c),
(0x2849142c073183c021820c5b1a667670000000,0x54ea958308457ce078abda29f5823da6e48bac9cac46ac652440290e08618220e8b41e1901810000603881398a240e110041201853bc713183691682c8ca4882298e160e51018369148348ab4881380a281a511841298e478e510041280e479a51180094204ee6142504d4e5f8b0d87c09),
(0x40540c3c61e0055803c03c61986ffff0000000,0x13a32cfa7e010885c3a6b79c9da6f57b8e0872e3dcc0785e3e8aa0513752e014190f8181c251400862290c151d7201485a48c8b9e56883288e151972008228ce1519720062290e15197201485c5cc1b5e449485ba2c135e549485c5c91b4af60a431c2060db211485ba291348f608228c2051d723062214e15496030201c882899e728201c88289de53062214e650572008228cc151d7200c43944160db200a439862605aa0083288e65056c0062214c159d52002019642898ef208228ce65057200008c5b2c89b9b36625cb79ade39909)]

private def rows18_4 : Rows := [
(0x41528434186c0780f03c0581d4ffff0000000,0x27552ab964c61156c955f0460c9d62f773854703986cbe60861eccd13341a818322801028180e0f88840184c559d9221885aa2f041a349885c5490c06d7841180c459d922862214e67861201885c54f0c1a24840184e6595922040184e559992202010ce559992202031c626964b2040184e4599922840184c459d92282010ca459d92308228ce079a1208622902079e0c308228cc079e120840184a459d9230622142079e123041180a459d8f302010ce4619722800905227d88a32891b8275f4c608d76070b),
(0x34c0c0f607807f830c30c781e0b3b30000000,0x560cb3d0081412110b8757c8d71100ee2e1c4b8745a983c211098d018321f010296a6352888e4e10203c4c4549e228a43c4c064a02082021a2713c6590622142061daa314258d880342e4840184c451d682840184a451d6c3040184e6515682062214c161db2002010cc459d5228009358b52503146263568228b24862214e6605b2006252da8030324800743c4a0049e03),
(0x3540c3c61e007f803c03c61986abab0000000,0x560cb61008442e1d47ac5c8d4488d8872e2d1ba60f08144e091b752e01004050303e0e128a16a6388d8a64540a439862605aa0062290e1519720083288e65056c0128535eb249827062214e15496030c53904160db201445950c138696883288e151972008228ce1519720184699482b8eb49285388b7b4526144589882c86d4862290c151d720144589882b86d49285488b7b44e6062214e65057201445952c1b45240201c844899e72862214e6505680080119450b0e341645150c148696820398a381251102019642898ef20c43944160db20062214c159d520000846a26cb39b36625cb79a07),
(0x24832343418660780f03fc780e0bcbc0000000,0xa8d60ae630081412114e2f95ec08249a0c91952d01f2c8e860724c3026500b57cbfc04060b064261f1880a29030598e808645bcec2aa2081526a0461ad2100233115159ca0814b9344919d000240536c278844c0cd3f0d0dae779c0a),
(0x4c430cc3606605e03303301e078ffff0000000,0x5cccb3f0081412110b874d6e078b4deec54186cb530109f6008a823aa18b8888281806204a030d876c8420ca239a018c80204a0399836c84204a038d866c84188a4386068c80080a438d866c84188a4306078c80080a4189876c8c08085309876a865216e081ed49d8204a0189876c8c080e6291435b04188a439a018c80188878440f096420ca2082078c8c200a1309876c0608085309876b86080a430d876c84080a4399836c845a80e3998f6864001f148b22be7a2a8a62806),
(0x30832343418660780f01f0781e0bcbc0000000,0x158b918ccb3da10040a090885d38be67abe089195358592c174765c3042930e4807cbf404060c82026221407c622142079e0a302034843695272020119481b48b482010cc551d72202010ce45196c282052d89134724020430cd51d6990009c1cdb8b79d0049e27d2407),
(0x24833043418618780f02f07f8f8f0f00000000,0x2b06332cee84010282423784e2b59e8d82419ab2a5a4681f1b1706ce4bb6ea2500ff01028622142079e083128005aa1486b602010ce44192a290248d6f0442c8020921ac1286648a43c0c2945c01820921aa1306748a431c627065101eb8452870c8a10008024db1202a15d3fe7c661f4dae70310f8320d),
(0x24833043418660780f02f0780e0ffff0000000,0xa8d5eb063328040a0908af99eaf604124d066aca968f88d20c311e0d930c0dd44a01b2ff030583202808645bce82aa21006a305e7594808043311475b0a0804490d463aca08246509876ac6290f030a517006100233115159ca080475a88d28e4080e6189a5928800240936c278844c0cd3f0d07d36b9c0a),
(0x43702343418660780f03fc781e08c8c0000000,0x2a1722998c0205048442e9c5f41141177383ca50a17474c11244a280406050644a2850161634491c500804838d455c48080439448b29d40804688d12228e080c4189074c8a290c0189074c82080869204d1952001e07e844b0cfa08ba2d0044a08),
(0x54702c43418618780f023c5e118f0f00000000,0xa8dcae6630081412114e2b57c8d822c5a70662355ce2c5ac6c5c6a86060f50d2d1ed2c862618135127e0080c0a0604c622142079e08302010cc441d2a28c00a8446b1672820120e35c92688c00956a3b04d202010e51224a74020148c3895072040184a441d2f3020144835c9063820348e254564182010cc48c90728a4348e2541801820425ab14871502021d46134659000a83ba001),
(0x50703043418660780f0230781e0ffff0000000,0xa9d5eb05b31cf40205048442ebe67c11a7068bc685cd98e8c0dc8630189d4d70101832251402a22181ea3a03058203c8c48b1a22820130e351571202092862645a5582010e5122ca7502011a236488a382011623248ca3820348e2645a418a4348e2641c0182010ce651571212853dac83a2b902021d8613465900088304b0fc338bc2713034e822d0044a0b),
(0x780c180fc19801980cc3c0781feffff0000000,0xa35c00814120d0885034205f3dc307c9643449226502040184e65958d20202146279e2b30c3388a4685d200c3388a1691d20020188e6595922062398a4685d2008128e20918ef114943dab84a2e602010cc459d9128c219ca06c5c409285416d7ca2c70c53906280632006239820695d220005037a328ca284830847a207),
(0x7c0c0c0f619807980cc0cc781e0ffff0000000,0x146b601028241a110b8755af373054950c122e081044662c9e23840184e65156c20202146279e2a302010ca451d6f3062398a4605b2016a6490913c6d71ac149ca320e358c53906280632006239820615b2200044244ae8c4c0d03009fa207),
(0xd0702343410660780f023c781e0bcbc0000000,0x2ad72318040a090885d38be8234d2308738b2142e6cc323a7b3e218987e9600818060987c622142079e0a30208a0626ad2751400ada813071482052e2813472484008cc48bd47282039862696512062218e578650002052da814871480080212401),
(0x3f0c0c0f619807f80cc0cc781e0f3f30000000,0x510081412110b8751ae6201ec48b820411198b2788e08085189e78a8c08043291475bcc188c7081856a8810061399455b080024d62d4940c5000d06e8c4a3283f8c09e0c3a208),
(0x1058c3043418660780f02f0780e0ff730000000,0xa8dccae630081412ad67a3581046ab9df081170623c308721898605db359c967e8080c0e12828381f140ad421ae08024277862028a40c166386201d6a240a1402012883649663820128a3649643883288e67861200623c0c4549002862214e678608002031ca468d51102010cc4549672a2c6add203c264820348e28a984182021e2613465902011d6a234a3900098383f0d0da8b62f09c4c07),
(0x83430c0f607807f830c30c781e0bcbc0000000,0x2e6659ecfc0205048442e1d45ab55ed169ba05c4397118dc9667466131a060a0622142061daa3040184a451d6c3020119481bc8b492854801619ab78a4398628065100a43c4c29320018628b0a454967692853a4c0402b696a14a2c03823692852e4f605ae00a4330e24460019495c90f605ae00a461a2271e0d19285c9e0619aa09287c96a804ce0000703f9de9ba5130278c44be903409),
(0xa343600f187807802c03fc61986bcbc0000000,0x196820102824221745bc55ee258c64eec6219a928485c8c87901848080c0c10061291a7728c6802e7a04c1992081ae7a052199208043391b2718a08043311c7934a080cd209ee41c6080467348928d0080c7189e59348188859440b09d45a9b2620501b92080cd389124906001b0be0ba702),
(0x143b03043418660780f02f0781e04f4f0000000,0x17231cf40205048442ead67c111f066ab9d8c2e21a94f70e43130c0bc7f8080c19060ac20344826a98718208994261dab188228ce079a0808208a9ac12066584100ce48c9462820148c3515712040184c451d6f282010ce48c946282089a4261daa182010e5122ca6502031c626965120a411df00202390208a9ac1486658201194c1b48b88007c383f09ca003),
(0x1841c3043418618780f02f07f9c6f0f00000000,0x2e4639d8040a114e33d1aaf58ca5aae7078da372c21958607b5c9c912767dbf5fcff304a091c4d1922304a091c4d20e2304e020da58c8420ca2385e6848020ca2305e7848020ca2399e1848008043311074b4a10061311074a8a18885399e18280080e6189a58c8810061311074bca080a79184d1922080c7189a58c880822c39912495a080e69444c195a6b2324a1c132c018885399e18480080e6189a58a087aa124a1c322c418885081e7848c001e141262f1209d0a85736b9f0c4c819d1c0c),
(0x94c2c434186c0780f03c058178ffb30000000,0xac5c8b263a10040a0956b3e488d83245eee73bc321a302321898de150080c1c128282c190f8a1885a46f541b2102010cc459d8a28a43806289a50082032ca2691471883288e179a12002032c826b14718203b0c28ada4182032ca26c94718203c8c28ada41840184a459d8f3020348e45c54228205b1aa144664841180c559d922062348e45c10028201198b228a39000883ca32893184a118bc0107),
(0x21832c434186c0780f03c058178ff7c0000000,0x152ac164c6010282516ad67b01a30483311ee92162045d0c978c09872403d58cf97da5404060c87056161107d600b1aa12466402032ca26c9471840184a459d8f30201124359ccc282011cc32490b28201124359cac302012ca34498430205990a1486c68205b1aa14866402010cc459d8a28009c293136e0828b2e05),
(0x5154370406660783303fc781c08f8a0000000,0x54c3b2a19087d634408681493530eca86421f58d102180514d4c3b2a19087d63440858144d530eca86421f58d10214030e0092b3a1c4d4bb90988480c33530eca86421f58d10212030b546b0532bd0116be702b97ee192a3581045841540b1722425291844aa120f631a16cc721a954c1e2e2206a767c35c000202018100a0b0ac2011c8381a4a28c5220e04c9c11061398408965020a402022925a330e110e450460431286b24a2bdc458623c0807aa4609042812d3284e9041011633c8b051411018b234698020228e26c2451a462b86743d208a011818b3b451524629d2e03c288928696445998a716a030436bd018140089ab1a09090202146269e4a3245219a91446871401058b2346880402186141e4a2818c4547b0fdf112a3205),
(0x51c4370406660783303fc781c08f830000000,0x1350eca86403f58d10214030ad3ea3722995e7c0102ab57ce09223608a0484a61240741a18e5652a565e31380aa172d01018100a080ab20a2a6986188cb2010a7942800226acec1c541040580c92328e0808a389b091460804680c922a8e1040680c922a8e188a74180f09240820b18a3269d41040458cf22c141888508107928c1888608107928a01230c8cfa80fc4a04)]

private def rows18_5 : Rows := [
(0x5544343401e61e03c03fc61906bca80000000,0x26a1d9508c07e4c8b04340a25a9876543210fac68810e019929f512995e8001a322dc12446b8960c193a3e0cb283ca567091b1498cb621ba94c311d8a8a10d01018100a0b064262228ce120a2694000806911228694c0804638d3241484a1b2039465b0220861814d2028e080c8289d249c818886594f20414290ca389307806290f030a4a78060805219511690e5a84c215af40e0080f230a2870c86a50e5b2510a8020c46594f20414290c7189e19280508646aca834240805228d11690e0805238d11690a082466a4ae2450080d238d11488a080c24a0ed1ba4208c128d079280022a168979a02),
(0x10434370406660783302f0781e08f8f0000000,0x2746332cf40205048442ead67b815f04724a122d5849998c2e970c0f6311fbe00406050301c1338c2291011818a188e408226940a0805230e0551c8188f0201ea89820824a189906996080433121251ca188f131208780a2924d72011099200220827ca002),
(0x141c4c704066187833038c47906f0f00000000,0x1582b98e76010284538e046abe08d359396532a84ad658433c9b12a5a0f170e0767e81804080604c202a0e26c2241862320e0541e40900485826c22b184008cc4829072820290e668e51106221d4603c259020820628c9a74862425ec0483050008c23a88cc4803),
(0x141c43704066607833038c781c08f8f0000000,0x546b17231994020508ab5c1246034608a058a41cb0884948eeb5630b8ac1897918b870153e01002030284a28898a74b80f0a240804a28e0659c8080ab20a2a69866a50e532322ac80804680c922a8e0804580c92328e1040680c922a8e0805220d66828a0820b18a3269d4280c4385034c4400270a8ce3202),
(0x18549470071981e030c20c5591e73730000000,0xac16cc20108a7980e247349c6b16139252b3622486c81354b872582443d9a507c8100c08050303e1c1802289c883160080a638de49444080a438de694440804580c91348e08052290ef80cc6886c8208b2c92280233122c3bc4290c1189e793006898b1a0909152689835a0902c9218987291004b4c208cc00e4d584a0804580c91334e00240d331f74a34b8d23106),
(0x844c4c70406618783303fc47906f0f00000000,0x151b915cca0102824229c702355f28624ac58b5634b086942c254b88a7f2e004060504c3e2b08085189a78a0c200a1309a78ac6800226a0ec1c52188f23120a780a080a4399a38c84100233120a41ca0804438db22c0c080a4189a78c8c080876c4501964290d23815158820820818a3269d25a9cd7c8882998188875180f096400210d0a831198320f80115c4908),
(0x904c4370406660783302cc781e08f8f0000000,0xac18e7a010282422175f3815ed150245ab09293185c38971186270453e1fc0203028181908085189a78a8c200a1309a78a060804a38db259200804438db22c0c080876c45019648002a18a2c69d6291b2720060c52104033121251ca0820a18a3269d64a18d339445be400200a12e3202),
(0x1204c1083868664602cc1f0398e6bcbc0000000,0xac5c4c2010282422174e33d80e28bca122e65a3585843970c090fe31191fa02070282622080ce39111488a20403714f2144c700266208d2c520808530a3271c6080f13124e608a70406620922c5208086395037444081c6620922c52002008ea46902),
(0x120541083868664602ac1f0398e6bcbc0000000,0x55ee061008442e9c67abd8316724625291732d1ac2c8d90d063042c38764e2800808060988820298e3411d110623bcc45416029c0099882b4914820192453b851302029cc488e4e10623bcc4941402820298e3748911020719882c89148008421448d7ab1a7aa05),
(0x1244c1083868664602cc1f039866bcbc0000000,0xabdc0c20102824229c67b022e9159b998ad68da0c8884182161c483e1880406070282622080ce39111488a0808639503744420405389d289862040530a3271c620403714f2144c700266208d2c52080f13124e608a080868945219dc70406620922c52081c6620922c5200200aea46902),
(0x20b010708626616013c23c699a6ecec0000000,0x12a618c95c4354c89c1bb040d4a968321057d5a9c806ec041e733ab897cc201028442e8b89c915f159323da6e472b55ce2c2910cd45a371ecb87001018100a0804588cf2240c1040488cf22c0c0804730e0594480804638e2594080805230e0589c8080c418907744a80028189ca49e2080433121289ca188c5081e79448080c4189c7944a02220a00),
(0x204c1043861e63802cc2f04791ef0f00000000,0x2733a2f98e7801028242217a3a2d9f2446b8a2ab18bca1aae68d4ad8d1b2b1e4607b241f1f028158080c0a38403291d2144c1040570c92320e0804490d072a4c0804438d064b8a002604519458dbac04),
(0x20151470982619603a823c76118d3d30000000,0x9d55cae5f08d1690ad704951ae24749da6e459356112b1b100ccb53ca94305897968dc1e2e0d5f00a000080806040301c251844591c11240c08052214ea80cc080673104e81642040a1157270cc08086395437484188e03160493c2080863954372c428c4f09a51400e002c08ebc7b8e237ebbad06),
(0x120851070862661601e823c699a6ecec0000000,0x2af58b898422174e381191492abdc4b08b49d1ed361b51aae7078b0a46a2d1ec3c861a0d4000202018100a098882019247138b030a308a4623c1138a3128c17c56720a21bc26549603820220e27412618622a8e07c16608800b866449223881020c37452728620964703c903081300a341dd1102039062419d029c120248340f149c1012483c4d048620960723cc090622c8e07c14608a308a2603ce490a3148c17c547202021e42341c518a320a460bc1138c5248628bd813881282461b85138c42c8208b983388130ce08964e10a3148247c5473081048657450730e20486583da130e014824839a33020388c48164e18620160723cc190e0088c48486e2800a07bb001),
(0x2815148398861c603a81f05407873730000000,0xabd62e05f308459ebf92a7980e24730a0cc48cca924b41b2058c831c9e94c1b4287876607b3f4080e000080c0806064500a1109420310e3595ca102032ca2511c718623bcc44412028623bcc4441212820214c271e4b1881009c61c8e55820218e3595cc1081300e3595d210623bcc49410129600914e134cc906231ca493c300020115661b8f220a33848289a4f008012ca1939a33080089c61c8e55820115643b8723000b84069513b103),
(0x20451470982619602e823c76118d3d30000000,0x9d55ee2572f8455ae05fc951ae293b09a728482c9aae6958d880b5171e54b2e0c160dc1e3e0d5f00a00008080604058201c8853aa0230800a8655c9c23081028455c9c33020218e550dd21020112471b8b031e29160830ced49e311608344f249c0099723b4905000a823af163ae8e237ec3ad07),
(0x124071070982619603e023c761d0d3d30000000,0x157b85ccbe61008457ce04f2bdc48e58b4d20d46a8d8702f2c4bcdc7b188ee1e4e0102820140a3549a43a000896a3a06e6820228e2741661820140c3549a43820128c4839a339c0091aa3b0d05820192072b8c2902021d6e1406a9020388c46960e18c43942088e4e10a3111e6044279020711aa3c8d058201488683943382011db02386a902039062599d028208096a3c86e68007c4232eca3803),
(0x3015148398861c603a81a05e07873730000000,0x157ac17cc2115f2fda1254f345c515473922eb38ca49683640a0c302f3d215fa1e1d8f8080e000080c08060a01425284c438dc2944008086389657306284c038d647444188ef31110480a188ef31110484a3040a28dd1590e20c41794d2040e18885301e78342188ef31250404a080466106e91ca08085389c6930620022315903b8670026628ad249608086389c593060804661c6a2924189e7811064c8a208121958f684e080823158793860029121a544ec63504),
(0x1201c1043861e638038c2f04791ef0f00000000,0x1530eca86421f58d1021e0292d5cbe63008142217bd2719e8d71309c8b294acdab1a07b1a372c2b250607b24170e8767c43a1e0203020181338403315d21448704038a0523b12401216898e8a86080e618a259388918b17a80c0916080d238a2e6146910b07a84d19960804470cb2320e0127080a83e51bac04),
(0x1241c1043861e638038c2f047906f0f00000000,0xabdc2e6572fcec020508a719e8d57b8984e45930e52d58d2d6372c21b64d895180ecb8748781804080604c622902051e0830e100cc574851204008cc47290729c100e28148ec4900485a263a2b18203946289a4e20a4328e294160186221cc58064a0062218e550650000098242aeb03203),
(0x21451470982619602e823c76118d3920000000,0x55eb0532fa2d5abe7044d5cbf8a3891d2769a8565296ab99ef08332d636413ca514b2e2c1b83c3b7c000140c0101810100b0ac442510065385064c08080862894772c60808628d4772c4280c3205079284080861894772ca0806491c4e2c0c080e23120593861002580c8831e4204a33022792840808618947748a204057185219d4200257185219d428c44798120a0e28864798120a0e408664bc0d2c24280c2205079286300522850a68c8002f11ebc581ee3704),
(0x1214c148398861c602cc1f05e07873330000000,0x170b997cc201028257ccf4f38922b37324946b43ba048279179e8907c76b759aac060080c0a204a0189c78c8c08086395437444080ce39151588a080ce39171508a08086395637444080f13118e508a08087315838b8418887315e19400700266288d2c56080f13124e508a080868945219dc880275a8892b98080ce39251508a080c729143938400210eea46902),
(0x554144c98781a183fc2cc61906bca80000000,0xf350c8a2065a3287a1724860d3eae5700dea8c8b4e4911ac068b491ec25946252d51b2d94a6c53478747b311419c02080a0560e098942028ce489a501020218e540d30102029cc2812291820214c281e481a0101d2f248a88a0009d2f234a88820208e541a501883119653c80e5200095e9234e88820218e540e501062219653c80e502012ce3245062862328e4939812820148a3345043820128e3245062882304a341e4a000494406b1abb451fb305),
(0x9151443981e1b803fc2f0701608f8a0000000,0x195864a0732dec4190ba24342a61d950c843eb1a204400a19a7d46a5702995d16cf684951aaf8ab062d275024252b36a83c6c775a9a16c7952cb85e585306cf60c1589482298e34053000403146141e4a206221c2081a4b292891a045158b7840099c3248ab384101543248eb3020111432c8e65940105ab330687041019c3248ab3940185ab330497020128837196728a3390c180a51020521d2f14468924531d2f1402889400898b1a0ce9020119c3248ab38203288292d8518203288292d8718089848dcedc5a523b689fb507)]

private def rows18_6 : Rows := [
(0x2454144c98781a182ac2cc61906bcbc0000000,0x560ae6300846f5454e301a2e260b4a4ee48baca31296ab996aa5221b074463d8ecf862281e4180202018100a0820f29d1249220806489c50348a804074bcb22222080648945032ce080a638d044c44080a438e06944408064894d0148e5086472ccd2b245086462cad349c18885301677282188ca0124b604a188ca3924e600a208ca00e4b684a08064894d0120e0808381c51348a208ca38e4e680a0027101afb41abb304),
(0x244c1443981e1b802cc2f0781608f8f0000000,0x2af58b815cc6010282423455f33e48c0714551ed5332d54a2f222563c303d920f83e153e0f20203028502b2902291c1034460804a28dc659c8814874bc521a221040570cd2228e0805230d657288080e4189868b8a081cb18a3261d40804658cf22394080ca38a4e61461040658cf22394188ca3824e69420804490d672a8c00260c5194502),
(0x28151443981e1b803a82f0701608f8f0000000,0xa955eb0572c97c22cf5fb424ae28aac22d2747b09c8a148acccc775a8e0f2a52c254f65c7c020180001010a3390c180a510204915a9120eb79600898e23472502012883719672a2531d2f1c028902012cc37154720602144141d2b30612144041d2b30c100e45145443841015c3248cb3840095c3248cb3841011c3348aa3841019c3248ab3820115c3248cb3940089cb3346c91400898b1b4d270203288292d851840091c3348aa384022cc1929a51800984e27523b6ed63905),
(0x144503709827816034c248761508f8f0000000,0x546a757b895cb6115f33d5d2557b89a52747ac5852850b5122b37bc20cc382b1e4dc7b648ed72080503000020b07044250804331207928a080e3312059384200c128d477204184e22920694400808628d4772c40808730965728620023718522a8e10065385866c08188a6205877b40080473106e81540804438d465c0a28c44798120b0e28864798120b0e20405718521a8e20025718521a8e31644609004bc631245501024b82100663858594080804638d459408100c5205879286100c428d479302002b15163b202),
(0x14150343981f838023c228781c0bcbc0000000,0x2a61d950c843eb1a204482829a9876543210fac68811109066a353abdc0b65f08de938be67a315cbf60345612758b91a92948b981e7721b69d71e9786cf6c9383286a807c000040c0201810160c8ac3e251888508207928c1888708206928a184e61022593884012d728c360560804458ce82b94208a638d816c003148c381b278443844391411710c0814b18912491c5802a9204c1b925002b9204c1b925002b4a04c1ba4200229146c51cc1008518587928c1008618587928a02320f168dc02),
(0x1151443981f838023c23078160ffea0000000,0x10a4e6d3482818efc0e104154c53b19082a7b3328087c04553aa8d5ee0572dde916be67afda08d47b4dcae6078d88679750bdb46e2e32914f8158000404060583822894c76bc301b245a80808a4960dc5a8080893260dc0804570cd2228e0804470cd22a8e1002550cf2238c1040450cf22b8c1040470cd22a8e1002450cf22b8c9220b7b44c71121002470cd22a8e30022291521b0e9218b7b41051125002292cc81b1c02250e8e627ee7b8520340cd2079c000a),
(0x14514709827816034c20c76118ffba0000000,0x9d544ae5b45aba288d6945984b248acc1e153c860748a0000808060e0a0442528c40798920b0e2886179892030e20023718b2128e20402718b21a8e20ca730a219300204a73022392845aa2993028711a0808a195d259cc204c018947748a080e4189c6540a28860798920b0e080c418947748a0804491c6e2c0c788666c8e82c18700265c8e82414001c0f1607beba37ec3ad06),
(0x21151443861f83802282307f978f0e00000000,0xa7d5ee0532d976f49c56b3dc08c4eb41c48e93b4da8e5948b080d76c3a6392d3c86cdc969807950354380004c6020182013400235248b131c0808518987920c0804720dc6920a1040448cf22b9028041698ec1c881888708206920a1002670c922a0e184e61022593880804448cf22b901888508207920c400225248b1b1c404025248b1b1c0810918992511c28022618ed1c8808043315074c8810086185a7920a10085185a7920c002c111251d168dcee83106),
(0x2454144c867982182a02c07f946c3c30000000,0x552b1702d976760108c4d3cd17127d60b18bb5dd11b9610c60464b1712e27152cdf0040302826281583841300e5611b219024a8ae611ab1820110c369e4c2862214e1419320020116433448c3883115483c80e4820194c289e4c2020110c341dac2820130e3345a42820111862c8e3684100da62c8e46062220e5549267020134e4341832841011862c8e368821a0e5549267000943f811a86b51f8005),
(0x2454144c987982182a02c061906ffff0000000,0x3d4c3190822e8d11e85b90383152ec2046a9e1685c2200492c54bb2a1908785a170888064b530eca86421f58d102260092d4ea957b615cb73e008459f1392301a2e279b4a4ee48baca3129758e9925c1a188a079010100c0a0c8703e0c0b09441300e5611b21883105453c80e3020194c289e4c2020110c369e4c282019cc28964c2020110c359dac2820111862c8e36862218e55064e004100da62c8e46062219653c80e5041011862c8e36810a42e25e046a1ad47ecf8007),
(0x28151443981f838022823070160ffff0000000,0x3cd431180a2ebe32805c103a0f52d020648bd11a3a19820c3454bb2a190879a96808900653530eca86421f58d102280094d46a754b815cb61167b81e2bf684955ee28ac5a4ed36a462532a0d8787c35438000406050584425200c538d826c820804450cb23996200a638d826c82208a7302039342080851898792cc280c438d826c82100c5185a79288188870820692ca1002670c922ace0804670c8a2ace284c438d829440080861898792ca0804638d45938810086185a792ca04230e523b6ee45aee0dced63908),
(0x3029282c0f30c3c0348218418ce67670000000,0x152a9d5eb0592d984221478b01e69f47b0a2ed58c900a4811c9e8365a1d8218c6c190181c0002030321c140ac040a280c220de79302290c3385626480200c728e029302200c338585940420cc538562648020d72520a73312208c338565944020c40594ec0c8c20c02614eb0c8c002909e5393e4b910d84ee3c0008),
(0x10f07f038068e1a3831c31c7c1f0b8b80000000,0xc6010181c12110b87447755f38dae387d9194ecb95424ee8744a00080a080485a4cc1c141060a3024959d00804628e0c41c8080465a07022921040628e1241c820ca60822793040810a309d058d20804728e0e518820ca6382229382002517b9ac29070804628d2744880804690e0541c8001a0c00),
(0x11150c438e1ec3803fc22846160f0e00000000,0x151a95c0a6595f33d189d5fb451d1693b0a2ec36a462532a16101b11c3c860d8a697c7c7c35438000404033a06221c2081a48290008d492344b7041011433c8ae304101123348aa402011123348aa40403146161e4a20202146259e483040099c3248a83820424625b9a45101009492346b70009394940c4104203146259e4a20202186259e4828402186161e4828402146161e4830009c3c5a8e7b83714805),
(0x14540c4c8e78c2183fc2a058106c3c30000000,0xa9562d8572c80422be89c913cc068a7d83278bc6252d78dcb072952d0d0c49a2826d66790201814130c870502b0603841300e55919219024a9c55918d1862214e1419320083105453c80e3020194c289e4b2020110c361e4b2820118e5591921820116433448b3820110c341d8b2820111662c8e360009394941483144100d862c8e45862219053c80e5041011662c8e36082199053c80e5041018e45c9832800a8406a1ad4703),
(0x60833043a61e63800f02c04791ef0f00000000,0x2a757ac16cbe01028242217bfa711b159330966e6738b2586a3ca50f6b83e2187e8003030040a098ad80089a81a8ce48622142081e283041015c33488c3862218e58865000009398940c410440091c3340ac3820330e2939a418203b8c2931a4180090207d01),
(0xf87000ff011e0479c3dc3f879e0f0f00000000,0x650080c0a0905844281a0e88deb0a38cac4100cc48c90728a431c2060dab104101623248c83820120c38952720a431c2058d8e104100d483c891480093dcd62cc524003c1cdd01),
(0x115044c311981e030c10c39966ffea0000000,0x9cce8b66145c4e4a8d57b0160c147c1a2ee594ace54c59583c6c521c0e4883b988d0502b030281c250108881009e53c87030a3398828864c018b526481c222698b549281c222682021cc580e4f1081014e27ca061880094e27ca061800981cd835ca535a1d355394f23a09),
(0x131042c313183c021c01c339a6ffce0000000,0x2733aa996cc28b57ac1828f612c9aac5079987044421b90a3414020140e0e0940002104c32822793c828cc4381826c8262d2a82072891a30ce22922193006a24a82ca979186a61142cca791820cc5101876c82104a690c11790e080a69105078ce20ca6101876c820805230dc579c83002428a123bc630405391ec1406001e0de5b958f0361a14388e3b08),
(0x149042c313183c021c01c339a6ffb60000000,0x4e675562d986908b57a3960c28bac9a8916283c80771c10c88583dc7c682853818180e0e094000228cc4385826c8062d305209288da6a25052cc978d8290e230e2193002040291cd11c0a6a6088acca7918290c3101876c8208082918ef1c0a0805228dc679c80805220de7714c28cc4101876c823002428a123bc63002728a1223c60805220dc679ca00230eef798353978f3bceed4308),
(0x14c042c313183c021c01c339a6ffb30000000,0x1399d54cb66100c915e8e60ac922c51b1007044422144e2815818140e0e09404220808539a2394040808389cd2140a28cc4385826c8062d305209288da2040281cb21c4c0808381cb2144c290c3105876c80080a6391e394442002389ccc140a001d0988bbee2140eef8606),
(0x154042c313183c021c01c339a6ffab0000000,0x4e675532d984028d57ac1832747b0964d494a446c523b8e1087b138a05606050383825010882028cc289e4f21a88492b329e461a88264b329e460201488379dc5302011643345e4382010e453448f38a0098e37b05120a1008e37c8d120c1008e47c8b01820148a3719e720a100cc28c8ef20201b4e42c222300084338de30688ef7c05),
(0x768135846701fc031c29c7f92e07070000000,0xb8dccaa610080c23655834dc8b259c22131a9590cf248441d0c821020a056220804439626940610411291f2718e290c3389014c801041031632710e1041131212714e1040f19a12714e10410195f2718e10411191f2718e290c3105074c8040c856240a399a0804773c7124a00804539206944608046391e594460804438e26748a20ca6105074c8020cc5389014c8020cc5105074c8028cc4389014c8028cc4105074c800804790de581880804773c8b1c6020ca66a0ec0492001c1600),
(0x114c142c313183c021c00c339a6ffb30000000,0x23d5ab061a057c037c46abd1cb060b09ca91733146c4021910b08510818101f2002728a0c89860808381cb2144c8c244701a75bc2080a6391e394442040389cd2140a2040728a1289862040730a3281462840730a3223c62840430a323bc60808728e068b44001c0a88b8713b89e1bbf06)]

private def rows18_7 : Rows := [
(0x1154142c313183c021c00c339a6ffab0000000,0x1530eca86421f58d1022a097011ead57ac186815f00a35608f612c9ca9162948ee382191042060407c2028cc289e4f20a008cc28b0ef2020192472c0513020288e379a5120a100cc28c8ef20a1018e37c85120a114803345e438a1008e37c8d120a101cc28c86f20c1008e47c8b018201b4e42c2223004642cd2e286813bbf05),
(0x1164142c313183c021c00c339a6ff9b0000000,0x2a61d950c843eb1a2045812d023d5aae61af8051aaf58305c6c2722412236331dc70432216108482e0840c080507c2020ce689650108009ca283226182019247140a68a30911c069d6f082019247140c5888100a27348b0188100e07148a68a4a43d69144ae688101cc28ca0328c101ca28488f18c1010a2848ef182019a242c04d380478303613a3b88fbf05),
(0x14c14a8313183c021c01c338aeffb30000000,0x13aab55edc5b30806912446a3984b248ad06c433520c8858420d50a960402818251400838220804f39612710c08050391f2714c080c238de58488290e130e22930008050191d279cc20ca6105876c800804628de784880804638de584880804638e057c8810410191d279cc921af5a8ce80d26a2491b1eb819420cc5389816c8000210d84f76efa158523ddd7c1f00000a),
(0x12c14e0313183c021c01c3383effd30000000,0x259cea11487eb1a0410e2051879a63210451157ce0c980946a61d950c843eb1a204600254a9786542310f1ea8811700926a61d950c843eb1a2045c02319d55aaf6e2d9840348922351cc29424166b41b1a889311aa152c2b040301c251400838220808618a27940a310e128e229300080c728a2493c60808718a26940a1040f215d281cc1041030dd279c80805028dd279c81041028dd279c80804520de7940c90c855b44834180805038deb714805200b8f7c1df3c004),
(0x212c14e0313183c020c01c3383effd30000000,0x1aa61d0c80573444f41c84185a9876543210fac68811a08952a5e19508c43c7aa204640249a9876543210fac688119008c6ad57ac16cc20146b89e68e60c5984e48bca120b283acdcd08952d06c6a2216076873913842040307c4a22310e128e2293000804f215d281cc0805030dd279c80805028dd279c80804620de7940a2002339a0c144a0804520de7940c080433160793c81003028dcd79c8080c728a2493c60808718a26940a68c855c84834181003038deb714818886081a7940a1041038df27148288c4081a793c61040f3961270cc28c4d3924c404c288c3081a793c80426138f7c202),
(0x115244c311981e020c10c39966ffea0000000,0x13aa9d50b65d45a355eb093a3da70672c1e52b3733dd8af807948710c1c9123d302e1f46a0605030381f128a004226aa321ade232586b043428b222566b043428892c96002903f1d3e363c635e2087fc5f10a5878d535a1d4f7c34f13b4eb844e63a16),
(0x11b014a8313183c021c01c338aeff4f0000000,0xd314e86a421aa8f900e22441b4d43a192886b13e403888906d530e86402bac6b900e220c1d5aaf582d984c75f0080efcb060b8d84e4482c9cb088cca9245221910f87231141e23275a14181f1107041044e37c9c53041044a3749e7304104483749e730832984161db2002010cc489e502820118e37b20520832984169d92020f899c1689320020110c381e512820114c379e51202014483735e7324d1aca48a1466083314e2605b2024b41da470d50624b435ca2460748833b00593561324a41da570d6f624a435cb2c5e748a33b00493541324851da57116f6248535cb2c1e748a43b003935013020119cf1a491808329dac02c26900c94621585376f03be05),
(0x214c14a8313183c020c01c338aeffb30000000,0xabd60b66100b89e68e58309c8b272c1d23088cad18a362191076723108408060607c4a280e088823142069e5018a4384c388a4c002014064749e7308311a45030e16880098e5830511820110c581e4f1820114c479e50182013ce5849c43020140e47c9c530400c064735e73020308e3796122040304e379608224d320837ae0561a89246c7ae0650833b0459356130a33b04493541304104064749e730c21c8806c105088230c2069e5028a230c2069e4f20008852158523d84fc2dd7c107),
(0x131242c313183c020c01c339a6ffce0000000,0x43cd31188229a9c1b865c04953aa9d50b65d45bcd60c147b0920b26ab15f00f290e0888437214b83502020140c070703e2514088a3201861482d38a23008379e4d086231ca48864d01aa8c92b121e36062310e169651004129a43045e43a487b9aa02e054a488398b029e44a48624ad5be045083298e0609b2088311a450b0e06820148c3715e720c1014e47b05018048c3796e563c0d86888d43ef23b09),
(0x149242c313183c020c01c339a6ffb60000000,0x9530e6ca421f58d1006520433c4d311882a1a9c1f065c04653aab55cb65dafa2de68e60aca52916283c803821910b06e428d45604040281c1f128a00422208a6385a39440288c020de793426aa324b0487956208a730e21934028c80618520b4e20c459182c381a022106ef798f08d4e5e3cef3bb50c361a04e1f0000e),
(0x415284c311981e020c10c199d4ffff0000000,0x10f34c460a2845716e195009554a29bc31087d610d08e80253530eca86421f58d1023a009354c3b2a19087d634408e0024b530eca86421f58d10236008d4eaa7542d97422ad92abd62d38bb9652c47bb15f0152b1ea605c3e980c43515828180e0e07c4a280101832222002538a1278cc052701f1d3e363c635e2087fc52961e354d6877c34f7854f13b4eb844e63a16),
(0x2419032c393183c021801c338ccd3d30000000,0x2a957ac16cc21156b81e29e4730584906a4a5cd2a5a315f036201982a843da143c70109da46b56bcb00c0a070000808060703e2b01094832898602c2d38a030c4169e4f20a13088379e3200a430c4161db200c1390a280e5100413c40593dc3308329cc060a4d084101a45244e378a23048379e32004103ce5945c3308301a450b0e26800c02c68505423537d1f22407),
(0x115244c391981e020c10c39866ffea0000000,0x13aa9d5ee25b2ea2d1ac060c9d1ed38c2ce54c507948f2831c91261313ecd06a0e03028381f140082c22609a3928872a1660ce28a88d2c960808538de6848420405389f281862002530a1279c62040530a0d79c62002538a1278cc002507f1d3e363c635ca5354d64f7854f13b4eb834e63a10),
(0x4027808700f006c311f11c5c170ffff0000000,0xa0d0aba010181c22170e9b5e3028b49ded18954263b2e7e8f0e23d230101819290e3309816c805a90e8a4120be0290e3105866c805a9107b8d288120804620d475c8a5a9cf824110c9020ce5105866c8020ca7105866c800804a28de659c808046728e81bd620cac102076982104063915258ca20ce58b0d0049a104067a8b21b9620ca7830d1049a104c028d6754884a1cf5a9916c2408046391455c8608046291475c8608046395445c86001c1400),
(0x400f809300d8078314f14c56158ffff0000000,0xa0d0a875d0081422170e9b5e30279c56332a84cae3b0e191284860444b87530010201819080c4395435c84188e5311816c805a90e8a4120be05a9cf824310490188e5305846c80188e5205866c80188a7205866c800808a189e659ca5a906782048b825a906782018b88188ac0820769880808638d52588a204063895259464a18770a2d7c064a187809ed8b8a188a7311816c80188a7305846c80188a78480d099808086395435c840808638d455c84080867c84b19d408086389525946002016dea3f4dd36f37cc858d385d4af2f7b4d5498fbca863c9de7c814),
(0x4063809300d804e314f14c56158ffff0000000,0xa0d0eba01028442e1d36bc60515934a1ed1984c765cfd870c8e27d19981103a01018100a06038321f188a7430d1041a5a90e8a4d2041e5a90f838928992188e543090045a5a9c6782049202080c47286f1496080867a86e1496188a783031049a188ac202076982188e58b090049a188a7830d1049a080867a8ee1496080c4728af149600240df2e3ff37cc34fcaf27774d63e0a),
(0x405c809300d8051b14f14c56158ffff0000000,0xa0d0aba01028442e1d36c0a48f38abd631297bc66132b8ec38785e3e8ccc088970e9fa0203020140c07065886b8b048df1116a43a2934890796a7490934490796a741e834644496a73e0824646482022862799672862394c1611b2006239481619b2016a419e0811d1096a419e0805d120622b02081da62020218e254965192861dc28b5f0192861e027b62e2820310e550d721020218e3549622862299903b80d9020218e550d721062394c4605b20081018e2549651800985216f2f7b8fd374dbcdf2a17f253552bccf214934e3e11),
(0x40538033019805633c33c00781effff0000000,0xa0d0ab801028442e1d36bc60515933d60d0794c6656322f090c08970158d4fb8e86dfb0e8fcc0040604028180e08062315876c885a9d07a0d191125a9d2424d1241e5a9cf8209191925a90e8a4d2241e10460311876c8a290c7189415c80314e4185625480310e5185625480290e618562548010460391866c8a08062391866c8a290c718562548010460315876c886b1cf824110c904a1467960b74484a1477920b8b8a4a1477122b83cc4a146895cb83ce10464602463b4a0806460a463b4a0808c289c779864a1827022d83c24a180809ed7446290e6189415c80310e5189415c80314e4189415c80290e6081435c84310e5081435c8408062311876c8a290c7081435c8400281ff4a40f454af4149f3fce08),
(0x4c5880b8008e053b1e31e04390effff0000000,0xcb42ae80406070885c3a6b89bd20b0794bde33098ebf61c5e301c91004050384104485849863841030a7849a6884101e0c2c87168a430c4151d72002011ca4619b2182011c83619b228832a84079967082011c8369a2c282011cc38b9852083314e25057200833144151d72002011e0c2a071684101cc38c9852083299ea3b8125800703a194e21c03),
(0x403c80330198061b03f03c781e0ffff0000000,0xa0d0802050483422170e9b605248ac1a332a1e1c4488956b905cfb8ebf61ca5010196a43a2914870796a43e0e04a22496a741e91c452404119540918eb202019542918eb21ac73e09244b24128509e082dd10928501c28adf018c5390616899200a439861689920128619c48b60f2928612067b5d138c53902060db2100078344c12d4a281499042736433f4c340b),
(0xf5880b8008e07fb1e31e04390ea7a70000000,0x65a100406070885c3b8135c4d1d0583a463309293a23aa787180e48859010140e0804720da68b0a20caa101e659c21041121612618e1040c29e1269a210407830b21c5a290c3105475c8008047291866c860804720d866c8a20cc5389415c8020cc5105475c8008047830ae1c5a1040730e32614820ca67a8e80496001d0ddfe194e21c04),
(0x284c242c273183c020c01c599a667670000000,0x54eae5b30d7c021157b013eb060a3dc917942c9a9296235632922010cd4443d1b90b0f1e188c8e810818100e020a05602200e118a068a0a2002389cc8140a288239180d3bc82002389ccc140a2802430a2d3bc620d87695024c8c2040381cb2144c20cec1164d400c20c459180c385a20c459180c09da002b0a88b88e1d40e244e06),
(0x2854242c273183c020c01c559a667670000000,0xa9d5ede5b30d7c021157a7d612747b0a2eb26a4a588d58ca48803821960f46e428f0c4506cae07621030201c0c0e0a05602098882018a453bc913020110a35b0ca38a008cc28b4ef20833b0254492030e00c443829c428e00c0448adc330e10406474a22308329cc26064d00a208de6234e090e104443849c42820148e37c5c628a208e46034ef20e1040448c9c3308311646030276800b83b8de30d21a38a05),
(0x405580330198055303f03c781e0ffff0000000,0x283420885c3a6d78c0a4af38ac5a4ef5834a5ef198d4ac423c2f1f4667244b91ca15173ee191d973f61d1f98294000202018100a060396a43a291481078c53904060db208c53902060db2116a43e0e0ca22496a441ee1ca20482010ce451972296a741e814640496a7490914410796a73e080464248a43984060db208a431c61609b200c43942060db2102011143918eb284119140918eb284019141918eb282019142918eb29ac74909344907928509e182dd1012850de082e2e092850dc08ae0f112850a2172e0f18a431c606899208c5390606899208c53904168d9200c4394606899208c43944168d9200a4398606899208a43984168d9200a431c4168d920128619e5835d1212861de48362e292861dc48b60f312861a257360f38a439861609b200c439462605b201421ae080382748c43944060db208a431c4060db20840184c451d722800c09c9ecfde94939b7c520f4f99cf341cede852a261304b5251f9042779cd90cf4419)]

private def rows18_8 : Rows := [
(0x3870387608f82382e02e07f9fe78780000000,0x2a61d950c843ead42047c0c1b87654329a10f9aa4411e013269d950ca6043ead420478041b0080c0e090885c3a23149be60986f28c9c0420ca6740f203e210407620d21b5229067838d2045e10406430f21a5a08047620ca1b5220ca6106078c8008046291876c8620ca7838ca045e0804638d856a084a00c1055259da0804730d054b08080e228d064b88080c228d876c08104e028d26448803100e00),
(0x4027038701fe06c311f11c5c17078780000000,0x9dd06ba010181c22170e9a516f193bda5492958d9af2c8ecb9fa3c38918080e0986441019ca3c868582011dc83306a482011cc34152a20833962c34012684101d482c86e4841300a359d5220201292833d6770410292834967704101dc83486a480078240101),
(0x400f039301fe078314f14c561586c6c0000000,0x4ee8201028442e1d33a2de3289524a562c29205d11d19129883a98008100e098646229e12034266020218e2515681820218e550d681080384a24192c182021cc24152a182021cc540d2a1128228208ba47582022928339677928005ca248ef58202190a3c849582021d4833c4b488009d4833c4b4881380a24193218202190a3bc4958800990a3bc49592852c208c9e47020390a241932180074463e8ffc803),
(0x4c43800f01e005e330f30c1e078ffff0000000,0x17332d0aba010282422170e9ade3028245e352b7e8c8fa3326229c48386474751f030281c19188a4385866c80188a4305876c80304e3502442ac4080e628d645484080c728d6454846b1f1724501c9018885301a78b0230407289525906080c7209455b863040728d525888304e0209655486621af245237404621b01452573c800210de9a2ce7ba58aa31f13a48d3d58afd48a2290e),
(0x3330333601f80783c03c07f9fecccc0000000,0xa1ea50d9443e6ac200db00cc2a987106543fac688036303c0aa4421d950da23eb00d8300fa1076543298b3e21a1240330ea61d950c843eb1a204940c55a9876543210fac688124030f28c841da61508fac6848004d4a763254981022c6be121013468c9d842615086acf848404c5a1054329876b3e21a1220130e840c95261dac23e684840474a5410769832f886ac120011c68c841da6152cf8868484045ca7654329810fac6881230115695041da60cbeb1a204840453a1054329876f9a22c1200113684150ca61dbe6ac204840447a7654329810fac688122010f2951d84260c9a23eb04840435a76543298106be22c121010769d950ca6041afac204800417210a94365876be22c03600cceb35d00814120d0885c3a231499c04060987c4a2b30ce2286048c80188e6292018c8008043291876a0c290c7081c37a04314e4189c17c805a80c18910491a4a00a2918e68565a84c08208899a188066283023564a08a081cc79565a8d0189cc79225a8ce29208889e5a8503998e68225a88e39910481e398448286e045608085189074b0c188c7082058b0830ce2292018c80204a0399034c84200a1399034b84308e3292018b80188e6082058c8810061399856c08310e5189c17c00290e6081c37c841612195324052fd0f4bd1f3e2e007ce0a),
(0xf43800f01e007fb30f30c1e078bcbc0000000,0x65a15740205048442e1d35a2e05048bc6634777429c664c893898b1b41c323a3a8f80818060503862214c069e2c082031ca450d681020309483bc6b48c101ca25496418c138d40910ab1020398a359152102031ca359152112873d6a605b000c101ca35496220c138082595521820349483bcab4820349483bc6b48008c33a48b39e8abc48d3d5f522b8a2290b),
(0x405303c301fe05630cf0cc661983c3c0000000,0x27741ae8040a110b874ce8b78c99eb2948bde562c40cb25cfd19178fa94010301c130307cc238c20615a82020398a440d2a1020290e650d6810c0384624152c2062395913400d90c3388a4605b2012831e4c0442e6820290e351972112831dec0442e6820290c351d721020214e354962302031ca24113218202194e2a04b9020218a271e4a18202164650d6e1000803fd682e1a82a30004cf07),
(0x405303f001fe05630cf0cc661980f0f0000000,0x4ee8201028442e1d33bc64cf594bde5681973f4645e3ea507496040281c1301064c238ca4605a8006231c20615b22080284e650d681020214e35496230623b020899a520202286271d6629287c56a615ae906239a32034256020290c259d5218c3388a1611b20128215ea344ee58c338881615b20128238e6531659128228e574566906239881615b20128215ca3bcd259282164a344ee586231c81615b20081014e3549623081280c259d52192873c9262da65020214c351d721020215d212c665000745cd082a3082fd605),
(0x4053033301fe05633c33c00781ecccc0000000,0x27741ad8040a110b874cef19323deb297bcac592c19178d4944b4c0040a098301c1908043291876a0c200a1399034a84290e6081435a04080a4189074b0c0804339592690c0806560a4733484a1f15a9856ba4314e4189415c8008043395866c88310e5185425c804a085928110b964a0857a8110b96310e5189415c8008062391866c8a08085189074c8c10460391866c8a290e6189415c800804339192698a4a08e0814c596408085748491990001e1453240007ce04),
(0x403c033301fe061b03f03c781e0cccc0000000,0x9dd0402050483422170e99d172479bd494714a2580413030642010ca451d683080284e640d2c10a431c2060da811287c56a601ae9128749ac5156f21287c56a605ae01287b9ac515712000581fa18994b90427004d90cfd309),
(0x4053030f01fe05630cf0cc66198f0f00000000,0x9dd0402050885c3a6978a364d297b8b25cfd19178fb1a01018260c0707c2010ca441d2a30202906251d6830202146251d683040184e64152c206231c20615a821287c5ac5096e91287496a605af00c3388a4605b201287b96a605b101287c5ac50d6e106231c20615b2202010cc449d122820215d212c6650006836300c4cf0c867868494703e004d00b),
(0x4055033301fe055303f03c781e0cccc0000000,0x13ba08442e1d33a2de32593bd652f7958b0a466108f0fa942d258000204028260403064a431c2060da810202906241d2a302010ca451d683020188a451d683080284e640d2c1080284c341d32104008ce4549662880284e34193210a43982060da811287c56a605ae90c539060609b20928005ea244ae582010cc551d7220c53904060db208c439460609b20820214e640d321128005ca23cb259280064a244ae5880284e2419321880284e640d3210a431c2060db2112873c1262da45080284c241d321840184c459d5228007c6399e851f0fd4b531252804b367440b),
(0x98b01f70009ec7863c003c0791e8f8f0000000,0x5ccc75e0080c0a0908850342058c19232a8499a5897879c91080050102c191040588c923b4c290c70816362040804d30dc58448290cb520ef03121040668cf22422290e60816363c40024c5a9283149001b07f5c0102),
(0x7d013b046e01f8023c13c7f85e0f0f0000000,0x171b9984cb5f0080c0a11c12c5a6e46a39652b38c958f2832d1b90a5c381f174dc441fcec3211094502b1040478cb2344e410a66240a09da290c7189014c80290e6189014c80310e5189014c804a08c928ab399a080435b8b0245e00250737a4390bdbf6bd9537d808),
(0x4c43030f01fe05e330f30c1e078f0f00000000,0x659dcf2ba01028242e1d33a2d1af7958da58fd10a500c0a18885081876a0c08043399054a88080e6189455a0810061291074b0c08043311074b8a6b0519111048ca5a80e3991048640015078d049e9a2c123a58a82a0fa3115fd5007d48ae280c62912),
(0x3c43030f618786180f00f05e178f0f00000000,0x196775f0081412110b874466745ab51a2c1b4b0f2fb65ab20d1995c750a0203030140e18885081c77a0c20ca2399c17c80080e6189856a08188859440f09dc10061291074b8c08043311074a8a08043399054b08080c7291836a84081096a84c1c96080c7291836c84001f0a274017709c04),
(0x733600fc01e07803c03fc7f998cccc0000000,0x4f6bc01028241a110a068402633a2c58664b98132020504c440608062399a574884a00a9348c285c290e6189e184804a00a7348c285608062395a6748808085189074b4c08043291a7720c200a1399034bc408043391c66c8a290c7081e382040020f62d494149290e6081e3848400170c5314b8bb8204),
(0x2cd01cb01ee067800bc13c0781e8f8f0000000,0x18ccb5f0080c0a110be11a6906a39a32e73bc6cb46e42970f8864c371ba7f3b0c81004290c7081435a042914662c0909d0290e6081435b04310e5081435b44510a74198d9256001f05f6cdef6a43537d806),
(0x9540c4c8e86c1e03fc30c41960bca80000000,0x29f51abdb4a65900a2d5b13922355ed15849d1ec38c4a46cc73725a3f301a188a0df621e804040402818100b070502b0706420194c289e4a2020110c341e4a282019cc28964a2020214c281e48182010d062a4e4502029cc2812291820110c341d8a29c00c1483b6264820118e541152182010d062c8e45062219853c80f584100d062c8e45041018e3449442882199853c80f5841011462c8e34041018e4549032800b0406b1a94703),
(0x11150c438ee0c0783fc380581188f8a0000000,0x29f51ac15cb379c022d5aae684951ac08ab062d27502c62eb2079998cc76c36488a6538f86af843820140c74064502b200a638d0254820808518947930c280c438d025482284c7202239284100c51850792c8200c538d025482410a67245204140804730de592c81040558c923b0c1040458cb239980804478cd22ace414807244d34141888708206930a1002678c922b0e410a67244d04140804558c923b0c0804638d6593c81002458cb23998002a1229bb71fb6204),
(0x28540c4c8e86c1e02ac30c41960bcbc0000000,0xa8d60ae5900845391357b45c4d293c5d871894b9858381d118dc3b3e0d0c450010300c0805058502b0704c20198e5411511020290e381a51102029cc2812281a200c1483b0ae4940099c81b4514820194c289e4a2062219853c80f582012ce41c1462882199853c80f5820329c8144724800982bdc01),
(0x2454304cb88619e028c2c05e150c3c30000000,0x2a353ab95cc20108e015abe67c4e489e57b45c68f723106c405ac6e585652860f4950d91890fe138a9ccf8010100c08050302628158382010d462ace46020110c341d4c2820130e3345442820110c351e4c284100d462c8e46062220e56c9267841018e3549842820128e4341832841011862c8e350821a0e56c9267841018e4649432800c02c6bf746a03),
(0xf807f8070e7039c03e03e07c18ec7c70000000,0xbe010181c120d08850341d118a58c0a308e0291c37c820804620dc77aca080c27b86c21d6080c228dc879c8081c23996463c61040728dd279880804628dc879c80804e6acc83bd8002518292829073002728dd07888080c228dd279c80024f7358b1041000e0c00),
(0x19043082c41303f0019c2f06983e1f1f0000000,0x2ad572f98402110a5259ec082305c6e48ba420e9151b9e3481221b0f6482e0f4c501050301c2804088c1040447c985382011a441c0ae39492c9077b56688201188361dee28c00bc6282d8428c103c828498728c00c0647b58238c1040a47c98238c103ce284984286209644044ce382019a44140ae38c1040647c9823a453c5481ac8648201148359dee30c103c628498428622142089e4e3020292461406f38009047de538409100105)]

private def rows18_9 : Rows := [
(0x1445882341183f001cc2e86e0341f1f0000000,0x546ad582b97c22ad5f2fd5ee271c1a2e9061ca545088ca49cf2b3b8e0d418179b0364843180c40a0603800040b0945013308e520d015400280c72050353c4394ca20112484408085189ed338e20ce6286029440308e42820392821888608207938a280c4389e39282204a638de29440394d2205514006188f22020e69821888708206938a38c5220611698a3086091c8a0c0a080b2209ee598608085189e7938c2841220df1598e280229188a1bce08085189f2338e100d22054e6146280c22054793c63081220d50614e002b1613e4502),
(0x90548c2c41063f001f02ac698261f1f0000000,0x546b0572f804234a702bda2c193b4d21295135632923ba048639360e8b47b432e5fe50050301c040305856253841019232694c380302922868cc08062395c694483841120e12698a28860518880bce18022395ca244c08067209a68b8a380301122c68cc384102923268cc3841130e12690a28c445181209de08046910702b8e080a491c70144c18825710cf38243841110e12690a188a73114193c0188259100f3b8c08046710b038e4384101123268cc288645181209de002714f83df02),
(0x10087007801fe07f9d1dd1fa3970b8b80000000,0xa1804060704844281a0e88eec6989c9e551a964787c50220281c1c104063911248ca20ca7081866ac40804620d27520a290676acd204584a1468022293824a150301e2938208046820aa1c9220ca710566648020ca78accd0498104c028d47448808046820ea1c9200180b00),
(0x1003300cc01fe07f9c3dc3f879e0f0f00000000,0x7a698543210fac68803980331daa6150c842cf88680e50033a897654321021ab3e12610316a61d884150da23eb049c40c3a8976210543b3e21a12610172a61d950c843eb1a204a04055a9876210543fac6881261014ea61d950c843eb1a2049c403ca9876543210688fac126100d6874400814120d08850341d11dd8d3139345e54343a0fe372c8f4bcb028158080c0a0704ca431c4060dab082010cc449d4829285382078e3010a4398615899201285480178e30112850a4070e3009285386278611012854052705f10041180c451d122820188c451d1228248029dbd2be2f86460a866375f31214f15d260d),
(0xc03300ff01980661c3dc3f879e0f0f00000000,0x4c53b2a19087d63440951806741b10040a0906844281a0e88cd3027abe5f83f010940c13200a1399c37ac4290c708163638408043291074b8c08085189c77a0c4a010189d17854080a4399c37c844a1407b8521c024a1407b8501c824a02a189d178244a00a93850185e01150af8832918dd0054f4989c08),
(0x3833070f0e1e3878330330661e0f0f00000000,0xa9876543210fac6881290e0ce8001028241a110a0683a23135d0cebe179b18ccb01028bc1c290c7081c37ac408043291074acc0808518967620c290c7189c17c80200a13996363840024d62d494041002507b9ac59490806231147448a0116084792602),
(0x20538033019807f82b1fc3f801e0f0f0000000,0x502855900814221a34c0a2b267241a0f2973466352b1897066601f149d11b86c7a5e08050301c13290c71012352020804339572610c10464582463b0a0806458a463b0a0808b289a779864a0af3122d91d44a08f395b191944a08f395b171944a0af311cd89d44a0cd2920f91d410460311875c8a1040339572610c08062311875c8a00230d28f5d2891b82612846424c6080a),
(0x203c8033019807f830dc3f879e0f0f00000000,0xa050802050483422140d1a6052471455c9068cca8905c199fc58e88dbae1a02030281813314e4185825c80290e6185825c800804331127520a4a14e081b1809e4a14f081b270a24a04a9340e08e0002006f84dd4794f9189c06),
(0x20538033019807f82b1c3f879e0f0f00000000,0x50e880102844281a34b820515933920d078d4ac627c19980e42c7442a372c75c780406040281813314e4185825c80310e5185825c80290e6185825c8008043315275208290c7185825c804a04a9400e08e24a00e189b078544a14d081d2809e4a14d0820f909c4a02a189b07824189098c01209d4080475208e28d2310e51896164804a00a9344e185e310e5081636484290c7081636484002310f8e46f84dd53c9c06),
(0x20558033019807f82a9c3f879e0f0f00000000,0xa0508221a34b82050392b8a2b1693c1a0f2973466352b0f0ecb87c120ccc0724583c58e88546e58eb86c7a5e00010100c13290c7181825c82314e4181825c82314e4105835c80310e5181825c82310e5105835c80290e6181825c82290e6105835c8008043315275208290c7105835c804a02f1022d90d4290e6185626480314e41016364824a00f185b19094408608248d0b9440860824ad0b944a00f185b170944a02f101cd88d44a04d0820f90d4310e5189616480290c7081636484310e5101636482290c7101636482002c16f8fe277de13754f06),
(0x27b08770011e07f813dfc3f801e0f0f0000000,0xc6650080c0a090885035767241a111a869c8fc890804b30d858448290e6081034b441040580cd2244e1040382cd22458290c7189014c80290e6189014c800804638e257c08104033121259ca4a08d928ae399e0804372cd0245800120a5424202),
(0xff183330663879c3c330661e0f0f00000000,0x57002050483422140d0804c674ab280406670582010ca441d2b306231c2079608212812a4f0442380202146259d883080284c259d8d1840184e64152f20202906259d92312802a4b1446160c3388a1792120020290e658d921128548207b2025862398a4786120128544207b2025862398207961220c439462685cf00a43982068dd210004440320a83e0045705),
(0x87b01f70009e3f81fc023c4781e0f0f0000000,0x31804060504844281a105e302c2834aa130f3922222800501038161040588c923b4c0804d30dc58448290c7081034ac41040668cf22422290e6081034bc4104033121269ca0024c5a9283149001807543d702),
(0x615051360e09d8023c03c7f9d04a4c0000000,0xa9876543210fac68812b063429f57b814cbf5d45a71e28c92a7a2ae44839631296aa49ad098d03c58668504a165c108f92ea8900281c00020202013128a056060e088403946149a4f21282154c3ac126841180a471df23020111e3320ae3840091e3324ae38a0390c34093208a120d870444830a33988080a3208a1390c340a51008029cc3409320a452190c144296820111c33c8af3020188a471df23040091c33c8af3040184a471df23004c03ce037d5192648f9ca71f8a691fe6f97e40d),
(0xa15051360e09d8023c03c751d84a4c0000000,0xab55ee0532fa2d38be57279849072ca5aae64935a352b1620424680a95a5c182c478f6852e1f042c9541300008050380404060402625140ac0c22400875a42f2aa4200a730d024b42003402380df927e8548a71f8a6f9be40a),
(0xa25051360e09d8023c03c6d1d84a4c0000000,0x55aae532a97d169c56af9e28c4f39250c38c355cc928d4ac1e669604a38152b060d87b429f098000402804040604026250308840091e3324ae3820111e3320ae38a0390c34093208203946241a4f2080394c34093208403906149a4f288029cc34092d0904281890a8ed90613104089e4e288128e47044483020248c24394518403946149a4f20402c8c14b964182010ca471df23000b438e0f9e4829c7e1ffe9f9be409),
(0x18d0051360e09d8023c03c179d84f4c0000000,0x4d43b2a19087d634409580c2b56abdc0a65f00816ee8b56a8120a172b11cca3628b0a8682b160b8883b2e07a0805038202515818261c188a6082079448914e64b02d1a20280223922c1a0c080a71890694480804530e2793880804530e2743880804678cb2244e91ca64b02b1a200804728de69448188a7082069448410a76a42b0498100c4185676b8a410a76b02b04920804470cb23c4c080922891151c60804478cb2344e410e55b02d049201251192a4802),
(0x849052c61309f0019c01c5b1a61f130000000,0x6a987231054d610bb0b280a8a754fab5c0a65b5f4951b2658349c92848b12109273900ee811c060887a2d47c903503028180e02020201c20403399d2140a10024315d21bce0804590de733881002520df2338e20823395d2044c1002620df22b8e100720948f71cc10023315d223ce414c34c84a3bd830c8261c080c8a01260afb040fafeaf7c7c0d80008),
(0x8a1052c61309f0019c01c2f1a61f130000000,0x27556ab94cb7465f4951aaf93349e927722c9871995315ce4040cb4706a0c1b1085a242186a0606039e4040404004221046620227938a1002620df22b8e18445890123b8c18825890123b8c0808718a06938a288c7081044bc610023315d223ce10024315d21bce28c8261c080c8c28c4821a4c500e002a0a103dffb54e04),
(0x2415051360e09d8022803c7f9d04f4c0000000,0x29f54b814cba8b70409192557b8a091548285cad57324a131a078b0cd0a170ecf82405038202815818a1390c34093100403146169e4e20c33948080a320a272992c0c8688041011c33c8af32272992c0ac688041011e3348ae388029cc240e4d08a1390c340a510080298e168e4810a2310e36865000403106169e4e280090324929fee54a4b1f8dffa7e509),
(0x2815051360e09d8022803c751d84f4c0000000,0x2ad58b8174be8b5f38204ae6041140c248285cb1894b55cd2a51c68a8680a95a5c182c478f67c4bc8048e964800100a070080825140ac0c22080e51890693c81040678c9229dc200a6385a392041002470cf22bcc20041914c81b4e00320538151fba49548a71f8a637e470a),
(0x2825051360e09d8022803c6d1d84f4c0000000,0x2a957b8174be8b56af9c1024630208a058b9250908c39a549284c681e66744b0d10b0a958306c3d9712f208b36400080500808250308881394c34093100403106169e4e28613104089e4e288128e47044483020248c243945188008a453b46830403146169e4e20402c8c16b9641880106453206d382010ca471df23000c028e0fba48f9ca71f87ffa55109),
(0x24150c1360e09d8022803c761d04f4f0000000,0x154ab174be11a2af9c102572fe4ae282455409072b55cd2a84948cd0a1c364302f3dae03c7c910d61a4c040281c00060a056063960c1991248a2288c72020393424a0ad3b20b94481040678c9229dc28cc7202028c82288c438da19400614f02222d3492692455200c32d208062291c77acc691526200512d2002d0a547e8548df29c7e29a4708),
(0x2489032c6130e70019801c0f82cd3d30000000,0x2a353ac5c0ae5f08ab51a9f58349e8d35930e52b395100cc15351b108463707814b56b8181800020201c160e09456021048618227938a280c7105445bc6104a638de48a00300e428e0292820804568de73388314e3105446480204c728a03944010483315c7944028cc4381829282908a37a08e0452288c138de48c8028c8061c4a0c8c280c31054793c828c0451c4c0c8c002a0e9103653b7d1f3de06)]

private def rows18_10 : Rows := [
(0x70f670cc19801980cc3fc7f9e0f0f00000000,0x13eb201028241a110a068406745b981e7c46b8a3c484b808180810061399054b4808085399e3940408085189e7820c08043311074c0a188c7081a5720830ce2291a1748030ce2285a4748008043811064aca200b018567788c188e6291a17480204a3802463bc408043819054ac84a04a9340c08dc202022856333ce290d01822259c2308e3801a472c2308e3811a172c00020731483104130867281b07102314e418a218480188e6081a574880017150c82a0f866120a506),
(0x248503b06118e7001c804c0f8344f4f0000000,0x2a353ab5c0ae5f08ab604af68bcda5275024164c383ca566922919902151c1a90846280296ad7960301cf2000100c160e094502b01088201188381e4e2841012032c8e67040092032c8e670a0310e278e4a08a231c8150d920040092032b4e6702011603248ee30a031c8150e4f10a1310e278e320041019c32c8e480623142061e5020a031c8150d6f10202146279e4e30a218187228323020110c371e5028a200d47230323000c0404f01),
(0x818314d060e09d8023c03c7f85e4f4c0000000,0x14fabdc2e2532f8040a8b9323d40b1724a120e58c2cd462c29158b87c7f1d07e9497020140e080a056060987c441c61125535063ae21040478cb2340e0804470cb23c0c280223920c1a0c080a418907640c080a418907940c4a147691e55c981040678cb2240e292476a46c0c50410a76240a0b64100c4185476b8a410a76b02a0492188c408227938a410e55302d04920804678cb2240e00290ffc64a54ff0fbe4b06),
(0x1854142c61309f0019c00c559a61f1f0000000,0x23d5ab05f30804234557b0160c2722c988e7330e086583d122043a23168660a0603808060404c41014837c8ce3861010e57485130411c80523dc7302029cc24122f18c561c82401321800881644538d2553ebfb7ea07),
(0x8c8c133c00e607fb23f20c380e0c3c30000000,0x1732b96c0205048442f244f346088f849014a4c440aa330f9001814130107040184a451d68304008cc453167286101cc45496228203a8a281166184009cc453563290248dcf22cac50a43006289e4c0820388a45197218622164c02426402011e4a240a35862290e6405320062380a45197208006c303f1283312c3409c4c07),
(0x18d014b061c09c6007c00c1789e73730000000,0x11ead57ac5c0be0102df11b048ac9962c25939588e72020506841d218660607020140c0804628e079448080851894773cc080861896773ca1040578cd23c08080a6189a7744818987311004c8a001f065361b3864dfc955933d908),
(0x12524b061c0e46003c04c39886ffda0000000,0x3544b92298868991e85ac11153aa9d5ae0572dd21168d582c5c8906ab9a320f1b1a9086e3d8f47c35020194a08050302c1c128a00022184861022793ca20ce628a219280204c72822393845aa2391d227b5808062395e68488188850814793cc5a92289d037b58204c538dc294400804580c923bcc08043395e684885a98d19d1190921002580c923bcc20022315f21b8e188a708146648810061395e684882886061c920a8c2886051cd20b08012511fcbf3938e104),
(0x18524b061c0e46003c04c39886ff7a0000000,0x13aabdc0ae5b45c951ac0584164eb1722c9a8f6734a9240f1b10cac6a972125e7b1e8f86a0403020140c0b0943e22184861022793ca5a90291d237b58188850814793cc20ca638a2192805a90249e437b581002580c923bcc0804580c923bcc5a98d11d3288d008043395e6848820022315f21b8e2886061c920a8c2886051cd20b0800290cfcff25564e3840006),
(0xb4c078346869c602f01cc598f830300000000,0x10ae1722f8040a1156b81e32460346091562465ad091720c887a230c41e020317862218e082245082021cc28a245182011243399092820218e272245186221cc07a24508201124331d0928009250730c4104004a0e620c41042011503348893820115033c889300074280001),
(0x28d024b061c09c6003c04c1789e73730000000,0xa9d5aaf702d97c020508a7a08b26a4a588d58c90102562c0e8dc7b261fced025c3240c0e04094502b1040678cb239201040578cd23922188f22018f4142608678a0ca2c1260867820ab3452188a6081879448188a7081869448188c70818594080024083864d5564c04),
(0x747387801fe07f821c21c43970b8b80000000,0x13b9f004060704844281a0e88cd28b620d9d06c8d04c38044a150301c27ac20804730e0592080804691d044c0610406520f21c12290666acf204584a0ca6ac4e04984a0ca6ac0f0b9808046291074c8608046820aa1c920804620d27520a00150a00),
(0x8f0c083c406638783303fc619e0f0f00000000,0x28d02875900814120d08850ce8b89b0a102c361c04f3065800140e08085189a78a0c08085399a39444080c718a058a080020d52503104108226292033b4408224399826c0a080e618a058c88080a4189a78c8c0822629182834e290c7081c3944400180a0c82a1206604),
(0xf050855406638783303fc551e0f0f00000000,0x146814308850cee08a4120ac28c422131a16100b07a18970e034273c224e88dcc1960203020140c080433154744880804339146448a900226a06b3a92900226a06b329290022520ab1b52900225208b1b52184a7102068a08002307d1f49d203119ddbd2b46125f37734527526775e27811e77de147733f8f32271de76b311c),
(0x2f030853406638783303fc561e0f0f00000000,0x28d0a875900814221433c122ac27242634402c1e8b8701e8fa60cb80018042805038a3144243ca00306221e450402689000912b1306a6820425ab148645020111482acc348623c4207960620c53902070e3210623942081a322020920625a9a64820920626a9654820920625a9a4486231c2079628206239a1103025786229c2081a282062395f10302680a431c2070e3210007840671242a0c4320f89d15cc809),
(0x9150c54419839e00cc3fc55106c3c20000000,0x29f51ab94caf3ca02fa051381b891c9f8b2820d078c2ce54e707ba06f1c3cc3030483e2189c7477c480c0a000202028158086029c8281a480883119050c8e051421918832cad49281348393165512813483649655062328046a2472860090e5920d0106129c8281a2900a33848281a290083288e1419320102191a92ac125082199050c8e05082020c392967286201644324e14000b038357f4cd34532831330bd2b09),
(0x9940c54419839e00cc3fc15906c3430000000,0x53ea3572b98c03027127d60e38b49e0c908c3118a40850dcf27c12139def0050a05602180a120a078a4c20c464141209d440864624eb2b544a04d20e4c59544a04d20d9259541802538a2881881802530a0a89c8188a4081074c8c188864141209d4188c7291a1928020861514f2020c18885305074c8020861414d2028e18887315019280001f0e135294b77083e0380a10dbf6edb76c801ff0e),
(0x80c3130f007807fb2cf2c026098f0f00000000,0x54adc572d8040a090885ef69c5f40a4d28844245836174ba60333f221c456860ee1e020304c202146251d683100485cf12c6c5020111833c8a830626224d0442648a4380625197208a401cc25496118203906251972282011d83548883020110c3548ec280084279fd843e0c4d033c3207),
(0xb54072c47309f0019c07c559a603030000000,0x42b85ccbe61008455ec079ac1e8c25941d88d56b39e563821960f46e240100c211002520de8338e0024941cc520c518404395d2144c1040520df2338e104720148f71cc001d05913de538d2553ebfb7ea08),
(0xbe007d046e09d8023c13c0f85e0f0f0000000,0x2e25f31804060508e09a6e49430da8e559b1168563ca0cd87a42168dc852e1c0f87d441d0c852190104101203348ee2841015c3248f13041011c32c8f03041015e3248d13841011e32c8d03841019e3248b138a4398624851200a431c624851200c439462485120104299890282768c43942040d2a10a43982040d2c10a431c2040d2d11282198552e4d38009038de01),
(0x248330434186e0780f02c0780e0ffff0000000,0x2a353ab95cb6010282422be57c122ad58d10e191d1c9ecc0bb733fc0c160c87041015833c88a3142181eb3a030604101943248a76041015433488c3820128a361d662020130a351967202031c626964c2020115833c88a3020330e2929a41820111833c4aa3020115433488c38203a8c2931a4182011cc35164c20007034db0cc341f4da05),
(0xa49052c61309bc019c01c5b1a686830000000,0x558a6552da717c8d57b8d40e48bca164d483a4589088cb59ce36854b2383821860888619818000e08082498ef1c0a10480414ef1c4c200c728e029242204a061c501c4c40c856a4ca1498208a638503944040c856244a3364204e028a069446204e5302239404104a0391e69446104a6391e3944020861914d1020e2804379889386400230def4d413bf41f03606),
(0x115244c6118e1e00cc10c61906ffea0000000,0x4eaa3562b96d172546b011ec28bca566e673cac1e523ccb8732f3e18267341a8280c160e09450020f888a331c828864a016a1348392505616a134834c905614220d0b334b260812806279e0b308228c2051d723062214e0519720881014c2829e7180094213e360d78821ff14a5878d6357c34f53b4eb830f),
(0x228505b039c09c601e804c0f81e72430000000,0x53eaf582997d38e046b8a2a8e4fc5a4e8f58a4186d47b3118a402904882b62b1b1081e431c47d2002018140c0700010100e0a0560211094a31018722c283041015e3320f020612144089e4f3041012032c8e6786229c204199220a1310e270e2b004101603230ef302010ce579a0d2041180e579a12208100dc5145e730203146271e5020613144089e502062298e46064800622142041e4f30a2181872482830a2181073482c2000c4424e554e103),
(0x2815241326e0e5803a003c250988f8f0000000,0x2a357b85c4ae5f08ab5e2ae6028120b248ad1ac52330550618361ed0adb108f86a0a5ab1a372c04038000202058322815818261c11094a0390c3509720820118e3695cf20403946159a4f20203946251a4f2041011e3348ae38a33988080a32088029cc3509680820110e3699cf28800894532c72388010565328723800c02be854951380df91fe507)]

private def rows18_11 : Rows := [
(0x218524b02718e70012804c0f81e73720000000,0x54ea957b8974bf487044d3cd17134a4eb19430da8e594b1232a307a08ac94361ea3c3a980ecb8db13c44a11c978100c0a060383828158084425188c708125640828cc72056264401002670ca83920200a6389e393421002480cb2399c1040480cb2399c0804480cb2399c080c5189e79408184c51022794081040670cb23920188c5081879408200a7305a393c42886091ccd0b0810087185a6938a2880391c8c0b4c00330f00),
(0x58530b059c09c6003c10c0f83473720000000,0x54eaf582b97d5a9e57b462a8e4fc59a6e45930da92959b150438353663a6c4216a605c1f1400806050301c28158084425184851022793cc280c7205435b84280c4389c392820804480cb2399e1002480ca8399e188870812663ca1040480cb2399e080c5189c794082886091c8a0b0c284c4389c38ac0188850818793cc100c71854594082880391ccc0a88002b0dfcce19395504),
(0x17d00fb04ee03f8023c0bc2781e0f0f0000000,0x309940203028442979c1b09c8c372ca5ab196b160d8842d1ed0a5c381f196dc441fcec0819010a43982040d2b10c43942040d2c10a431c2040d2d110429d465b24d48008810de90fdbf6950537d807),
(0x5153043d81e9b802c0230781c08f8a0000000,0xa9876543210fac68812c028a69f51aa14cae735f33d5cd092a35612769c5d20e69503d8cb67490cacd953478b47c1f1d06b1a4480004060402818100b070a0310e34099208403146141e4d2080314e340992086221c2081a4a2880298e34099208202146261e4a30202186261e4a2820110c351e4d28402186141e4a2804b027b99405a373b793c0007),
(0x2454304cc678e21820c2c05e150c3c30000000,0xa8d4eaf6f2b96e760108ab59f13922795ed16949d1eb18bc62523620319af1b960e0ac944abac363a230d0c45073468f80202018100a060583828158382010d462ace46020110c341d4c2820110c351e4c2820116433448c384100d462c8e46062219053c80e6841018e3549842841011862c8e35082199053c80e6841018e4649432800d8286bf746a03),
(0x5453070d826996023020c76150d3920000000,0x53ea3532b986fe8b7044d5cbf8a3462a9f93ac5a72872ca566e67bc2080771b8b87056528e8f6703e468000203020140c08058381f10065385064c08280c320507934408085309676a86080e33120593840804438d465c0a2040d39552588c2002d39552588c20ca6385829440208c508187928608085309a79286100c428d479202100c52050792860804638d45940810066385059408002f0e163b202),
(0x228c214c4907421c0c033c5e0f873b30000000,0x3530e0ca865f58d1007de818126ab56abd60be01028255abe89c911a9e79c11a6916242254a37c4688077208b9062f375316ac7010181422128a0561c080522147169cc0808730a0d91460808638a2d914618886381ed914218887301cd914208072214f1688c0805221470698e0808730a0d51460808638a2d5946012b090048002),
(0x22d02143496143840303cc4789e2fbc0000000,0x126ab56abd60be0102a2de3029234562c28bac9872948b1210a37c0b0ee782b20cb06c2353128020202820114c389e4f2020118a341df120622902081e513020118a379e51202011ca371a5120202906291db131a429952024275800941c80949469440105),
(0x22d02113496143840303cc4789e2fec0000000,0x24d5aaf582f8040a8b78c0a48d147a8162c36228d682c29150f0822b1a8b046a6008622982081e51206229c2081a5120202906291db1306273c2084987886231c208164f2020111c32c8d1384008d0e2b09179a429952024275800782252203f594e5105),
(0x220321d0496143840303cc4789efc2f0000000,0x29c4928d5c02054e3c6051368a3d62c2942c9872948948ee8116959065836118426480d30040604088a4018e26c64118009007effe080fd7f794bf694e5109),
(0x22e021d0496143840303cc4789e1f2f0000000,0x1225da854c8379486830fe00349876a15302dec21a0c4e800d2619e84d40beb0868313600349687a13205f7421a0c4b800d1a61e84c943d98868311e00324d5eb05f00815c0f18144e48d147ac584a15930d22a24928ca481341e0ac6a419608c31195312e02189f008251619c189d00825161de18a110824f615c189cf0825161e0189f108250619c189d10825061de0804578c923c4c0804470cb2340e690a65480809d605240937801fda539440006),
(0x620321d0496043840303cc4789efc2f0000000,0x4928d5aaf6b00815390289bcd62b261a452452408b4ac6a2c119fc244532804061109441015e33c88e3020111c32c8d038202906259db03041011e32c8f0302011203348ef28203906269a4e28007c1a52fe3f7fbff5fda5307),
(0x22942170489941e400c3f0619666b8f0000000,0x126af5830cf802cf4f2bd80b060c5a4e8f50419210748bde54a37c148cc77410e086791c8c298040402820148653c6043020188c581e512020290c379e511061148053c604306101cc5848512020112072bcc39061018e28c8b0202011603244c7582020d053c44f30a1018e48c86f1000942b532025403),
(0x22a8219448e1426400c3f05991e576b0000000,0x6a61c1950cbeb1a200ffd00324d5eb05f00b3d1ac0824993ec182c591eb17aca142b27b46124a31b149024134208f27a185300004030201422128a0561c08043311e7944a10403311f23c4a0804438d068bca0804558cf023cc10472010f1794c080653892683c810407311f21c4a1040638e3223ca18407315f214081040438e3233ca08085309477446012c0b16e569548004),
(0x22582154489941e400c3f061966a7ab0000000,0x126ad57ac186be0167a364c9f583062c8f5041987078c4a522f8291dc82781c1e4726c182190f4c010282028ce281a512020290e279a5118a1044627ca04382010e27340922820838a79458378a101cc2849e320207b8a79458480208b8a79418278a101cc38c9e2202018a07244d2282029cc27ca0419e0095903ac8e8862214c059db2080094365401),
(0x22a42154489941e400c3f0619665bab0000000,0x49abd60c33e00b3d1a9e602c1828f6128587078c24566f79528df11a1b148ee37342087039220c29800020186124805342223820218e588e4f106101cc4848b110207b8a78c9848061018e58c8901081018e58c86f10201acc28162720009c1c801365403),
(0x22a82154489941e400c3f06196657ab0000000,0x24d5aaf5830cf802cf46abd81264fac22c8f6141a50a183c6166f77c0d8a477209a104433c8e4614c02018100a08052194d0890e08072110f1814c08085309e79446080a33920693c4080823962693c60805228cd0890e929114b0d0139620452014cf88ce20407309f22c46204063963213c628407309f281060804b38c90898a00280c2025402),
(0xff00ff1e1e787bc3fc3c781e0f0f00000000,0x101814120b0684428170e8804629339bcb4060024f735873149290c7081a373040804329127520c1046031167448a0024b525031041080435208b2c124a14b08223940410460520eb24924a00a58a1288460011097ce4102),
(0x8f7000ff011e7f83fc3fc00781e0f0f0000000,0x19402030282416110a05c3a20834ae1c72104033123261ca1040588c92330e0804c30e2569c8290c7081034bc410403730f2245a0024b5250731490024f5a9283149000f075424202),
(0x8fb04f70009e047bfc3fc00781e0f0f0000000,0xc6650080c0a09088502e1d833de550987370e48844a0014041040588c923b0c0804c30da5844800251835831041290c7081034b84290e6081034bc41040660cf22422104033121261ca0024b525073149001608543d702),
(0x2320129085844c438007c339a6cdd60000000,0x26f389d174bf45a4a2dc0f14eb86071457b89e6b060b8d40c28345d42f68446654c5201985a54340e0866a22210f6850f800040403020412186081e4d28401988189e4d28202186279e4d2862010e66c8312860110e66c831284009483748cd388100ce66c84f2800c01ce2feffafe40005),
(0x21a0115090644642c013c398f8e5ea0000000,0x1379c4e4ba5fa322d5ae078c913aae794511ac0714124cc182c591ed37abde1119952d1ac0f1b1485a412a0550639421b8f822140ac000205030613144081e4d20403146189e4d20623102079e4d28203106271e4d2820308a469e4e184019a450c5a4382011a441b9a7286111a45041a4382019a44139a7282031062748ad3800cc280001),
(0x2e001d00960441c2301cc3e09e1f2f0000000,0x1379cce8ba5f0081692be7040a272468bce09159323d632850c61450849314ee81341e1048317a108c85140ac04060804430e2793ca18885081c7944c08085189a7944c002903fe3f70040004),
(0x28a0129085844c438007c339a675d60000000,0x9bce2733a2e97e908b703c605244eb85e5038a389e7159327d60e36141a2f28483da53088ca8dac40330b482821c10cd458421ed0a1f0000808081048618207934a1008518627934c08086189e7934a20803315b20c4e20023399b213ca20403399b213ca00340638bfbffbfdfebfcfe40008)]

private def rows18_12 : Rows := [
(0x2890185096047042301cc0f89e767a0000000,0x26d389cce8ba5fa4271e30270bca292546b45e704692c5c8f58bca164e58c4a5890851ad1024141158d4833d21074310f888502b0102020110c371e4f28202146269e4e308208cc5748113880088c57486d388008cc57484d3840095e3248ee3000c01a58fb04095c0005),
(0x20d010bc80e42c426019c539f0f2f40000000,0x1399d552e25d2fa2d5a8c572791cc16934dcaf68c312332a6b03c5840091042a2e22160f44642800040403020180e0f894a13104089e4d184100da53c88e30833144179e4b00833944179a4c0020114e36c9c620c101644145a33820118e5511ae18c2016440c1a3382011643719a72000ac25575588196a59ffce307),
(0x231010bc80e42c426019c539f0cef40000000,0x2733aaa556e25d2fa2d38ad574964c8e6949da6a1624a9ac0f1610024680a8b8704423214000202018100c07094c100a432c5a43820111a53c86e304138ca061a2e20c3390417965100202888369dd23020114e36c9c62000a019579725955881968e3ffe5b09),
(0x10234010bc80e42c426019c539f0cbf40000000,0x155ab974c20145ab53caf47305a4c269a85caf66235a342c850dcd02e1c474b07a231690a71391fd011e8f8080806040283e226802a28a29419c288c708204934630c2491c0f144a08045391a672862906279c30048c2906279830048e0804590dc669c8080c328a27934808046395446b86080e328a26938810404714d21b4e10404694f21b8c081aa28a32419c002d0d97e5e9755704),
(0x231012cc80e42c426019c539f0ced30000000,0x2733aaa174bf474e44d5d1492a364c8e60b4a4ed38ba85caf66246654d620198a8680a910f44642800040403020180e0f89420310a281e4d1841011a53c86e30c1014e46c85018c2094e36c8112040091a53c86e3020114c369dca20c0094e46c8501820114e36c9c62000b0225c9688138e5955a5b983ff09),
(0xc15032cc80e42c426019c511d0d3d30000000,0x11c32a4d3883439d60890282d52aad62e2592e97c22be78aba4a9e60239a69072bda0ee695359f03620158724423168e03c910d58d0a980100c0a000083e22080c428a079346104a020da7720c284c7102249346200c718a0592c210023714c8234e08045391a67286080e428a069386284e310226938808046711b02a8e200c3385659404100c3285679348689ca9200b095228c8179c51048c6894e920050ad220cf2301eb6144012d0f2065e02),
(0x213e10709a043842c013c4785eecf80000000,0x4eaa85d2f805169c46c99c6f482c5a4ea06135252b3624a9ac2c960b4a8562c1b0f45a1f808080604028180e0f8a020111c32c8cf38207206293d2768206a06293d2670a43484081d63082010e44719a72800a414e53915b2a15a566615606c09),
(0x21ce10709a043842c013c4785ee3f80000000,0x9d558ba5f00a2e489e4fb8de905502c584c36a4a5672a5a0b06c3720950ac832c1e8b42a01020140c0707c202986289e4f21a008a281a8cf71a008a281acce79c008a281b0ed7841011c32c8cf39c21bc209212769a21bc2092126702031c625162d21a21b8209212678202986259e2f202029c6261a2f224429990128675820135e81c4d2700098346c5615c984e42a00107),
(0x313e10709a043842c013c4785eece80000000,0x2ab56ac174be6300a724ce37a4151ea06130da8b35a0d8a42d2a158b06c2d1b95608010100c0a060383e220804670cb223ce188c708225934808043434a923dc704024a0723b5e684024a072339e2882391811790e684024a07233dc0804470cb233ce081c818a4f49da081a818a4f499c0809219507488c00260b3955d56d5a39d593986c57262985580c),
(0x513e10709a043842c013c47858ffe80000000,0x6500e34b28da3f502198088a99400bad4a34cfd408660122b51aad58ae6300ab6052671bd20a8f6134da90759b1254792c1b0b46e24128664c1fcbe60a5010100c0a0f888562868023438c9129e080c71894593481040670cb223ce1040470cb233ce68022720c91a9e28c8281c31048c28c8281831048e081a81894f499c30c8281c31048a080e418946938a080c418947934a02290b39d5d2a0e5390e6572629846c0a),
(0x213e10f09a043842c013c4785eecf00000000,0x275562e97c02054e2364ca058b0986d494ace54b4160b4a85641960d87a2d0fc040604028180e0804470cb233ce081ae18a4f4990081cf18a4d49d0081a818a4f499c081af18a4e4990188c7081458b48188a6081678bc8188a7081868bc8910a66400a09d6002209394e456ca85695998c6c560010a),
(0x313e10f09a043842c013c4785eece00000000,0x556b0532e97c0205c2a711b2647ac584c36a2cd88b46b3e080525ab185a542b1e5065836168dc7c439c956080101820115a3248e831000892d1a88f71000892d1ac8e79000892e1b08d782073c629352740206bc6293926406231c205162d206231c208964d20622982059e2f206229c2061a2f2020220a293d261800a42ce58d8e61b26305),
(0x513e10f09a043842c013c47858ffe00000000,0x398671a5240f744c10b824094e6185d68902fd13042e088252a876093541d3d2c20ba14214aa1c18e55066f4b082e82845328071a5946f660530b804454ca005d6a51af9814c2e00915a7d46ac572e8040a7556c091b266134d86d459b1254b46b4ac5c792c1b0f45a37214f887391416f2f5c4c004060402841019c3248a83841011c32c8cf3820115a3248e83100089cd2246a782031c625164d20204346253d24708100ce64484a28202186251e08282021c6251a4828202186251e482818a82a362a0e5390e698c6c07),
(0x2243e10f09a043842c013c4785ebcf00000000,0xac174bf3b008170a9c46c9962c283acd88d67c0b080c6169e0ac7941960d87a372e50e721f80841015a33c88e3041019c32c88f382073c629352740622902089e4f30623902051a2e28623902089a4e28622902059e2f3020334a293d2418a4398628065100008824e62a15b569591b2635740109),
(0x2243e10709a043842c013c4785ebcf80000000,0x155ab560ba6100a2d388d9338de9058b49d84d361b5144b35a0b06d2c169e0ac792c1b0f45a371309c3f010100c08050884a2b1040568cf2238c1040670cb223ce188a40822793cc188e408226938a0804d7a069349c0804670cb223ce080cd28a4f490629067302328082002d083995b568e7564a81b15c9895d0a),
(0x224ce10709a043842c013c4785eb3f80000000,0x155ac174be6100a2e489e4fbd20b166134e0eb362359f02c1b0dcf0562c1b9fab9251309c2a538080806040ada200d0e3242a79a200d0f3242b7020114c341ded21c200d0f3a42c682029c6289a4f2020119c32c88f38202906259e2f30202906289e4f31a208d0f3241271a208d0e3241278a1008e47c8713062334a093d270862334a093d2408a438c2081a5110009c395d560e8391455726207),
(0x231050bc80e42c426019c539e0cef40000000,0x27555b8974be8b4e4962b2647305a52750309a6a172bda0ec495358584009150d0442c1190a991a818000202020180e0804520da7728c3044538db204483044538daf04480807229147408c10024714d21b4e734081053191542906279c100c8c29062798100c8e002a089715655c8138e5a06),
(0x1cd02c709960027823c0bd83e0ef8f80000000,0x172b996402030885ec72769b91eae56ab99f05a3da14b8702f1309c041040488cd23bca080433120a79ca0804530e2793c8080434a0b0245e080434bc912a200804530d078bc81040580cd223ce1040578cf2240c1040680cb2244e0804f8206c34520804f8a06d3412080508a06e3bd20804628de794481040f8207234520804728e069448106081825149de105e81825149a0290669280d09d6080439120679ca2906638552580400191400),
(0x60d050bc80e42c426019c539e0f2f40000000,0x154ab974be8b4e2324a9e8aa39a4c269b95ed07623581e401b904887a23168e099550f89806000080808104067147221da284c4102279346100267147221da790c78c06c2ae40804530da77288790c75c0ac1ca2284e41022693862906179c11148c68022728c92a2468022428a9349c290c7182028bc270022428e92c9a68022428c92c9c0807229147408c080a220da7720c10023714d2234e700414a8e82c9a680414a8c82c9c1007229147484c00251397e5d2065b38e6006),
(0x2150113c81e43842c013c479e0eaec0000000,0x2733aaa974bf3dbd525388c4f23d84c36239a332a6b3e01e2c29048a8432c1b0f45a00008080604028180e28cc7202028c823044391411690e0804468cf22b8c68022438c91c943040391451690e1002468cf22b8c1002470cd22b4e184e5101868b8808043911c651ca00260920a663a64f57a65990a908),
(0x21c0113c81e43842c013c479e0e3ec0000000,0x1399d550ba5f00816908b9227a2a8f5034d87186239a332a6b0b0a4412a364b06c3d1690a2801018140c07094203146289e4d20c100ce56c8512020111a33c8ae3041011a33c8ae30009c108293d5e3a40005),
(0xc0d050bc80e42c426019c511e0fff40000000,0x328175a6499abe810cc2072005d8ca6a11510f7b02e0140ea9556ae592ea2d7cf192b01e68e6134e50e57b39a54d607901d6462d1c078874c8f86b1f01018102b12858a231c208124d18c5185e704452208231c608164b0a0f230c74c9658840091a53c86e304100da53c88e30412808369dd231e431e501b0ab89a01052a320ab704100dc53488d38a13104089e4d18e41bc259458230a13904089a4e19a00890a2acce924008da83acce50202888369dd2302010dc53488d38e41bc25945803083300e558a4f08202888369dc8304030ca159e4d204008dc53488d3808985a5f9748197a6005),
(0x2250113c81e43842c013c479e0daec0000000,0x1399d554ba5f9edea929c4627a2b1647b0942c38c31232f8078b0a4123410d9058361e85000010100c0a06038613104089e4d28c300644145a538c110e44045a538c100e44145a53840091c3348ad38613904061a2e282010ca451db2302010e447194728009c20823a55e9966439ca907),
(0x1310c0bc80e42c426019c521e0ffce0000000,0x27552aa5c4b25dadd2516f15fbc95e8f8ba41ecc46b3e01e3821960f4464288464711a800040404030321f110a02c2530ce5105e49440104c7282249346308e4186059440080c4289679346308e329221940010404694f21b8c104a020da7748c08044714d21b4e10024694f21b8c9220923dab715810024714d21b4e2906279c100c8c20c055984f386468025548c812dc002a0e97259558e39800006)]

private def rows18_13 : Rows := [
(0x1022c0113c81e43842c013c479e0d3ec0000000,0x298760a3154f664c110f14214a61c18e8552f9930443c2845aad5eb05d2f8040a8b4f2bd1ec269a8586d46239a32d67c0b0822e21b223b2e36168dc85439fd010a8fcc00406040282c1f6802a18a29419c680228a06b3394700228a06c3b5430403391b2144a080c418a27934a0809230a2d41c6081aa18a32419c022c079a267514823a05a06),
(0xc250313c81e43842c013c451a0ecec0000000,0x598763a4210f6668811214219161cca69842cf9a044481429a8d4aaa592e84516be78a755d25602c24e8f6134d64c4733e058526c860b07a2d1b86ab564cc0000204028622982081e4a2140089281acae68613104089e4d29004b02a58c8d70c3390a2886500020115c33288d3820119c32c88a386229c2081a4a20613904089a4e28a2310e3586500020114c351dcd20403106159e4d282011ca371a4a2020118a369e4a21a00aa4812c6e49400b64812c6e49400b52812c6e9080904c54092b38402986159e4a20402906159e4a300898526901),
(0x2250513c81e43842c013c479c0daec0000000,0x4eaa9572b976f48b4e2324a9e93b09a6a161b1254d61614824373410cacc8971b0f46e1a820000202028180e1848610227928a0804568c923a8c20c0191851514e2044391811514e2040391851514e1002570c92328e500414b8881c9a500414b4881c9c18487101868a8a5002243469249c0804430d47934a00270b3a48257a652a66406),
(0x10234050bc80e42c426019c539e0cbf40000000,0x2a958b9174c20145a7960c169309a6a183b1254d61610214541c110b0462d214e333400180404040283e226802a28a29419c0804520da7728c880236a0eb33940804530da7728888023720cc3b540804530dd269c80804590da67288180312194f408e080664444d22a408043714d2234e080674444e22a40807229147408c081aa28a32419c00260d97c8196e5e9755706),
(0x61c0513c81e43842c013c479c0e3ec0000000,0xaa55cae5d2f8040a8b922791ed361b5188e66b0b0a4546c960d87a2d1b90e3e1515a5f30040080c0a080c518a2793481040670c922a8e080cd20a2a41460804570c92328e3142291c102446814e663c6b14a2814c75bc6c14a2081ae18a32419430022395af1c480808a30a4d41c60804a30dc569c80804468cf22b8c1888a3024d49c21040468cf22b8c00240e20a6a02),
(0x22450513c81e43842c013c479c0baec0000000,0x155ab95cba5f45a7119254f2be2ab08b49d1eb16134d86d451311ac52090dcad2e2c1e8b46e650d410000203041011a32c8e65020128c3715a72041019c3248aa38a33988180a5102253920c0ac7279401052e2206c6820115a3248ea30a3390c26063000a3390c28865001401052e2207268612144059e2a30612144089e4a322463d482c8e15940089cd2246891400890d1a4927020228c2935051840099c3248aa3840334819292518009c48829a85a2a66405),
(0x1250c13c81e43842c013c461c0ffda0000000,0x92a6f04d421f02d580ed20451c52cba03095fa32805a4409492c7504ae2070f6340ed020d4eaa554aa95cb37a45af9e2bf79235a6906a31232d6078d88656361e8b46e428d40002020202c190f888c3390a288650008131ca088e4b125161d6471a0a7820115c3248ca3841015a3248ea3020115a3248ea3041011a32c8e65040095a3248ea3040091a32c8e65040095c3248ca3880088c55486b394008a4d2206b700c94326a93ce92a40005),
(0x11150913c81e43842c0128461e0ffe80000000,0x54aa754ab964b77a56af95cbf79495a2b061c6188e68cbe0590a1710d90d98ecb8306c3d06cdc8564cc87c355ea3c0002020182c1f5010e6852362c45010e6858392c4505a900a2e58d00804468ceb2b8c080c418967934a100e418586938a20041914eb1b0c002f0720a6999a689405a06),
(0x14250913c81e43842c0128461a0ffec0000000,0x546a7542b96d16be67bc518ae79345612769ca187186239a32d67c4ac1e521710cd87a97a163e35000094a04030583e2850023434b212dc080a61896792880804628da79288501ae5a04c185250402434a91adc100e418586938a188a6082079288188a7082069288184c410227934a080c418967934a080a418967928c100a7185869288100a418587928c002b0d9a65002),
(0x2252143c82642642301cc599d8dabc0000000,0x9d556af712e97d388c574953cd160b4a4f2850b95ecc495358ee121b9a02a561c91074851a800040403020180e204c328227934420023694f2138c20402694f21b8c3048538db2044420405389b27186188868140f09e40808538da6748408085389c66c8608083694f2138c08085189a7728c3040490cb1688e08086395a3938420022714d21b4e200a1189a7748c2886079c920c0c08082714d21b4e20022694f21b8c788655c0e93324680254388932a400281300),
(0x21450c13c81e43842c013c461c0ffba0000000,0x2a87635149fa52c20ba20742a352aa95cb28b5f3c57f2546abd611693ac5a6c36a46122c48cbe01e362b364f52f5c3287c355a8000808110946121c4089a4a29aa020229256371aa020224c9637041015a3248ea3041011a32c8e65040091a32c8e650a33988180a5102253924c1ac3079400892d2206b7041019c3248aa38a3390c26063000612144089e4a3081298e358a51008129cc060e2b114008a4d2206b70203146259e4d20202146259dea30202146259e4a304033481929071840095a3248ea304033481929051880088c55486b3804a05a6a2a45a03),
(0x2252170c82642642301cc599d8da8f0000000,0x27555abdc4ba5f4e2ba29254f345a52747ac6509050c1d88d67c4aca477091a02a561c8e88c857e8d4000202018100c0707c201c8853b602306111247044b0308008da53c84e3081009a53c86e30202146269dca3020218e568e4e1020112471b8d028e21bc05849813080089c53486d3820209a53c86e30623bc058498131c0095523a4906880089a53c86e3000b034588e00103),
(0x2152143c81e43842c013c479e0eabc0000000,0x4eaae5d2fcf6f49c464953d275030986d494a4588d6079dc243721b223b2e2c1b0f45a1a8000404050301c1f1040468cf22b8c3044391411690e28c8191c51040c3040391451690e10061291476c8c700414a8e81c9a680414a8c81c9c184e5101868b883880391030718a6802242869349c08043911c651ca00270b9995e3a4e7994a906),
(0x2254214cc878421c20c1f05e186abb30000000,0x155ab97402be67a353c8e58281651894a8988f81b100ee372a1e07043640bcf4855c3290e965380808280806489450328e880275b0a81c1e800275b0a9245e600255c0ea13e220c46514f2039a080f08b0ab249e0806489c50348a08064894d012ce08083814d1148e08064894d0148e0806489c5031580820f29e51591818887315c193402840730a128906884075b0b21c1e18886514f2039a082275b0702c9e804075b0b2245e20866514f2039a082075b0912c9e080d2289e459c60025151ac6aed3dd04),
(0x1c4c2c709960027823c2cd81e06fcfc0000000,0x45b91840205048442ed182455c8f594399f12b3d9c0f871078080c0a100233120a79ca0804578cf2240c0805230e0579c8080e418a26940a0804580cd223ce0804730e0593c80804638de594080024b51cc520c51002680c8c29de1040480cd22bce188e4081465c0a1040578cf2240c00190c00),
(0x224c2143c81e43842c013c479e0b3bc0000000,0x556b05d318040a09a422d5b244f2be2ac269a45f02c3b904f02e21b223a6c3d21570ca1f0a80406140ae0521e2c1486b78a400a271c0c16020148c3515cd20203906241a2e2820728628c9076820334e2939051862334e09392508201124351cad30009420e839d465166899c0107),
(0x41832143c81e43842c013c479e0ff3c0000000,0xabd62e05d2fcf4020504ab62b266134d22c49524a3477408b8872e361b90a3f458282c2b0c87c4425188868141209e2810b17b04919d608062291476c8c10460291476c8c18885082078a8c080c7189059348188a4082078c8c0804470cd02b4e080ee30a4d41060024093a2671f6214ffa706),
(0x42832143c81e43842c013c479e07cbc0000000,0x2ae5d2f8040a0945a715f1593309a6916228c5877960b6382e21cb8d8b742b29b83e1f808142b0c8946221a050482788622142081e2a3082182253ac303082182053303138203b8c29352418009014e899c7de9d5f9a00107),
(0x4294214cc878421c20c1f05e1866bb30000000,0x2af58b817402be67a353c8e5849d41175946252916228c6c771b8e08656354765c2f5ba1594dc311423d30010ac32258802662ca81c1e800275b0a9245e080648945039943041138d72788a804078b0922ade080a6391638c043841031192788a8840682c722b1e080a730d84844420c46514f2039a0806638972890a080a430e079444080a33922694048840662cb21c1e18886514f2039a2840730e122444804075b0b2245e28406392321c0420866514f2039a18886395a19380080a430e123c44002a1500),
(0x42a42170c838421c20c1f05e1c65b8f0000000,0x2af702e98402be67a795f15584591f28482860e9151b58cc771b9a070432b0bcf4eb1821594dc390f8a00202018100a070ac321f11094c00c4437a96520203148359df11020310e558e2f102033c858b1633820388c56120f1820111633c4b0302019cc46161111e00998b3a0b089e009d6c324b180c103c858c9633883119c50482768202162613ce390c103c458c9633862219c50482768201160723cc39082199c5048276800c0426b32c0103),
(0x1c2c2c9899c000f819c34d81e06fcfc0000000,0x8b72b998402110bb4608d271c15c8f68c3de54e77c0e88c6e241710c7d43d981e04030204009483828cf38201148381e4f30201148341e0f302010cc579e50200092d4731483142029246144703841010c57c870382019a44144af384101883848af388100ce67c85128411c805241e7304100cc57c890384101483848cf38008034ea01),
(0x12250913c61e43842c0128461fed0e00000000,0xa7d4aaa532a9657ccf78a757e8d68a3a2d2769ca188e68cb5a5636201a0307a97a163e3e1a8000404032d420118a369e492040091a32c8e931004b9a150d8b1101009a92286b70202986259e49204021c6161a4828622982081e49206229c2081a4920612184089e482800939a940c4104202186259e482820111c32c8c938202146259e48304029c6161a49204009123348ed28402146161e4830009842369a65003),
(0x44832443c61e43842c013c47878f0f00000000,0xabd62e05d2f8040a0908a711b1593309a6b3624a9ad1a1646cf28336254dc854b139123f402b6600601028181318885082078a0c1040568cf2238c1040640cf2239a680225206b339218886396219400700225206c3b520024e6a5031041080cd38a4e5106080ee30a4d51060804640cf2239a00280a3a07d02),
(0x421841078846460414c2b01f9b8e7f80000000,0x14e25946af4000a2d5acf924993f058b2820d1759311ce0f1b104a82e35210b47b6e4cc551201010100a06038201164333a2720201446541e4e3020118832ca2e38a1019c33ca222062218a091dee08009c166d9b00003)]

private def rows18_14 : Rows := [
(0x421941078846460414c2b01f9b8e6f80000000,0x4bab55eb0619fa715acf462b9a12546b89c7058b281a6b272b11ce0f09104a8153521036303db70000c104c52022e91c6314e120e229400308e120e2593c0798e45c04c1c6400250459163589615800006),
(0x421c41078846460414c2b01f9b8e3f80000000,0x12eaf5830cfc028b56b3e488d4f27dc7058b281a7068bac9cb296239c58361b904a82e35210607b6e008080c080c520a2e91c60806691451238e9214c6ac0f0c5200270359163589615800006),
(0x422541078846460414c2b01f9b8daf80000000,0x730f4ca2804176758153e00c1cc3d328a0105d9d6055e803072f14ca24081667d8157600c12eaf5830cfd169c67a315cd046a79c4e37a34e0d1794285cac462b9c1e2c1b9a02a7a4206c607b25178000c184c42822e91c4818e45c4ac1c9e798e45c44c1ca0521898c80d7056798e45c04c1ca203270559163589615800006),
(0xc21841070846460414c2b01f9b8e7f80000000,0x4b28d5ad16b9f80516ad67a35c5049327e2ca08bac9cb18624218a2c1b104a815351e9081b2d1c47f2301018100e0e088201610406710f288ca08065389d1510c1040620cb28b8e104038949271cc0805119507938c080448947271cc2840670cf288880804590cee8988002d089b26d02),
(0x421541078858460417028c1f9a6eaf80000000,0x12ead5830d028a8b4e382048c70c0e4a9e57ac1a51693a81a71759311aae7078b06e541c10cd4841d1edb802020306121a450444e3861314808ba47120638d71230af90c1380a37925110c4380a378a500840238c1915271800a4196859d665940005),
(0x421941078858460417028c1f9a6e6f80000000,0x25d5aaf5830cfd169c7040918e181c951ad19327d60d28b2820cb272ca588d57383c58412a0e0866a420e8f6dc00008080c10486914111b8e104c52022e91c6080c4289ee91c63144389c1020643040279c7129243100379c5028641808e3064549c4002c075916859d665940006),
(0x423441078858460417028c1f9a6cbf80000000,0x12ead5830d00034545b8205244f34560d25034d42b262355ce2c1b950d03821a108c7b6e008c339420812511020199c2894f221e7344208356490c43942080e4f106101dc234a25200084156859d665940005),
(0x423841078858460417028c1f9a6c7f80000000,0x12ead57ac1867e0145b82052446abe4cb06945940d38345dcac46ab9c58412a0e08684231edb8020203820118a341e2e2020308a38ba472020310a27ba471a4a4c10b2c46d6020119c33963220009415645a1675996505),
(0x4215411c8846460414c2b01f9b8eae30000000,0x4bab560c33fa2a715acf89ab9a11492a353ce282239c70593a81a7065939631296239c6c40091502a2e3521036303db70000203030203148283a471861314808ba47124943d4b1408d6000bc0d6058d625840005),
(0x421a41158846460414c2b01f9b8e5ea0000000,0x25d5aaf5830cfd16ad67c913aae684511ae2824993ee382c591ed38339631296239c1e5216904a815171a9081b181edb800010100c0c184c52020e91c4100c52062e91c63140189c7020a43080391caf0c4800300458163589615a40006),
(0x421841258846460414c2b01f9b8e7da0000000,0xa712ca33fa02b648ae8a4951b044fc162ca08345d21296239c1e3633104a815171a9081b3db72682a8948c000202018100a060384a280804590cce89c8080453987271221040620cb28b8e18486282478384100a6205078b8618886282477b821002520cd289dc0030079b66c02),
(0x423841348858460417028c1f9a6c7cb0000000,0x25d5aae61a0005c0f18144e488d57b4560d247a8120a1623558a3629104a83821a108c7b1900820308a38ba472020310a27ba471a07344209356379e734420935648020199c2814f221e73402093564880088196859d665940005),
(0x2260125084647041b024c0f9b8d9da0000000,0xde2a5940508446bf8297c0189bce2733a2f9867f4845ab5c0f14eb85e49e68b49e9058b49dc8f58345e50905935188d58446654c5738d8cc2d34054d46c3d21074462e0884a28158000c081808610627938a18081399c594441804491831714e1844491810714e18086106323b8a0138055a8240580004),
(0x2380125084647041b024c0f9b8c7da0000000,0x9bce6745f30cfd5ae078c915ce1794524a8d68bce089f7a4162ca08345d20c36242232c57383ccc54340545c6a361e9083a23094000203020180e08043399c5944808044399d21c4a10023399d2244a0804720e32338a0034045a8249b80004),
(0xc21841250846460414c2b01f9b8e7da0000000,0x25946ad3f56b3d5cd079235c5264fc594090623141e3633104a82e35210b4321fc8c100a0804590cce89c810406710f288ca100a6205078b8608065389d1510c1002620cb28b8e0804389892714e104038949271cc100238949271cc18886281e7938208043918a77448080453987271220804520e478b8c184862824783841002520cd289dc00200e9b26d02),
(0x2510125084647041b024c0f9b8aeda0000000,0x4de71399d17cc33fa322dc0f157385e51468bce0926693d20b165041a2e905930da92951312111962998a8780a8b8d46c420e88c6e11094500403020411948089e4e3041180e571a51206200645245c6384100e45245c63800d4116a090165b16b0040007),
(0x2700125084647041b024c0f9b88fda0000000,0x4de713a2f9867f45a42b5c0f1922b9c2f28a495a2f382499a5058b281eb068ba8564d45142232c573caccc54341e02a2e351b108463708850020302020110e371a51284009623248ce382014883899c72800d40d6a9b8240596c0040007),
(0x2a80125084647041b024c0f9b857da0000000,0x4de71399d17cc34056b81e32457385e51492a35e7049327da5058b41a2ec36a31211195183ccc41340545c6a361e9083a2e0884a2801018100c0804620e27938a08043311c7944a08045890723b8c0804438e32718a1840491850714e188049182f714e0804490e27718a0033075a8249bc0004),
(0x24501340858470418c2700f9a6bacb0000000,0x4e2733a2f9867e9c67bc60513683ca071492a353cf3583d24e8f942c987295135611197399824373c0e0866a4206c606e110ac0002030202010e46241c53880088e67486f286009882848ee2800c40ceb13e455b6719c00007),
(0x28501340858470418c2700f9a67acb0000000,0x1389cce8be619fb3de30289b41e5038a2353cf3583d24e8f942c987296ac2232a3739986e821c10cd46c3d06c606e110000404030202010e46241c53880088e67486f2800bc08eb13e455b6719c00007),
(0x2a101340858470418c2700f9a65ecb0000000,0x271399d17cc33fa42719ef18144da0f281c524aaf713ce4cb071bd24e8f48285ab088cca94636331a10438219a8d87a4206c602214000040403030411988089e4e286209624048ee3080088e67486f286009c82848ce2800d010eb9156d9c00005),
(0x2380134084647041b024c0f9b8c7cb0000000,0x4de71392f9867f4000d1d5ae078c4e488d79a7da5058b28120c362caca4662a1a05c6a361e9083a230884a2801018100c08043399c5944808044399d21c4a0804720e32338a002b033ac249b80004),
(0x2450134084647041b024c0f9b8bacb0000000,0x26f389cce8be619fab5c0f189ab9c2f28a2353cf36949d1f285930d44c484148cc121b9e02a2e35210744611094000202018100c08064399d2140a0804391890714e0806620a123b8a002e033ac4f0916d9be705b00008),
(0x2510134084647041b024c0f9b8aecb0000000,0x9c4e6745f30cfe81474e2b5c0f157385e51446b45e70493349e90593a3d409061ca544c484464a4662a1e02a2e352107446110945600010100c081046520227938c08064399d2140a0806620a123b8a0034033ac245b66f5b00006)]

private def rows18_15 : Rows := [
(0x24a0145084647041b024c0f9b8b5ba0000000,0x1389cce8be61a051d16e078c913ae1794511ad1824993f058b3920d17942c986915131210363b904f015171a9083a2e094502b02018100e1008518627938c10081395c694461006491431718e1002491471718e1844491410718e1840491450718e10085186323b8c003107960240580004),
(0x2700145084647041b024c0f9b88fba0000000,0x9bce2745f30cfe8b4856b81e32457385e51468bce09266945940f58ba856518514218ae7958d8ee54341e02a2e351b108463708850020302020110e371a51284009623248ce382014883899c72800c80e589b8240596c0040007),
(0x2860145084647041b024c0f9b879ba0000000,0xea61d950843eb1a202b3c0189c4e6745f30cfd16e078c913aae70bca289e68c11a4f482c5a4ee47ac1a2f2859352312948b5610a362b9c6c7716a082a2e351e874462e0884a28158080c081808510627938c18081315c79444180449143171cc180322145171cc1844491410718e1808510632338e013806960240580004),
(0x2160115089844640f030c39966e9ea0000000,0x26f389c97cc340a352116e078c0a489d70bca071446abda2b08b49d1ef583352312959bde332a62b9e1236290b46e541c10cf239420e8dc2215800140c280c320627938428c5201891604e3008590c31708e20405389d2798600360407cab2a85c5bd6e9c80008),
(0x2e001d008e045840f030c2791e1f2f0000000,0x4e2725f30cfc0205703c6051392345e7048ac991ed350b5166e6739dd027841158d45836118b4310101820110c389e4e282031c626964e20622142061e513000940cde54c0003),
(0x21a0115089844640f030c39966e5ea0000000,0x26f389c97cc33fa352116e078c0a489d70bca071446abda3265834a2c8f7ac19a92959b99ef2a62b9e1236290b482541c10cf239420e8dc2215800140c280c22062793862887201891604e300859083170ce20405389d2798600360407cab2a85c5bd6e9c80008),
(0x2250115089844640f030c39966daea0000000,0x9c4e6745f30cfe909c703c604e17940e292546abda2b08b49d1ef5834a1431859b99ef199539e120f1b0dcd038219e472841d118622215808100c184c439622940020c52098b1600e30c2720212894430c2728232810420025309f271c60034059ccab2a85c5bc0006),
(0x2260115089844640f030c39966d9ea0000000,0x4e2733a2f9868d4845bc605244eb85e50346abda2d293a3deb069435166e67bb15cf09078d8a42d1b9a070433c8e5083a110ac0008050308030ca189e4e1083148062c5813881014e2749e61800c40c1f2acaa1716f9c80007),
(0x2290115089844640f030c39966d6ea0000000,0x1389cce8be619fd1a909c78c09c2f281c524a8d57b464cb08b23deb069428630b3733de332a73c246c52209a070433c8e5083a230c4442801020140c204c228227938620872098b1600e20a510198140ce28e5001981488e20025309f271c600350507cab2a85c5bc0006),
(0x1c20701d008e045840f030c2791ef82f0000000,0x2ae5f30cfc03464e3813cd27a4162c8f58b09a6b261b5122e64939ca477408b46e5635160d8462d1b8944c27141ae0202021c0089a91a0d07820338a2541a419c0089a91a8cf8020114c349e0e20203bca25c1a419e0089a91acee8041019e32c89038622902061e50302011203348ee282031c626964e22242a8e662163902011ca379a502020118a371e502000b037f192bf092d5305),
(0x1c20701d008e045840cc3302791ef82f0000000,0x15730cfc029c67a79c4e37a4162c8f58b4d64c36a24566e649315ce523b8b46e5635160d8302d1b8944c27141d40202021c0089891a0d07820118a349dd0202011ca3499f021c0089891a8cf81e0089891acee8020119e32c89038207246244186786231c206964e20202906261e5032242998a3a06b902011ca379a502020118a371e502000ac324afc24bfc55305),
(0x234c11c084647041b024c0f9b8cbe30000000,0x4eaac5f308068aad703c6489e4734940a161b118b091b4b06e54171a8d87a1d0a8040404028180e110a0201988289e4e282010e46245c53861010e6748512861008e6748912820190e6748512862019c42bce14062019040bcae38202c86283946202019a42894ee200094266f5517003),
(0x245c11c084647041b024c0f9b8bae30000000,0x251c4ab810b4d7b44075c02713aaad58be619fd1538ae70bc93cd16923dc8b26a28988c51b10024780a8b8d846370d4000202018100a060384a281844591011338e184823950674402044391411718e1844491411718e080f210da6810a0805231470710e2086f019d2404e1888f019d2404e2086e301f241c21888e301f241c292568331426c1e9258b720cd8094080f2189a6810a01290d13c16090ec04),
(0x254c1130858470418c2700f9a6abec0000000,0x13aaad58be6100a2d9f244f2bdc4f35838de9275030e52a26ac218a2c1b9507043361e8366e1500808060503044280804590c91338e2002e289ea4186080823990573c60804391491718e08064395d2144c2002f299cb408e2040f119d240ce2040e309f241c608046710af38e4925aa7a04c811618892395d0680c00290bf827102),
(0x285c11c084647041b024c0f9b87ae30000000,0x27556b917cc33f4e2b9c3254f3451cd247ac987296235547091b10024820a9a8d87a231b86a00010100c0805030442818445910113b8c38250195a1490c204439141171cc184449141171cc080f210da6810a080523949070cc900275344933a02086f019d2404e1888f019d2404e080f220a0e69469256a3b50063e090027534492ba0080f2189a6810a188069102f2b8e002a0e13c160905d0040006),
(0x334c11c084647041b024c0f9b8cbc30000000,0x556e45f30cfc02ad703c53cd293a8120a161b11ab0862998d02e351b1083a371ec427e55b78140202020180e0806620a27938a3040381c52216208071299d0508e0822d31dd250e0080c720a058c8608064399c5944408062399c594480804381891714e188269100f2b8e080b218a0e518800270a550ec9d0160917006),
(0x4207c1130858470418c2700f9a6f8ec0000000,0x2b05f30cfc029c67a795ee25838de8e4942c986d462421cf09960dc7043351b0f484181ec947e55941d002020301c25080882020ce6415cf10800b8a27a90618800bca672d02382021c62419ee29e00990922cee61c10118814869782023c66749023820314e460e4f10a3310e288650008103ca6749023881038a27c90618201488673d233820238a27c9061800b0367101),
(0x4215c11c084647041b024c0f9b8eae30000000,0x158b917cc29c56b815ce1794951a9e6949d1ea061b11ab0862c24812c090dc2a6a3621074463d8c8fcab1a8000404050301c2508088c100e07144859062204e6415cf00c100e071449228c1182272405228c11822714092286221c20419ee28a1182272405230a1182271409230203c882839a51883138c07c9070862238c07c907086223ca67490038a100e071448690202c8438394620202c882839461862204e67164f00820486673d2138202c862839462000bc48ed9d4169d1700900107),
(0x8254c11c084647041b024c0f9b8abe30000000,0x2ab58b917cc33f00ab5c0f146a79a2d293a3d40e4593118b2b960dcf02e351b0f43a3d88510ab28008140c070885610128a062200e6415cf088313c2674900386223c267490038202c0468c9433820190e571a511020188e571a5120a100e0714886886223ca674900382029c8281a32186114805245c6386221c2079a4e286221c20419ee28821b8c07c9070800b0355405a745c00105),
(0x8294c11c084647041b024c0f9b86be30000000,0x2b05f308055ae078a353cd293a3d40b26235654a362cb06e54410b8d46c420e88c7b109f9565001010140c0708820250806620a27938a188803990573c208065209478b8c20c4f099d2400e1888f099d2400e080a638a048a86080a281872244e284038185221e21888f299d2400e080a620a078c8608062315c79448002a0b05a74f80245c00106),
(0x207c113089844640f030c39966f8ec0000000,0x27555b917cc20145a71c09e57b01a2b060b4da8f683ace54c5958b0a52c168dc70431c91108462d141ae0202018100a06038442828c8694450030e188b200587810c0808538dc67a0408082794d21b8e080ef3124e688a080ce3924f688a002e069d8011727204),
(0x215c113089844640f030c39966eaec0000000,0x9d556e45f30a2d38e0463864a9e57b064ea06a46252b3733de54c58483c592c090dca838219e4723a1a800040403020140c07088622c82061e043020209c53c86f3020214e2749e61862290e6606500080089c53c86f3020214c371de81080089e53486e39e0205283b4b271c020528334b278623482081d452000b82bb19d85c03),
(0x225c113089844640f030c39966daec0000000,0x2745f30cfd38e0463864a9e57b01a2b060b4a4e8f69ca142d47b41d672a62b9c1e121b9a070431c91074462d0d4040403020180e204c32822793843048538dd20444188a439981940008085389e674867b80d20531915080865530e932e408085389d27986204c3281478b84002e089d85c02),
(0x307c113089844640f030c39966f8e80000000,0xaad60be6100a71c08d57b01a2b060b491ed36a3da0eb37bb1612521b8e086791c9107446389c8e8de020080c0a8c06b31d8d516408085309c77a06204067945219dc8c06a3998d596408085389c67a06080867945219dc28c5021a51604e188a4399819400704046a0b2325e080ce3912f688a38c4481431900c30c4481431900e08085309c77c8608082794d21b8e080ef3124e688a080ce3924f688a0028102ac5c02)]

private def rows18_16 : Rows := [
(0x315c113089844640f030c39966eae80000000,0x2ad582f985392546a795ec068ac182d25034da8f683acdccc5738d86e38219e472441d118e2ab778f8080003022301acc7635459020214c271de81881019e51486770203bcc45b9a22a301a8e6635659080099e5148677020219e51486770812806271df230a138c8089a4f10a3140266464438c309ca0942241020214e3719f211c0091a82a4d278e3088c5940910020214e2799d218c3088e5940910080089e53486e39e0205283b4b271c020528334b27840248a341d213000a050aa01),
(0x215c11c0886441c03c3c03e178eae30000000,0x9d556ad722f98538ad5f33d7e8d4f49d1ea072bda0f1859bde54c5848d8a52c090dca815171e43084180d4000202018100a06038442818880714f20bcc20c40714f20bcc080f210e055988080e520e0692c42840381891148e0805229870610e188863950173c020860794d20b8e20860714f20bcc3841019651588c3041019651508e188122902f618e304a72023280c400300d3b67702),
(0x225c11c0886441c03c3c03e178dae30000000,0x13aaad58be61a2a717cae5fc951a9e473491ee450bda0eb3733de54c5958d8a412340545c790c0bd081b180d4000202018100c0708883101c53c82f30c1202471c05128203c843815662061048c41458539ee130834c6454082181c53c82f3249629e80360258203c86281566224962dc8036025020148e51c18430c138e408949010e130ca08c8901000bc32789dc0003),
(0x234c1130898446403c3c039966cbec0000000,0x13aab5c8be61a00068e8b67c913cb060b4940a17b41d66e6628b0a8681c10cf239420c0742a010100c08050301c22080c32922793840807111912610e08067290cf88a43040538dd22444080522146f618e080522906f618e20402794d21b8e290c7081a39384080523106e61ca290ef3024e6882290ce3824f6882081c829232619e00290c2a80002),
(0x515c113089844640f030c39944ffe80000000,0x65002af528c0acfca216048b562e4572f9855ae0813864a8d6034560d258b4ded078c2cdccf79531612360a90c723a231b8e260393bc6a50000884a103144181c910486200267945219dc3144181c112486200c32854793843983110db0900a20023794d2138e20403714f213cc08083714f213cc9406b31d8d516220403794d2138e20402794d21b8e08083794d2138e080ef3116e688a28c5009991910e508645b0c80424080ef3124e688a080ce3924f688a0808538dc67c84700246a0aa33e4200c228547938620022794d21b8e012b159d8ab02),
(0x315c11c0886441c03c3c03e178eae20000000,0x156ac17cc68b4e2b57ccf572fda09e68b4a4ea072395ed07733dd8b0907901d0121b8545c790c0bd081b180e8e2ab6f09c000203020140e1109627285b21accf8226285b21a8ee804008ce49218530a100e062445238c1182271409228c119ca09422410a119cc0942241062214e1719f201c2191882a4d278e100e052464230402164349cc808401c8c141d8428c100e05246423882181e53482e38e1040659456230c104065945423840191922a4c14000cc44ed3bcee9dc0005),
(0x515c11c0886441c03c3c03e150ffe20000000,0x65002af528c50ee6a20a048cd4c3b2a19087d63440968044d56ac5c8ae5f45b3d5cbf92abda3044734a4eb172395ed0759b99ef2a62c241e383c8605e1b18118e2726f0d4a12f000100c2212840c5006471c48280c1182272405228c118227140922a42181c83a8cf60a118226240523883101c53c82f30832882071df23227285b21accf81c220d28330aa7883101e53482e38620488563d0138a431c626864e002010cc461e4a28e104065945643020148e55418430401bcc461d012820310e550e5010c138c82896120062214e1719f201c2191882a8cf9082300a351e4e08820486553d0139400b082821669008bc5e755c4ee9de7905),
(0x4254c11c0886441c03c3c03e178abe30000000,0x156ac17cc60156af99e8d4f23a4e8f50395ed078c4a544b37339e12362014a58372a1e05c7917a121a301d1c4e850753ac040403020140e12888a100e071488688201c4c55418438201c4c55c18438a1012071c8513020188e561a5120201c44554986382019a251408791c2191882a4d2782034065945423800cc267a5c4ef004ee05),
(0x4254c11c0886441c0cc3303e178abe30000000,0x2ad582f98c02ad5f33d1a9e71239c72747b51ed078c4a544b362c246c40294b06e78171e45e84181c4e85097008100e0f8ac44282841021a3260ce2841011992890e2841120e12618e80405530f232e2080a76404b1ca20806591c5021a2708646a0a9349e080648944c31e40806689c50248a080d019651508e080a720a12898618885301c77c82002e0c3bd719e8ee04),
(0x4264c11c0886441c0cc3303e1789be30000000,0x2b05f9f8055abe67a353ce24738d1f2850c6144e673c246c40290dcf0794243460ba391d0a00202018e1040858c963320101d8b348aa8820390c558e3010203948359a1110e00c0458a5633020348e3845452020214e361a511020196472405130203c4438496520e1040458c96330203c0458c9633000902cef9e4ee5c40105),
(0x1c4c2c8c807806181cc2cd89e26ecec0000000,0x172b996402050885ec70268b89e6f57b46252d584465cf0995c308c7b1da1894713a1d9ae020302020214c281e281820340e4645e22a00091e82b0d1482021cc588e5010203c4c46c1e22a20091e82b4f0488101a2514867802020e053c851302031ca478e5010812806281e323221011e82c8f048622a82071d643020214e284a261862298e450572006229cc45057200622996a2480e38008c414001),
(0x13432383801e07801f02f07ffc61c1c0000000,0xb9956840102846c8cf703c5e7066ac65cf2b333e4607b188c8c0743b2be1443873180404188868941209e0284c038d044c84304e020d054c84304e0189054c8840026724eb2b5840027724cb2b1a304e3402452244080e520d264484080c520d274484080a620d274484304072091249461888639601944018887316219400284e020d064c84284e0189064c8820c468941209e0284c0391034c8418885082078c8c080a6189074c88080a638d044c84080e5189064c88080a7311034c84080a730d044c84080c5189074c88080a69204c19d2080c5391034c84080c538d044c8400201b00),
(0xc22cc11c0886441c03c3c03e178d3e30000000,0x5c8bf3f008155abe67a353cd147b9250a172acdccf762b9e124029104d02e3c8bc603a3ea20e864740080c0a0603a0101d8b348aa8a010198a3c8ab88c101207148658820148861c5853862214c171df20020299701446750622142071df23020148c41c58538c101ca28ca041862214c071de80820219711406750622902071df23020148c51c1843800a434ef9ea7903),
(0xc234c11c0886441c03c3c03e178cbe30000000,0x2e45f9f8055abe67a353cd1473491ea072285cab3733dd8ae7848d880521b950d02e3c8bc603a3ea20e8506c008c100e07148858a0101d8b348aa88201c4a65c1843a010198a3c8ab88c1040858c943388228c2071de93020188e66165120c101c8284a251862214c171df200202997014467502028e0714492302028e06144923862218e5405cf0000a035713be7a3ba7905),
(0x134c238c807806181cc2cc7ffd813130000000,0x2e655318040a11b2345c4f37aa85ab0873c288c7b2421894743b055f60628c464a092038e204068945219e040865624eb335c20403894d2140e08083894d2140e080a418a078c8c188a8081c7490c4086c399cb69520808518a078c8c080873162394040808518a078a8c080868945219e0204a018a078c8c188a6385044c80188e5205064c80080f131250788a188a6391014c80188a7305044c80188c5205074c80080d039251788a188a7311014c80188a64a092038e0808590a2681c6001a1700),
(0xc223c113089844640f030c39966dcec0000000,0x2e45f30cfc020545a71c0af603451ed39428630b373315ce2c290b4d0433c91108462d1b8fa883a191d4eb01018c3112070482589c1015a9248c878202906271de93020209c53a46f3020209e53246e3820214e2749e61862216260402a3862244a6941813862214e6606510020214c27c9c71862244a65c180386229a502440c3800a0305c01),
(0x1c432c83801e07801f02f18e638e3e30000000,0x5ccb263008142217b1b3dc0f179c1a0f1894b55cf097d8c0f631430c8e87646902190e878080c0830407209525946304e35024522c4284e35024622c430027209485946080a620d675484080c5209475b06284e020d465c84284e0189465c8818887316219400080e5209465b46284062095259c618886396019440188868941209e0284c0391435c8420c468941209e0080a6189475c8818885082078c8c080e520d665484080e5189465c88080c520d675484080c5189475c88080a69284c19d600231600),
(0x2310149085844c41e021c339a6ceb60000000,0x4e2733a2f9867e9c81385e51492abdc4f38ac991cb050309a7175946123089503c80772a1a07043352108c5a188a0040403020140e104a4302079386104c3282279388080c2391c593c608046910af70ce0805220dc7698a28826391d2040628801910d070ce30025391d213c630024289f23b86002f099ec0002),
(0x2e00154085844c41e021c339a61fab0000000,0x9530eca6421f58d1022bf001cde71399d17cc33fa0005c0f18144e488d583064ec28328564f648c2146523b9a10438219a88884230c44425140ac04080607c2010cc589e4e20202186279e5128201148371e513004b40d720040003),
(0x225c107096047041b024c0f89edaf80000000,0x9d556e45f30a2d388c70c953cd27a4162d2758b91eb2850ac986c4843141e2c090dcd056419b1086e1a8000404030281c221848610227938a20c0191851714e1040570cd23bc80804570cd23bc8290f20820650c4002c0521416210f13c0835d17308),
(0x229c107096047041b024c0f89ed6f80000000,0x27555ab5c8c33f4e38118e192a35a3264fb49e90558b91eb2850ac986d46242254b4078d824412b20cd87a231b86a0001010140e1048618227938a20443399d2044a1040570cd23bc893123595c67aa010487181468b8a9259042c6d2bd481c856a8cb1c64104c7181658bc87002343c891364002e0920c16210402165706),
(0x285c107096047041b024c0f89e7af80000000,0x27556b917cc28b4e3824a9e68b4a2d2758b91eab261ca588d58428d8a2c960490483361e88c6e1a800040403020140c070888300645145c73040099c32c8e478a4198e08ca011000b00c4f14085058843c5745ccf009),
(0x289c107096047041b024c0f89e76f80000000,0x9d556ad722fcfe8a9c70231c32568c99a4f482ac5c9285930da8c46aad18a0f1b0488256419b0f446370d40404050388110cc57481139ee034414c643420531d8b2287190412146051e2e32496adc83b20050413146059e2f2000a81bec14016210402165707),
(0x325c107096047041b024c0f89edad80000000,0xa9876543210fac68812e0249aab582f98d38e192a79a2d27a4162cb17224164c36a311aab4629a0ac6a419b0f43a231ec94ab77b641400010100c0e11094e40c403549a2302010ce5719e8206131c408964f20c3202070c851286121c4089a4e28832860704452308300606145c538402c86441d213004b020833c67d3c050058841027c5d1730b)]

private def rows18_17 : Rows := [
(0x385c107096047041b024c0f89e7a780000000,0x155ac17cc29c703864a9e68b49e9058b2c5c8f559311aa925a315ce8141158d483361e8746e3d92956ef07000080a898659302b23e0814c4644ea1ae40804478cb2399c20ca6382028c820804430dc793ca20c018145171cc1002670cb2391e100f219106484a00290813cf01408305a7d1027c5d1730a),
(0x525c107096047041b024c0f894ffd80000000,0x1530eca86421f58d1025e0144d5ab0572fab5c102463864aaf68b49e9058b2c5eb2861b5188d55a3142afb361e874463d928fcee778d65ea50101844253102391c1028a21008718546938a20ca181811148e3901208d51688c1848610227938a398b008e515888398b008e515808184c71022593c820ca181c51048c700414a08d1a9e20ca181c11148c290e230d419400700226a06a23e41008518547938c012b0ea0680141765d67f1027e08),
(0x585c107096047041b024c0f894ff780000000,0x3280175a946a561dc1060261aa61d950c843eb1a204c00229ab562e4572fab5c102463855ed1693d20b1658b91eb285930d88d54931502fb361e874463d928fcef1acbc04221284083282060c85138a408e46040e288402146151e4e32261964c0ac8f80c53c0239456220c53c02394560208329cc180a5100a4388c350650002011c83419ee29c0089a81a88f904021c6151a4e2808a82d75a0680141761027e07),
(0x231012cc80e44c438007c339f0ced30000000,0x2733aaa5c4ba5f4e2b626ae8a4951b2647305c6a061285aad61b100cc122a1a05c8437214502b000080c08060383e251046620227934a1002d38dcb514808043315476b880804590dc733481002e395ac50cc0804520d47734c0804e395ac50cc18824399b2044a20023399b2140a10024315b21b8e1002d28dd25188002a0b5dce2ff3fefebf906),
(0x254012cc80e44c438007c339f0abd30000000,0x54c3b2a190fd634402160107399d552e25d2f8055b2446abd1cc193a8184e48ba41ed296ab586c40331e05c38421b90a28158080c0a07094201948289e4d30201164371ccd2041010c56c86e384101883748ad3841034a3749462020138e56b14330a33902079a5110049c1d7738bfd03),
(0x285012cc80e44c438007c339f07ad30000000,0x1399d552e25d2fa72271446a795e8e60b8e4ec28bca120d494b5632a36b0d880661ba0a5c8437214500001018100c0707c612144089e4d308008ce66c850282010cc551dae20201148351dcd30400b4a3749462020138e56b1433083088c56c81138201164371ccd21a01052a1c0927000ac2577ff3fd38bfe05),
(0x925c107096047041b024c0d09effd80000000,0x4d43b2a19087d63408970064d530eca86421f58d102620144d56b1722c9857ce078a31c32560349e9058b2c5ea9059311ab2a5a314cc6a3d0e88c7b25131de35970000422128404031c615964f2083286060445238e40c403549a230612184089e4e29e0105283346b70c5388835865000c53808358a500820114c341dcf208328607144123083286070445230e40c4a36c24031e0089a81acce90403146159e4f20e42c023945403008a43a7fa068020d765d4502167e09),
(0x2d001b0c8e0441c2301cc3e11e2f4f0000000,0x2733aaa974be0102d257cd18aa3d4090594a5451949314a4813c208ad1d17a108c8501018140c0707c20118a381e512020111e32c8d13820116033c88f30a100cc48c84d38622902071e5130202906269e513000901a1b90d4df640005),
(0x985c107096047041b024c0d09eff780000000,0x2380175a946a561e31060161aa61d950c843eb1a204c80229a9558b25facaf9c0f1463864ac068b4a0b1658bd564c394b11ab2a5a39c585635061d63a231b8f63c25131df2e53008181020ca081832144e100c51856793c8814c4648ea1ae2780414a0cd1adc28c8081832144e314e220d61940038032115ab410c20ca7306029440290f008e51508c780226a06b33a4100c71856593c8022c0b5d67fa06805d88313c502167e0a),
(0x102540183c88644642c013c39978ab7c0000000,0x155ab974c20145ab53cc071305c71693a81a6f56a3da31295124858373c0b8f239421690a3b2f2649c50010100c080507c44166802642869145c0806530a2793483002d389cb51063040e391b2508a3040d389d251063002e391ac508a08062395a694480806a291ae888c080445186e3b4a08065309478b483040e111b250ca3040d209d2514608044698ae38e4002d0d51235eabab1a40106),
(0x10251012cc80e44c438007c339f0aed30000000,0xaad5eb05d2fa715d1492a351cc171a8184e448351eca26abdd8ad68d4ac6c400915070442c1b8f64838c88683500008080604028181f11059a11024a1c091702031ca28124e182021c6281a4d29a008a0a1a49270201148351dcd30201188351dcd28400b4e372d45202010cc551dae2020119441c0ad38400b8e56b1433120831ab321c450c408e4703c5028a30924713c113041038e56c94330400b8e56c94330c408e0713ca090a30922703cc29041034e37494520400b4e37494520411948089e4d30a3148e48bd0130400b8656c94430400b4a37494620a3148868bd0138a3148c48bd0138c4048e383d2128400b8856c94330400b4c37494520c40486583d2138c4048a383d21384009483748cd3800c87d7701),
(0x585032cc80e44c438007c338f0d3520000000,0x154aa974bf5b45c4e4a9e47305c72761391a8f694b55ee9262b5a34811b90506442c1b8f64838a640c0a07000100c15894612144089e4d30201188351dcd284103885549a73041034e372d452020119441c0ad3841038e56b1433081282461c05138a4181e60c8513820138e56c9433041038e56c94330612184089e4d2883281e60c8513820134e3749452041034e37494520a31482444520304103865549a730400b4a3549c720a31488643d20388329cc178a5100e0148244414330400b8e56c94330400b4e37494520401948141e4d3000ac5d7738bfb03),
(0x4215c107096047041b024c0f89eeaf80000000,0x2ad582f98d169c463864a8d4f349e9058b49d40b1722c986d46235610b462b9c1e2c1b4b024542b1a9066c3d43474463d9289c356c8000404030384a22184c71022593c8184c51022793c830c8181c11148a0804478cb2399c314676400b0ca228c2489c1011a428c8181c11148c1008e3064f4946290f20820650c40036099f4f01408405a7c1008308),
(0x4219c107096047041b024c0f89ee6f80000000,0xab560be6345a71c08c70c951b264fb4a0b1658b9164c36ac2168c5078b06c122a158d47a869b8f6ba261386a00010100c08050301c28398b008e325888314f008e325888104c71822593c8104c51822793c8314e3106049440394923061150c4314e120d628c00314e220d618c0008043395c67c881808e3064f49c41808e3064f49440804478cb2399c00300c140f15d4850580106),
(0x2150583c88644642c013c39878ea7c0000000,0x27555b8974bf5b45a7119254f301c4c193a81a6d494c6654926283d02121b950f2831ca110a991a838000202018142530023291b2138e2848391811138e3002d389cb5106080669104e69ca30025189d2234e1844591811234e3002e391ac508a080a69088d71c63002e1115269ca808645c8c92b5e080ce1115269ca20860794d20c0e08044698ae38e468406428511c9c002a0e9986902),
(0x8245c107096047041b024c0f89ebaf80000000,0x560be6345a71c08c70c951a9e693d20b1693ac5c8b261b5144c46aad18ae7078b06c121b9e0ac6a41becd87a1d1b8f64a270d5b20001010100e1848710226938a20ca081c32144c20ca7302028c821040670cb2391e28c2491c1011a228c8081c32144c814e3544cc22e40805220d077b8a100cf2064e49462906730232804400330a13cf19fe7d210169f08308),
(0xc20dc107096047041b024c0f89ef2f80000000,0x2e65f30cfd169c70231c3254f27da51658b9164c36a311aab4078d824373520cd884231b8f65e3f1386ad975800040405038c408e270404590a408e271400a302010ce5719e820a4186070444a3040091e32a4e67040184e5719e921e00a0625a5a670c4186070445228c408e27140122840099c32a4e479c0105282346a79e00a062925a67041015c3348ef21e0105283346b70a4186070445230a408e271401230a430ce180a5100a4304e388a500000b048f15d8f014084214405d2575cc010b),
(0x102540583c88644642c013c39878ab7c0000000,0x562e3722e97c028b4f301c4c171c9d40d37ab51ed29512cd24b4162046e783ca0c72842d214765e4c941d0f9010100c080507c44166802642869145c0806530a279348880276a0ab1b94880277206c2b5408062395a6944818022395af3448080449186e3b4a08072291ae888c08044698ae38e4002f0951235eabab1a40106),
(0x22ce10709c044c41e021c3383ed3f80000000,0x9d556ac5f3080517244f27d82d26128564d4628b06e684191108462d4c0540203020140c07088400bce372d0520201148341dcf302011483748cf38201164371ccf20400b8e57a903302010cc541dee202010cc57c88e38201148371e4f3041038656c90731c1009e8348b1682013ca36b10722432156c124cf802013ce372d052083298e26061200a3310e260612004101483748cf38008840ea01),
(0x122ce10709c044c41e020c3383ed3f80000000,0xa9d54b65f00a2d3cd1713060ac269c1a50b27b2cdaaf79539c58366b8dc826a41911083a2d1ed0c7126010040604028182212841c0089e8324b168201148341dcf30201188341dcf28400bca36b10720400b8e57a90330201148369dcf30400bce372d05202010cc569dee204103ce374905202013ce3749052041038e57c9033020138e57c903302010cc579e4e20201148371e4f304103ca36c9072041038656c90730622142061e4f30a230c2061e4e2000b848ea01),
(0x24ce107095044c41e021c338aeb3f80000000,0x9d558be6100a2e489e4fac182c2942ca52a25a0b1ae37209e0868322212602a010100c0a0708820214c289e4f184103ca4449a331006b9710b04f5020118e3749e52020118e3795d221c008a28328af6820118e37c9c429e008a2832c8e6881008e57c8d11820116443446f384103c646c9073041038656c90730410190e3c86d7a496190e18a0a7883314e260612002013c646b10730a3310e260612000088457801),
(0x34ce107095044c41e021c338aeb3b00000000,0x55ab0532f98c028b922791cb06934e0cd47b28a32b4628b0eeb56b904d48322210f671301fc0c0c0101020220808530a2793c6080a7309448b86408066b8690a9e08087309658bc6408066bc690adc708266bca904901040f3911268cc0808730a2593c6408266bc69049c080a730a249386408266b869049e20402395f234460804430de7920a308682024f4942308682024f49c200270f00),
(0x30bc143095044c41e021c338aef4b40000000,0x2ab583180538e279c111c9f5830584d359351ab2a5a314807709104866a41910b08423168dc3c1eaadf50b970180404040303822128a1c10092d348a878821964704426808219647044c180a2192470442680a219247044c180201192e3a06d79c101928148ad788201a050c5e338e41c0c29456028e51c0c2945402020118e3749e52020118e37c9c42800c03283a097903),
(0x349c143095044c41e021c338aeb6b40000000,0x556b05f31a71c325713ce09154727d60c169309a70659351eca26aad18ae7209e0868322210b47b1e0f556ef74c2c0c0001010180e1109441214c089e4f19c0099a82a44a79ee0064d3450911e0099a82244b702013c646a1c73020308e3715e82040304e3715e9204121cc08964f188218607044d2284129cc08924e18a218607044d22082098e57c8111881118e57c811182013ca46c9c7308200605345e33820138e57c9a4302013ce4749a530400bc646c9c730400b8656c9e731c0320419352579e0320419352470603484441d212820118e3715f22000c45d7801)]

private def rows18_18 : Rows := [
(0x3c1c143095044c41e021c338ae3e3c0000000,0x155ab562e45f30a71c0e192b89e7045830584d359351eca26aa4968d74110cd4442c118b46e1e0f47cef44838000403030562880c855b04a3ca20804f391c8694c80c858b0ea12e41002f291b271cc104a3302279388780266a08912dc1888081432344e0804f291b271cc0804e195b279cc0804f191b271cc080466b868249e08044315e793862080180cd179ca1002f391d2694c1002e395f2690c780c81064d491c700c81064d495e300f210d054848002d12a117802),
(0x4264e107095044c41e021c338ae9bf80000000,0xab560be6300a2e489e58305a70650ac9a8a2842d18ae71635c6e683c10cd50d231b8f7305d18054e9558080806050301c1c128ac20190f8a020114c441dcf182021cc28964f18a430ce160a1200201188371de82820138656c907302020cc289e4f282013ca46c907304103ce47490530833c0258c9603083314e2606120083384c588a5000e3244a0849660883380c558a3008833c0058b1613020110c579e4e18c22b88093d27084103ca46c90730c22b88093d230800c8480101),
(0x50bc143095044c41e021c338a8ffb40000000,0x8e0415e6918e4f8944340949ab560ae5f9f8055ae0813ce08c2832ca52d5952d2562e3520cb05a1e0cc7a80528080808060384425158a1c00890d2a4ca7841300e3715f2202029cc25124e19c0099a82a44a784103c646c9c73082196470442680a2192470442680a219247044c1802013ce4749a5302013ca46c9c73020110c579e4e182011cc46964f182028cc251e4e20e3248a0829620804983979a1578a0e8205),
(0x549c143095044c41e021c3382cffb40000000,0xca0055ea518e6b894430094a3280157a94639ae2510d0242ead582b97e7ead7040918e192b89e7048ab05a4c269c1964d494acdab085a31656400a9a8f2442c118b43c1ecbc000202020140c070884a282902291c1019a2280c71054493861002f391d2694c104c038dc57c8870402934d12a1e1002f291b271cc704024b4d12a1e7b8208b4d24244104853022793c61040f191b271cc3907008a51598a3907008a51580a104873022593c628ce62094194000804f28da671c8700c81054d495e2886181c11348828ce0209469402100c138dc57c881002e195b279cc1002f191b271cc0804638dd279480232165e6855e28604),
(0x5c1c143095044c41e021c3382cff3c0000000,0x19400bad4a35e11ce0838138551aad58ae5facab5c102463864ae279c122ab060b4a4ec269ac9ed2959b5610c5162042a7975110b0462d1b87824303765ea5010100c080507c2028704024b4d12a1e7b8208b4c94484104c038dc57c882086081432344e1002f291b271cc1002e195b279cc1002f191b271cc70402934d12a1e80c855b04a3c640804628dc77c88104833022793ca700c81054d495e20cf008a51598a20cf008a51580a28ce62094194001888081432344e3803230daa408a0804f191b271cc280c71054493861002f391d2694c100c138dc57c880135155e685a0a8404),
(0x20bc143085844c41e021c339a6f4bc0000000,0x27556b917cc20145a71c0af79a7d82d26134e50b27b4a5aac5738b05a4335110b0462d1b87ed7010100c0805038442830405391d213c6080cf191d2408e080ce189f2410a08082918ee1bca002a04a0d7c5ecf2a1d7a06),
(0x1006c009318e786e308f08c46118ffff0000000,0x15cb6010285c3b248ac62571d98138e87f20cc2395816c80204055a8f2144c284c038d445c840808530d475c84204a0189475c8c0808a18a2659ca188c4385856c8008085389525986188e4285866c80188e4081866c8a200263894c5946080855a8f2144c080a438d465c84188869301009da0808731623928418887315816c80284c0189475c88188c5392019300000f124dd36828d3863d685cd008),
(0x1003c00c318e7847b1c31c046118ffff0000000,0x15cb601028242e1d8ac5e552b8ec7c7c62184e0315846c84184e0291866c8410460315876c8808062315876c88080623118a69ca188e0315846c82080a43894c59861840731192688a290c038d425c82080479309128da08086928511956188e0291866c821880731192684a290c0189475c82000f0ef4bcff421a82ccf903d108),
(0x215c143085844c41e021c339a6eabc0000000,0x94712ea042d7a7a101fb00a54eaad722f98538e0463864a9e57ac182a069ac9a8f648ca98a0f161dc24371c10cd444421186a2b010100c08050301c28284c31022793882844391811238e080a69104f70ce30025391d213c620c468140c09e43002f111d2414e3002e209f241ca080ce209f241ca925aa7a04c80162844371891381408046910af70ce80ca4530eb14643040f191cb408e012b0d5f27b5ecf2a1d7a06),
(0x231c143085844c41e021c339a6cebc0000000,0x70934ae204c6a707c1f100a54eaab56b917cc29c463864aaf79ac182a06134d4291953141e2c0915070433511108461a8ac040403020140c070884a28104c3282279388104a391811238e08046910af70ce30405391d213c60805220dc7698a3002f291d2408e080cf291d2408e3002e209f241ca080ce209f241ca9256a231056be09254b2b1046ba03040f191cb408e188e4306059440012b0d9ed7b3ca8604),
(0x249c143085844c41e021c339a6b6bc0000000,0x13aaa97cc29c70231c32557c993ec169309a728593da52a262b9c1e779604882782191108462d0d5ae00010100c08050384428104a4302279386104a6391437440080a69104f70ce204a091c4f1c4c204e6289637c40080cf191cb408e20861814d1048e700c14a0ad149e3002f191d2408e002d095ecf25e80104),
(0x254c143085844c41e021c339a6abbc0000000,0x94712ea042d7a7a101fd0085ceaad722f9867e0145b82489e79ac182d293a8184d3594a544c5161dc6e781c10cd45842118b42a010100c08050304428080a330a279388080463911270ca08043914d1238e08067310af88a40804590cd1710e2840638dd214483040f111d2414e78027434cb23a292568231466c1e0804a38dd1698a08065908ee890c20c468140c09e408052391cf694c012b0d5f0f202),
(0x4225c143095044c41e021c338aedabc0000000,0x55ab06131a71c08c70c953ce28245560d269c1964d448ca9680f161dc2437341a9065886918b4ba1e8f86a00010100c08050301c251586444280804f291a871cc70022434a9329e3907008a32598a20cf008a32598a780224348932dc7804d30568491c20c468140c09e4204c31022793ca20c2289c1029961002638dd2794820c2289c1029a47804d30648491c38c9128612588c20ce6289618c000804f391d2694c080c238dc57c8808047311a593c6100ae2064f48cc20cb2081878184003313a12825e68504),
(0x2c4c143085844c41e021c339a63bbc0000000,0x9d558be6100a2dc1244f2bde6c16949d84d3834a164a2518b0ee373c0e0d4442c2108c5a15008080604028181c110a020118e4449c3282014864699c728201486471da628811c8062be22382014883699c728201488371da62881018a37c8f110a41c0c28c98038c103c447490538c1038e27c90428201488371da530832c0c28c98038a3240c28c9803800a836885f28703),
(0x30bc143085844c41e021c339a6f4b40000000,0x556ad58b917cc2014e3815ee279a393ec269c1964d46aca98b091690cd44442118b46e1e18156de03008100a070884a10080c23910573c63040f1111270ce080c7289047b863040e3891278ca2086591c1109a03040f191d2408e2886491c1109a03040e189f2410a3040f2911270ce0804e3953268cc080c2391c593c6080cf191d2408e080ce189f2410a002b0da0d7ca1d7aa1a7b06),
(0x349c143085844c41e021c339a6b6b40000000,0x2ab582f98538e192abdc4f347305a4c269c1964d47b289aac573c242441219a8885842118f63c302ac0c0002020140c070884a10104a43022793863002e2091278ca080ce189ea410a080c23910573c6104a6391437440080cf191cb408e204e6289637c40104a7302249386204e53022393c4204e23022593c6204e6289e39440080cf191d2408e104a6391c39440080ce189f2410a080a49184f1b8e08082918ee1bca08052391cf694c3002f191d2408e3002e189f2410a002e135ecf2a197a04),
(0xc245c143095044c41e021c338aebabc0000000,0x1722f986808b4e381c3254f45560c169309a70659351ec916aad18a0f160486e4335110b0462d1b8f671300f86a0002018100a06038a408a27040c391c00b4c25250579c0134c19212579c0134c15212578400b8656a5e731c00b4c2925057840304e3715e920400b8e57a5a431e00b4c25a50471e0134c15a12470400bc646a5c730400bce4725a531c032041935257820115e61a0e47041018e3749e521e0320419352471c0320415352579e0134c19212471e00b4c2925047020111c61a0e57841018e37c9c429e0320415b5247083288e181a510083284e289a500083298e160a510020308e3715f2202011cc46964f1800bc6e8401),
(0x770934380780618dcc2f07f91e8c8c0000000,0xb994e8360008141211923cd62b384be4d4797e928bc2a5caf018130e094a1300e3411321020218e540d321020290e34193210a13006241d322020218a341d321020320627952720a1018e2449241820311883ac4f4862384a489a500020130a41a2273020138c41a22728812806241d3230203106241d322820290c341d32102019a2723ca29083288e6706120081280e640d321081280c341d3210623c0c48c9a0282021a4813065480068514b8b94c03),
(0x1c2c2c9880f0043819c34da1e86bcbc0000000,0x2e5732c8042217b1c09a3156938de8e47ab51eee795c308c6e24218945e388f8c8fb01020140c080c2391058446080c4289078c06080c5391038444080d018a2c410a3003018a2c410a080c428a279406080d11920d408e300311920d408e080c7289048c06080c23920594463041020a3241ca08047315e49406804068a0522bd23041119212408e080d119212408e20ca6389c192803041018a32410a080d018a32410a188859280c09d600221300),
(0x21901070846449c14c2b0361b8e6f80000000,0x1389cce8c2639f4fe8e8b4e2f9192546b8a09264fb8de9058b281851759395ed187bc22332a73c26560f1604882540a9a830840d8c0f62515810180e308e120e2593c0308e3285e494409002442ca9329820cc7081e584840035041b40e01804048070640008),
(0x22501070846449c14c2b0361b8daf80000000,0x4e2733a3098e7d3f45ab57ccf572fe4a9e71411c6f482c5a4ec269c1a2f2850b9630d57bc22332a62b9c1e36091a02a2e0c161081b3d9204a28158080c080603883304e28964f0083308e17965100810197214467608130e40894ec108138e40894cb1000e41689030370800005),
(0x24901070846449c14c2b0361b8b6f80000000,0x4e2733a3098e7c8b4e2b97ed046b89e69f7a41584d38345d64e57b289ef088cb9c1e2c09104f01535060b0840d894000202018180e208e130e2593c0208e3285e6944020412114d160ce204e2902262ac6002f041b4200080301c0006),
(0x820b81070860449c14c2b03619ef4f80000000,0x4dabd60c74100a2d38be67a35c5264fc5962c259355ef1962b9c583616904ac6a17960607e440086233c8071e4508c221c608be45082013c8391d0532484adca0442c68201bc8291d25324942dca0402c682013ca391d0430008c1e8a1b8510e4380480007),
(0x2c101070846449c14c2b0361b83ef80000000,0x1512eca8463f28e90095c00c4e2733a3098e7d3f45a717c8c572fd1ae279c124ce37a4162cc269c1a2eb272bda30a284465460f16048f0820a9a830580d8c09025000100c0806038832984181e510062204e68964f006209a25038e4906209e25034c490a408e4614220388208e462be203804d418ad0080e2b00005)]

private def rows18_19 : Rows := [
(0x820d81070860449c14c2b03619ef2f80000000,0x26d5eb0639f4fd38be67a317ed092a35c4f34fb8de91658ac9cad57bc6654e78d4ac1e2c1b904ac6a2c06c607e4400008083045221471780e304871822f91445a1898c80d78541006f20647494c6a5c88484b78d40804f28e47410c002c06a286e144390e0410480008),
(0x824581070860449c14c2b03619ebaf80000000,0x136af5831cfa7e8b4e33d18bf684953ce271bd20b1693ac564e551355ef1973cac1e2c1b048f056351603630262200004301f208d24608e184873022f914418452214d1780e0804f20e47414c5a1898c80d7854100cf2064749469250d62c507014002b075f4510e4381040006),
(0x824981070860449c14c2b03619eb6f80000000,0x4dabd60c73e45a717ccf462fda12546c99c6f48b2c5caf651355ef1962b9e560f16048827835060b0840db300002020204121cc08be4518411c885345e0382013c8391d053081048e264566286033c8191d25124963968336005000ac1a8a1b8510e4381040007),
(0x1825801070846449c14c2b0361b8a7f80000000,0x156ab9867c01a32b57ccf46b89e7044fbd184d359395ed1851355eec584c68583620950f02e350bcb0302d0f4e88a01018100c128a083115e60402939000914b1247160c313ca4441c038e22c8648bda031400910b2a471608328a0603c2938c32c04453dc038201148389e4830202c88389d4232096388f50e4b30201488389d0531e96389040e4b302028e4251c913228928206b1c2582014864899072800bc3c195f80703),
(0x2150107085844e417028c319a6eaf80000000,0x1389cce8c2639f4fd16e078c0918e17940e4a8d4f2bd611693a822eb26ac22332a62c26560f1b0dca838350e5083a231ec000203020140c28cc4386029440304e32022593c4304e028de4944420c465c81009d8080e5311a393c400310521d805fc863cc0006),
(0x2190107085844e417028c319a6e6f80000000,0x4e2733a3098e7d3f45a71c0f181231c2f281a353eb0502c9ab2a62cac1e2c1b104a838350e488841d118f600010100c0805030c438c208164f10c1388808964f18c1380a2792511820394c468e4f1000b4105221d805fc863cc0007),
(0x182c801070846449c14c2b0361b837f80000000,0x156ab984c73e00d1916ad5f33d1ae279c113ee37a309a7068bca164e57b289eea3738b0827841054d42f181687a62320080c0c07064382b8840452c522a1830ce4081e582443104391c10095e8840442cb2129808046911053c460805230e27410a20cc2395e1940028cd2102077102188d2201c7794200310905401a2c6d1bc3706),
(0x82c181070860449c14c2b03619e3ef80000000,0x4dabd60c73e9fa2d38be67a317ed092a35c52671bd20b1693ac5caf651355ef1962b9c1e2c091e1046a0c160363024330040410465302478bc820ca6106079440104833822f914c204121897161ca300ef286434904300ef2064349449256d620ee8014002d07604390e0410040006),
(0x182d001070846449c14c2b0361b82ff80000000,0x152f0ca86025f28e902660360d4c3b2a19087d63440998078356b998e7c0145ab57ccf46b89e70471bd20b1650309a6b28c289aaf751b15ce2c1b150f082171a85e84181687a4e283a1f2ea01010100c0707c442b30c8181c5203ca20ca281c2f048c30c4f29250704e20c4579c30048c188278948d302420cc7081e5848420ce6081e584840809210d7161ca0824c8a88b31500824b8a88c3950080922897161c60824c8a08b30940824b8a08c38948a24a081ac709620cc2395e194003101219430608e310121882f614e023511054f41b4010080006),
(0x82c481070860449c14c2b03619e3bf80000000,0x26d5eb16931cfa7e0145af99f2446a79c4e37a4162d2758b95eca26aa8d8a2c1b0dcf08235060b0302433004190e0ac61011e62ca2238832982081e51102020ce28be453020191e289cb232485b1aa038314820191e229e3232496adc83b2025000a81c510e4381040005),
(0x82c881070860449c14c2b03619e37f80000000,0x9b57ac5a4c73e00a2d7ccf92235c4f39327dc6f48b2c5caf6513558a2c3c1a83058183309c2a0101010190e0ac20110c341e2f2820208e38be45302021ca259a511820114c391e2f2020111e329e323000a0168a1b8511bc4105),
(0x2450107085844e417028c319a6baf80000000,0x9c4e6746131d05169c7040918e17940d3caf60c5a4ec28bca164a26ac2232c59583c6c121b9e07043350e4b0841d094500001018100e204e33022593c478026438e92364080b2209c7698620c465c81009d820467900af888c0030055f4013cc0004),
(0x2490107085844e417028c319a6b6f80000000,0x1399d184c73ea3a2d38e078c0918e17940e4a8d604993ec1694598517942ca30a26ac2232c59583c58123c10cd4392c2107425140ac040604038a438c4181a510081388c08964f19e00990e3a48d90202c88271da6188238ca159a510000cc14523cc0003),
(0x2c40107085844e417028c319a63bf80000000,0x271399d184c73e00a2dc0f1814911a9e583062d276134e0d28594614508518b06c373c208706a221607425140080c0806038832982081e51102019a25138e4902019e25134c49020214e68c86f1000b012882b80003),
(0x182d00107085844e417028c319a62ff80000000,0x156abdccc2639f00516e078c095ec068ac182d250309a6b28c355eea3628b06c3835110b0841d118b4242733804040307c4425310e028d227c023988f1020848c2310e50812383c408245434911bdc080678948d30a40808579c4d19a428c5221a30500e9086c8a88831569086b8a88839580805221a2f40ce080523122f40ce080523922f40cc080478948d30e4080a26c4c81ba4310e30820593c4310e028de29402002d109340102),
(0x21a01150846449c14c2b0361b8e5ea0000000,0x1389cce8c2639f4fd16ad922755d1446b89e7049327dc6f482c5940b272bd9ef088cca9cf098d4ac1e5216904a815350605e840d8c0f62502018180e30ce120a0593c0308e020e2593c2308e3281e49442300321149160ce0035040080e0200600c0404807064000a),
(0x24501150846449c14c2b0361b8baea0000000,0x9c4e6746131cfa7e8b56af99eae5fb42288d4f411c6f482c5a4e8f6134e50b272bda312951466120f1b048f015171a830840d8c090251400004060603883388a179a5100810486534582386129e40812261000d80e8d609230380c05e8c0080009),
(0x24601150846449c14c2b0361b8b9ea0000000,0x4e2733a3098e7d3f56af99f244eb411a9e79c11c6f482c591ec2834a164f68c289eee784c6a560f290dcf02e350605e840d8c09025140000c0806038a33848081a511083380c28964f0883388a079a5108800c86534582388038e41898ab1000d4140e0040201c0005),
(0x24901150846449c14c2b0361b8b6ea0000000,0x9c4e6746131cfa8a9c56af95cbf68235c4f38227dc6f482a3d84d3832c9caf60794824413c0545c6a0c0bd081b12800040403020180e284e320a069440284e230e249400208e3285e6944020412114d160ce20412288d160ce204e2902262ac62844790c90880c284e320a1234400030080080c0201700c0006),
(0x820a81450860449c14c2b03619ef5ba0000000,0x29c4d28da6828b5f33e489d5fb42288d9327e2cb17b245ab2a62b9e340f1b0b4826a0c161081b18330682a9180004080c87040098e47c6432840218e18be45182033c8291d851800b00c010e0b02be8e0e40007),
(0x824681450860449c14c2b03619eb9ba0000000,0x136af5831cfa7e8b5f33e489d5fb42288d4f389e6e37a45a4eb15939522a26ab16131a9583c6c77169e0ac6a2c06c604c440000406180873062f91441803221451798e100cf2064741464a1cc6c8cb7894104cf202474946002f052c0412bc6e144390e00008),
(0x2c101150846449c14c2b0361b83eea0000000,0x1389cce8c2639fd01169c572fda08d714124ce37a4164e8f832c9caf68c4a545088ca8c1e52091e10415171a8302f0d8c0900002018100a06038622482079e2628a1190e68c850008208e462be203800cc0d83a3cad0080e2b00007),
(0x824a81450860449c14c2b03619eb5ba0000000,0x136af5831cfa7e8b5f33e489d5fb4228e279c99c6f48b2c5caf648a89aaf762b9e352b1b1dc827835060b0840d8c1980403020400c8851c5e63820111e71aca6904021cc18be4518401c885345e13a4862dc903626524962dc80b606504029e4123e261800b41c412bcb01b8510e438a380009),
(0x828581450860449c14c2b03619e7aba0000000,0x2629d950c87e41d30183800a26d5eb0639f4fd169c5f33d7ed08a4951a9e713cdc6f48b49d62b272a45ab2a51b15cf1a1b1dc24822b1a8b01b180cc9800010100c08184863822f914418452214f1780c0806479c4b29a49212d62c517014100ef2064649469250d62c507014013006104b01b8510e4382bc0008)]

private def rows18_20 : Rows := [
(0x828681450860449c14c2b03619e79ba0000000,0x26d5eb0639f4fd16be67c913abf684511a9e713cdc6f48b49d62e57b245aaf79528d8ae78d03c6c771ba08d4182c06c6048660100c08180863862f9144180322145179cc100cf206474146921914a8cd0396104ef20246494692570428ee0b580030062c0411b8510e4382bc0008),
(0x828a81450860449c14c2b03619e75ba0000000,0x26d5eb0639f22d7ccf922757ed08a235c4f39327dc6f48b2c5caf648b5654a362c681e41411a830580d8c1983415000040403020400c8851c5e73040218e18be4518401c8853c5e1304029a4123e271800b810412c06e144390e0afa380009),
(0x82c281450860449c14c2b03619e3dba0000000,0x9b57ac18e7d3f45af99f244eafda11446b89e72671bd22d2758b95ec91513dd46e78d03cee2d3c208d4182c0c090cc000100c08100833862f914c188868942e3824188878942d302410065306478bc828871301b271c892570428ee0b5810064784a78c8c002e07104af2c0390e28e0040008),
(0x2c101250846449c14c2b0361b83eda0000000,0x89a7654312f8385504fe006271399d184c73e9fd0138ad5f2b97ed08a4951ae279c124ce37a4162cc269c1a2f28482c945088ca8c1e66091e10415350bcb01b181204a28010100c080603861218a281e510061208e6896500061218a2848f1006121ca2848d1008101972140676004e014ad0080e2b00005),
(0x182c801150846449c14c2b0361b837ea0000000,0xab984cb465f33d5cbf684511ae279c113ee37a23d8506593da30d57ba8c1e523c054d4181796036302d0f468f00000808060402881044c25c98728c3388a1491f000c3390a1489f00081044e2649662881044625c98728c3384824960f00c3394824860f02200914b2a05260402482389d0532202050b128b260c3384828164f00c3388a1792500000b830070646f03),
(0x1825801250846449c14c2b0361b8a7da0000000,0x152f086ca025f070aa268031c54bc21b28097c1c2a89a80c33530eca86421f58d1026a019c54c3b2a19087d634409a0063356abdccc33e45ab57cae5fb42288d713ce08e37a28184d3482c9caa26ab15cf099583c6c6620950f015171a8302f2c0c0b47b1e8d114c7748000c08050304a2820c41798102a4e38872281f16902310321898f800e30c2281c0f292420c2281c0f29a420c22818af024e3849200a1158ca080b220e27508c8258e23d4392cc080f218966890a100b219227404c7a58e2410392cc8802a1156861e4204c3902053b0404390e0657e02),
(0x182c801250846449c14c2b0361b837da0000000,0xa9876543210fac68813601b82ac6131cfa8c8b56ab97ed08a235c4f38227dc6f46134e0d179424164a26abdd46c57383ccc413c2082a6a0c0bcb01b181687a34320000406050301c28204113097261ca30c4f09130700e204111897261ca9040452c501c58310321898f800e20c2281c0f29a430c2281c0f2a4830c2281caf02482041138992598a080872896694462003138992598a200313097261ca200311897261ca20cc138a0593c020cc2385e5940030c2281c0f2c880136101be9001c1904),
(0x1e0030134085844e417028c319a6ffcb0000000,0xa356ab986bc0146abd608f6134d20b273948cc38219a8723a0f0100c0806070c104083749e538c101ca27ca0418c101ca2849e3202020de7140b23062218a161e32002031ca27ca041862214c089e4c082030ce48164f10c009ca27c604182031dcf1347280201920713ca6918b4115178e49118b4114278d32882020de62c052396a62212136234800703c3a01),
(0x1e2030134085844e417028c319a6fccb0000000,0x51ab55cc33eaf005388d57b4560d247b0964d57bc2232c51b1485a38219a872841d1ee960202020c104083749e53820192072bc5230c101ca27ca0418c101ca2849e3202020de7140b2302031ca27ca0419e00992e3b08d802030ce48164f1020310e37965012496b96a0303040008c28f50e8306108605),
(0x820981c4086044e417028c3199ef63b0000000,0x14e26946d33e9fa71c0f189b85e5038a23581264fac584f648ca92477209a88858230c598271fc8c000202018140c0707c4428104863822f914608043910d079ca0806430a4783ca0806478a072c8c080cf209c7914608064788b281cc1802438a122bcc002d07a440002),
(0x82c881c4086044e417028c3199e373b0000000,0x9b57ac18e8201703c605139223580d14fb05a4b1612c922a2490d8ee81209e0ac6a2216074461980820111e32ca26382020ca281e513020208a389e50302021e05134c39062218e093d85086221cc093d650820114c391e2f22484b1ab345c75020191e281cb23249431ab341c7502033c8271e451800902e920040003),
(0x24501700846449c14c2b0361b8ba8f0000000,0x271399d184c73e9fa715abe67c4d5cbf684513cf38238de9058b23d8506942c922f78439e352b331dc6e780a9a85e840d8c090280000808060603861380a481a5110623902079a5028203906259a502862012470bcb03020940a261d46186201e440be053061390408c8b03000d01c580080003),
(0x24901450846449c14c2b0361b8b6ba0000000,0x9c4e6746131cf916ad5f2b97ed08a4951ae2824993f058b309a717942c9caf68c4a54509079dc24413c0545c6a0c161081b18094000202018100e204a338a069440204a238e269400208e3285e694402844389c10348890186585074a88204a79020688c4003406030030dc0004),
(0x24a01450846449c14c2b0361b8b5ba0000000,0x1389cce8c2639f22d5abe67a757ed046b89e7049327dc6f482b0a0d17942c9caf648a89ef0873cac1e7716904f01535060b0840d8c04a2b0000808080603883384c28164f0082380c38964f088238ca079a5108800c845345833800dc10200080800c070040007),
(0x2c40170085844e417028c319a63b8f0000000,0x4e2733a3098e7d4000b81e30289c913caf8aac182d28b23e0d28482c9ec918428ccc771ba08706a1c9106225010100c080603820112471bcb030623902059a502800b40b4332cae0040005),
(0x2850164085844e417028c319a67a9b0000000,0x1350ce8a247bd84340b1c0094e2733a3098e7d3f4e382051370bca071446a7960c16945a4ec269c1a2e90594a52308518d8ee121ba08706a1c960744618894502b000080c080603861214e089a501020218e379650108309cc584811108008a07348af182019607134c4902021cc2849e32804d41a932200003),
(0x28501450846449c14c2b0361b87aba0000000,0x2a61d9504cbeb1a2015b80189c4e6746131cfa7e8b56af99eae5fb4229254f38a08e37a4162d276134e2f2859245ab089528d8b1a078d824820a9a8302f2c06c6048128a0560203020180e184873160294401848639622940020cc2285e7944020412194f1588c184853021289c418485382328184204c3902272b040138070080e0300004),
(0x28601450846449c14c2b0361b879ba0000000,0x54c3b2a0997d634402bf0031389cce8c2639f4fd16ad67c913aae5fc511a9e79c11c6f482b09a706942c9caf68c4a522f78428c6c7716a082a2e350605e580d8c09025140ac000203020180e20ca130207944420ca038626940420cc2281e7944220032194f1588c3025108d04608a3865000d24588a200c3906272b0401390703002038370040006),
(0x1a28c01700846449c14c2b0361b8738f0000000,0x2ad573098c0205a32b57ccf89a79e68f69c1920e57b245ab0862998ee826c0b85e303dbf4c027808080c08060383825140ac62012072bcc14862011270bcb03020148a41c607302092cc48454360e21c0a07a92408202c8438c14438202c8e28c14418e313ca4849203020215913c84b3062380c48164f08623902079a502800b02c01a501703),
(0x28901450846449c14c2b0361b876ba0000000,0x1389cce8c2639f51538ad572fda11492a35e7049327dc7058b309a70659395ed1848c201e77091050415171a8302f2c06c6025140ac040403020180e204a330a079440204a238e269400208c3285e7944020412114f158cc20412288f158cc2041228cd0608e2844490cd0880e2848330a123c400035080300002),
(0x2c201450846449c14c2b0361b83dba0000000,0x8a97654213f9422b052e006271399d184c73e9fa2d5a9d5fb411ae279c124ce37a4164ec269c1a2f2859395ed1848bde10a3078d8ee78410b8d4182c06c604812800040403020180e20ca110207944c1888039a2593c218886281e794423865010d64480a188068942e39241888539a3203c220412194d0608e204e3902062ac40136080080002),
(0x2e001450846449c14c2b0361b81fba0000000,0x454aa3b109fd634402870031389cce8c2639f4fd16ad922b97ed092a35c4f39338de90593b09a7068bac9ed1848a8a10a3078d8ee68410545c6a179603630240945600010100c081848510207944c8803262c481914188049182f894e18485102123c4c01350417a950ec0004),
(0x1a2830164085844e417028c319a67c9b0000000,0x1573098e7c01a3271e28d57b0160c169309a7068ba4164e548b55eec51b198ee826c0e0863922161083a23169fb016324d6c02020388100de7148a681e009dc9220d0682019a042bc52382019a0413ca7902081dc91bc8a6a0009dc92286f682019a0413cac3920091cf3b04d80201912713ca68081015e71c850306221cc558651002019607134c4920101dc92486f69e101dc9248d06862218e164a202862215913c80b3000bc40f301),
(0x1829801450846449c14c2b0361b867ba0000000,0x156abdccc2639f2f99eae684511ae279c11c6f450309651848bde10a362b9c1e770a9a8302f2c06c605a1e8d19cfa010100c08050301c22128a0813c802819632883388a1499f000833bc02821213083398a1489f000e323c02821213081028e3641662883394c24860f02423150e2342f88a1048838c1423881048e3641662820248455c58732400ae2a220e560c2048648bd0138c2048838bd0138c2048e38bd0122200b046521659083384c28164f0083388a179a500000cc4807064b1a580105)]

private def rows18_21 : Rows := [
(0x1821c01e00846449c14c2b0361b8e31f0000000,0xab55cc263008168cad5f33e269e713cd84d348395ec918424a1266409505c2f181f84ef063b600406040301c190e0a020148a61c60438821bca68212038800c0a25a58718821c0a07a92608800c0e26256618800c0c25a58718202186261e502820240a25c98718202c8438c146202021c6259a50288313ca68492038620924603e053a512a8c0431a708202c882899471862200e68164f08622182079e50286221c2079a502800a8440101),
(0x1821301c4085844e417028c319a6ec3b0000000,0x6131d0003464e381e28d6034560c16945984d35946122921b1dca838350e488581d118b47e273c0040403020180e2041030d32788a0808f11a0848ce2002f11a0848ce0808628d277c04800254b48a1bdc080853992383c408066490af140e080678144d31240808f29a1248ce2041010df2498a0809010df2498a18885648f102cc188855c8d1030e0808628de794040808f11a1248ce8886c3994859640808628df23c040808728de69404002912a469302),
(0x1e00301c4085844e417028c319a6ff3b0000000,0x54c3b2a19087d634409bc05a051ab55cc33f00a355eb06134e0d1772bdd24e71b1dc704322118ec1e02018180e20472018af808e1808228567640c2040728df234042040539a121bc40808628de794040808539a121bc4080668104f39582002628df13c0462d24509e3822262d24545e282060808728de69404188e4081668c8a188c4081878c8a0808539a0393c4011d0e0e8f7a4cf604),
(0x1e20301c4085844e417028c319a6fc3b0000000,0x51ab55cc33e00a711aaf58305a5166134e0d1759395ec91842486c77408b4706a22160754b01018811c8062be0238202486279e062820218a379e50102019e05134c4908101ca37c8d012000952d2286f7081014e68486f1020214e68486f10208152d2486f70008c26910e88a226930c0f607),
(0x10211010c084e443c11c2e03c1b0eef30000000,0xa6d389e519ecfa7e9c572fda11492a351ca059395ed1894b55ef088cca98ae7848d880122a0e030840d9ec68741a9d8502b01028180e0b064a1118e08c24320a1018e2846441800c8080103d8617d8522c2502c0009),
(0x10213010c084e443c11c2e03c1b0ecf30000000,0x14d27d60cb3d9f005388d60239c70550391eb0659395ed1894b55ef088cca98ae784cac6c40169502a3817a1060743f9d8100a06038a43404071e4308202c84381d4430c511c808c24308c31122703c2590a3112260382790a311227034269020118e494183282011cc4941632820114e49414330202484381d2530202484381d262a4952dc803c2c6800bc30011080003),
(0x10231010c084e443c11c2e03c1b0cef30000000,0x14d27d60cb3d9f2715abe67ab97ed08a2351cf482a81c8f58328564e56abde112a62cac6c4009150d0151c0605e840d8c0687f1a800040a0b064202c06451e4230c111ca08c24320c1048432460538c31122703ca190a4198e0941c208a419cc0941a20820118e494183282011cc4941632820114e49414330802c04191d2331a9729f22ae044000cc2c0001),
(0x10261010c084e443c11c2e03c1b09ef30000000,0x29a4fac1967b3e4e2b57ccf572fda11446a39c6f482b91eb068bca142b272a89ab0862cac6c40091a0f0151c0605e840d8c068621a800040a0b064202c06451e4230203484381d85208111cc08c2432881048432c606388311a2703ca190a4198e0941c2088311627034c19020118e494183282011cc4941632820114e49414330a03404191d2322495358b2bdc04000d0300001),
(0x211010b084e443c11c2e03c1b0eef40000000,0x26a519c98e7b3e9fa717ccf462b97ed092abd80d18ac991ce382a820d1759395ed1894b55ef088cb15cf090790024540a8e0d4184206cf63502028180e104b120d47900c2888638651800600360200409084f8234432308b03c2502c000c),
(0x213010b084e443c11c2e03c1b0ecf40000000,0x1399d18ccb3d9f4fc028b4e2b57ccf57b01a31593239c705503920cb272bda31296abde111995315cf09161005a540a8e0d418420c0f62815808080a06038a2310e38065100a230ce48865000a2048660c5443800dc0c7014c213e08d10c8c22c0103c2502c000d),
(0x214010f084e443c11c2e03c1b0ebf00000000,0x9a9468141a1004ce8b56af99f244f301a28e93a822eb26ab146c372a0e0d439420e8f63501018140c0807121507908c3148718251808230c8728251788228c8638251708228c873025168820804638e51610a0804730e51590a0804538e51510c0804339651410c00240910c0002),
(0x215010b084e443c11c2e03c1b0eaf40000000,0x9cce8c6659ecfa7e8b4e2b57ccf462b97ed092a7980d18aa39c6f482a81c8f583395ed1894bde111995426352b0790024372a0545c6a0c0bd081b181ec502b00008080a06038c5388618125100c53848288e5002400898a1a4885800f80c8d10c8c1c01a14d8617d85084423e00103c0b0940011),
(0x213010f084e443c11c2e03c1b0ecf00000000,0x274659ecfa7e0133a2d38ad5f33d1aaf60345c6f482c9d40e47ac1a2ee57b46252f78446654e784c6a562c1b0b4a82e350bd08303d8fc040403028180e735f01c5252224080522150750cc0805220d6641ca0805220d87418a290d2101c780c2080525a0c9231408052620e922d408052620a922960805262869221600360900697234432304261c0008),
(0x217010f084e443c11c2e03c1b0e8f00000000,0x4f27b3e9f804066745a715abe67b8de90593b91eb068bb95ed1894bde11199539e3436200dca838350e5083a3d811cd7c4904146991cd7c0714948891cd8448f50ca990009316a4a04104201488359907282014864599272820148e3615062020148c3595072000a4200161c0003),
(0x219010b084e443c11c2e03c1b0e6f40000000,0x1399d18ccb3d9f4fd38be67a315cbf684955ec068c564c8e4fc1540e48345d64e57b46252d57bc2232c573c241e2c09104a8151c1a830840d9ec502b01010100a06038a2310e180e5100a20c486542403800ec08011c009234432308b03c2502c000b),
(0x21c010f084e443c11c2e03c1b0e3f00000000,0x274659ecfa7e0133a2d5abe67c911a9e603453f0550391eb067b46252d57bc22331a160d86e412a054706a0c0e5081b1d1ec540202018100a06039485c44c6864900202c86451e223020128c54456392441b8e64c1a27a441b4c54c1e272441b8e54c1e269485c980689310820148e3615062000d020430069761c0005),
(0x102e0010c084e443c11c2e03c1b01ff30000000,0x13ccb4000d195abe67c4e488d47415c8f58328610a31b100d078410b8702f1c8e8b8341500820144c3549652020110e58c24330c419ca0941e208a4198e0941c208a419cc0941a208201188361e51282011c8359a5128201148351e5130202c06451e423020192451422732496adca3b1e54000842c0001),
(0x21c010b084e443c11c2e03c1b0e3f40000000,0x2733a31cf67d3f00a2d5abe67c913d154727dc6f482a81c8f5832c9caf68c4a5aaf78446654c573c26352b161006e412a0b8d42f420c0f62815808100a06038c5388208125118c53808288e5008203484389d8520202c8438994720202c84389d46224852dc903c2c6800e01870068530048b03c2502c0009),
(0x21b010f084e443c11c2e03c1b0e4f00000000,0x13b9e4f67d3f00a2d38ad5f33d1aaf603464c8e71bd20aa08345dcaf68c4a5ef088cca9cf098d4ac583616904a82e1c1a85e39420c0747b5a9891220194407360f5448849643148284871038e5a189129e19440080522150750cc08043520c923240807239106488a0807231107488a003108024011080004),
(0x22c010f084e443c11c2e03c1b0d3f00000000,0x274659dcfa7e0145ab57ccf4f2bd809f7a415c8f58345d42b28c355ef088cca9cf098d03c6c37209a05c380c0e508303d970540202018140e890c773c0d0ca00805219147414c080522150750cc725aa7a0ac80e46a5ca7a0ab80e452172601a24c420805220d6641ca0805238d85418800320800442a5d870240006),
(0x229010b084e443c11c2e03c1b0d6f40000000,0x9cce8c6659ecfa809c56af918ae5fb424aaf603464c8e4fb91eb068bca143186abde11199539e120f1604882680a8b870184206cf65c14000040404028180e208c5386039440208c13962394001040c3995159645a912605a24c400038042340910c8c0041a02c0008),
(0x22c010b084e443c11c2e03c1b0d3f40000000,0x9cce8c6659f4fc028b56af99f244f2be2a8e4fbd1c8f583285ecd57bc22332a73c26352b161006e41340b85e840d9ecb82815808100a06038c4388208165118c4380a288e500820348438958720203c84389566216a44980689310800c816980041a02c0005),
(0x22b010f084e443c11c2e03c1b0d4f00000000,0x9dcf67d3f00a2d38ad5f33d1aaf603453ef482b91eb068bca142f68c355ef088cb15cf098d4ac5836200b4822e1c1a85e39420c0f65c310e57c04e0464735e88446a4924310e383c4e0464521698b00e08a452172601a28a42080525a0c93b140805219147414c4a14b7480f0b1a0807239106488a0807231107488a0804828d6951e400300b0044261c0004),
(0x231010b084e443c11c2e03c1b0cef40000000,0x9cce8c73d9f4fd169c56af99e8c572fda0af603451ce37a281c8f58ba85caf67bc22332a73c26352b078b02454340545c380c0bd081b181ec500001010100a06038c2390618165100c2384a488e500000e8088d06853024423e29910c8c0042502c000d)]

private def rows18_22 : Rows := [
(0x261010b084e443c11c2e03c1b09ef40000000,0x2733a31cf67d3f45a715acf462b97ed057b01a28e7a391eb068ba85ed185139e131a9583c5812341e02a380c0bd081b18170500001010100a06038823946181a510082384c588e50008309a2703ca2908309627034c2904138e408988b2800d0147014c09a64430041a02c0009),
(0x205011c0866449c14c2b036198fae30000000,0x9a94672639ecfa7e9c572fda11492a353d044738de90547ac584d3942c9caf68c4a5aaf7844658ae784c686c40090dc2a6a0c210367b1a8080c0a06038812c44351e4030a1182261409238202c86251e0430202486251d6530202486261d462800d814010329b0a00504e9a00c2c0ac000b),
(0x2070113087844e417028c31986f8ec0000000,0x4e6746332cf67d3f00a2d38e078c093caf6034560c16945a4e8f58b09a6b272bda31296abde111995315cf098d4ac5852168dc7043350e488841d118f628158080c0a06038a311a502440a38a321a511400a38203486271de52062248a0599870862248e0615460862248c0595470800f418f5070446017f2180007),
(0x225011c0866449c14c2b036198dae30000000,0x1399d18ccb3e9fa715abe67c4d5cbf684524a8d4f3ce088e7a4164e8f58b09a6a172bda30f7844a9cf098d4ac6c52090dcd0152b0605e840d8c0f6280000808060603a000956a324ec9020248a2599471a42195ed224087000ec0e780329a0042c0ac0007),
(0x10234010b084e443c11c2e03c1b0cbf40000000,0xac18e7a0145ab57ccf4f2bd80d1473d20aa0723d60ca159395ecd57bc2254c573c26562c200dca868170e0d42f1c8c0747f4042c0406810ae3992f68a430cf2005e5890440022628692456490657b410121c5a982882084c82735e440e4584527350f2a6301a8830ce4081e5944408046530f11ae40804752cd11b24080721122641ca0807211227418a0824a8a04c28d6290438180e09e42904381c0d09a4814826a4ca3ba4003010a60013e4420940b06),
(0x214010f0866449c14c2b036198ebf00000000,0x13528cf681410099d16ad5f33e489e8223a4ea08bac9aac51b0dca85635161085a3d8d4040605030201c48541e42302019225128e690c521c609460208c311ca0945e408a3118e0945c408a311cc0945a40820218e394582282021cc3945622820214e394542302010ce59450430008c280001),
(0x215010f0866449c14c2b036198eaf00000000,0x13a32cf67d3f33a715abe67a317ed046a79c4f382239c6f482a8162c269b95ed1894b55ef088cb9e131a9583c58122a0545c6a0c0bd081b181ec6a0001018100a060396a64111235219061048a6145043861048e5145043061048c51450438c53906180a5102400910a3244c5a400918a124e85a400918a124a85a400918a124685800ec240c004280141300c2b0b00009),
(0x270011c0866449c14c2b0361988fe30000000,0x1399d18ccb3d9f0040aad5f33e272446bce092647a8162d350bda30a273c26352b20148a8683c0b8ac182c210605a140ac040606038203946281a512020388c5892501820248a25994719cd920624c5457800bc102c030010ac0005),
(0x10264010b084e443c11c2e03c1b09bf40000000,0x15732cf67c0145ab57ccf4f2bd80d14738de905723d60d1750bd9450873c26352b161006e683c0b8702f420c07462323a214e901020140c910ed3162e7860910e66bc2e1460910e57b42e14609106773430145e20ce6081e5944420ce5081a694440804752cd11b2488c927b40809dc0824c8a04b30d40824a8a04c28d682545609a672e400310b0041a02c0004),
(0x21c010f0866449c14c2b036198e3f00000000,0x13a32cee7b3e9f8040a8b56af99f2446a79c4f38228162c269b95ed187bc2232e784c68583620950ac6a2c210b47b150080c0a0603820228c55c5879020148a61c5043820148e51c5043020148c51c50439e9435921406e59c9435921406f51a9439721406f50209218a144645800bc20f90040c00c2b0b00007),
(0x217010f087844e417028c31986e8f00000000,0x2a61d950c843eb1a204e0e3039dcf67d3f00a2d38e078c091a9e57b01a28e58305a4a058b09a6b272bda31296abde111995315cf098d4ac5836200b46e541c10cac6a1c910b0841d118b47b01040261f110956a6411123523923069dc5599ea91e84b5920442e59c84b5920442f51a84b9720442f51885263213d6372421910a324ec5a421910a324ac59286b9720302f5020148a441d233020148e4419232820148c441d232804f830012201c6017f2180007),
(0x102e0010b084e443c11c2e03c1b01ff40000000,0x639f8068c8b56af99eaf603464ce37a415c8f5834a142e57b289ef0873c245840341e1042e1c0bc7284180e8b83e1f80a210098a1c88858c511c608264408c410e0703c2590a410e060382790a410e07034269020144c3549652020144a35c947220969dc5599ea90201148351e51324852dc903c2c6800ac28430040003),
(0x225010f0866449c14c2b036198daf00000000,0x274659dcf67d3f45a715acf462b97ed046a79e7044738de90558b09a71794285caf66abde111962b9e131a9583c5836090dcd01517158302f4206cf63500008080604028180e8902752cd01b24204d22898788061841221851414e080922896651c6310e518602944090865434c903dc90865434e903dc6a5c88284b79640809218987518a908657b4090a1c003e0a0069aa6c2c0ac0006),
(0x227010f0866449c14c2b036198d8f00000000,0x4ee793e9f805169c56af99e8d713ce088e7a4164eb16134e50a159395ed186abde112a62b9e131a958b06c40168dcd02e2b1a85e58420c0b47b6a5cf5404b41645a9888440d0924398658c85003c87a1a98c84c70d630c447c8b1038e721a98c84c78d46212a7c8110adc91167602068a82080855a8c91324080454488a30d200330a0300100c0004),
(0x227010f087844e417028c31986d8f00000000,0x2773c9f4fc029c703c6048d57b01a28e58305a52758b09a72850b95ed186abde11198d4ac5836200b46e681c10cac6a1c910b0841d118b47b6a5cf5400b09645a911131a49246310658c850030e7a12d648110b96080d210dc77948080a64b8ef136420c46530f102e408246189e53a08080454488d30d20805238d26414800320a0040002),
(0x234010f0866449c14c2b036198cbf00000000,0x274659dcfa7e0145ab57ccf922353ce279a39c6f482a81631750b95aaf784466551a958b06c372a1a05c562c210b47b1500808060402820230e6545659020188e64165121a973d5012d0592421950d3248f71498358b2a1c49000c014f90040ca6c0005),
(0x235010f0866449c14c2b036198caf00000000,0x4ee793e9fa2d38ad5f33d18ae5fb424a8d713ce088e71bd20b2750309a71750ac9caf68c355ef0895315cf098d4ac1e2c1b10024372a1a02a2e2b1a8302f2c21036302d1eda973d5012d05916a641112352190c33c8017962221e86a632131c358c3105f22c40e39c86a632131e351885263203d6172400910a324ec58202484351d6530800956a3244c90802c8e2519211800f42c0c0042000c0005),
(0x122b0010b084e443c11c2e03c1b04ff40000000,0xc6659ecfc028b56af99eaf603462a8e71c1540f58328564f67bc2232a3848b0a868413605c38350bc72301d3f61c3e4980808080503841044a35c94730e5240624c9a03041044e3549653041044835496530c438ca27865000a430ce270650020591dc9110ca69800890a324915a210090a3486c5820118e48a58328201458a3207258201c84489d0628201c482931053020114c351e512000c0388c01),
(0x23c010f0866449c14c2b036198c3f00000000,0x9dcf27d3f0081516ad5f33e489e713ce08a058b09a71750b95ed186abde111962b9e132b161008254340b8ac6a1796108302d1eda973d5012c6591e84b5921446e58622992e3bc0d90202194c3c44b902021d4b3444c91485b1b2038314820348a261e2418203c88289566182091862890e82800b824f90042c0ac0005),
(0x102640113087844e417028c319869bec0000000,0x18ccb4000a2dc0f1812795ec068ac182d247ac584d350ac944d562c26352b161486e683c0e08656350e48858420e88c5a3d938a0c7010100c0888407734921a1e3841110db279481888c3995059641888a3959059a40824e8a0af311a0809228a2641c60809230a2541c68086a3156961e4915c6524020b601889238185518200330a3d4010700004),
(0x102e0011c0866449c14c2b0361981fe30000000,0xab9967c0102ab57ccf89c911ae279c111ec269a85caf6513de10a373c248052341e1042e2b0bcb08418168f627152d404065a9849013144020805229870890e0805239470890c0805231470890e08067890ab30a40808518947944c8901262848185618a4f8a0ce391a18a4e8a0af311a18a4d8a0af391c825a7715667aa4002c0b0ec010300004),
(0x10623011c0866449c14c2b036198dce30000000,0xab9967c0102a717ccf46bce088f58b95ecd57bc658ae78d100a46885ba85e580d968fccc3fb39260203064381630c447c4b2038e2841021932508e080b011952490e804055a4d23b14080b01194f490e480265b0af12a04802762caf12a02841011952490e1888589c0d09a41889101a4f404e00280aa74602ca9ca682c0042b08),
(0x22a8010f084e443c11c2e03c1b057f00000000,0x659ed78020333a2d5abe67a7de9057ac1a2f2850c61ef088ca8c6c4134208706a1ca10747b32010100c104112911250cc910ce3962d78a01041119152414c910ce38e2d809e910cf28e2d809c104115a0d223140804638e29610a0804490e27320a0025080240102),
(0x264010f087844e417028c319869bf00000000,0x274659dcfa7e0145b81e302922353cc068a3960c1692c584d350bda30a27bb9e131a958b06c683c0e086392221074462d0a80808050302038db13204f902021627134c39209731aa32de591c9831aa321e5916a6110284a2918833882059a51282019242898e82800c01c013d40003)]

private def rows18_23 : Rows := [
(0x6038010f084e443c11c2e03c1b0fff00000000,0x65a1004066745ab57ccf4741a2eb28c3de32e78d0d87039424363c3a3dc3a3e6091810180e1040c3991250e2080515a0c93b14104115a0d23b1408046391858ac60805119147414c5a191105ea4c801040628e3261c81040728e325988002108a780902),
(0x6238010f084e443c11c2e03c1b0c7f00000000,0x1967b5e0080ccf4645ab57ccf4727e0b0659461ef088cc2634362a1a18e38350e5090d8f0e8f70e8fc48080c1040c3991250e25a9914020292425a191501e2924208046391858ac608047311658b061040628e3261c820ca6081c792440025162d48104120ca74b4cf03a40804690d858a0800270adfa9e02),
(0x20d012b084e443c11c2e03c1b0f2d40000000,0x13a32cfa7e674e2b57ccf572fda09e57b01a29f7a415c8f58345e509072bda52f784465cf098d03c58121b9042a2e1c0605e840d9ecb83500008080604028180e310e57c44e042490022428c91b1690022628693a160039030042108a9f1c58617d8503c000a),
(0x211012b084e443c11c2e03c1b0eed40000000,0x4d4a340a099d169c572fda12557b01a3264738de8a083241caf694c658b09078b024540a861081b3d8d47e0202018140c104b120d47900c3082489c1028e43088728651800630c8728651780428c8638651700428c873065168041040638e51610a1040730e51590a1840538a51410c002b090880002),
(0x229012c084e443c11c2e03c1b0d6d30000000,0x1399d18ccb3d9f4fd38ad5f33d5cbf684511aaf602393ee3723d60d1794241cad57bc22332a73c246c403304882680a8b870184206cf65c00008080604028180e204c038a059446204c23822594060804c3995059645aa490811068980039040245f614010680b0940008),
(0x213012b084e443c11c2e03c1b0ecd40000000,0x13a32cee7d3f00a2d38ad67abd80d18ab8de90593a81eb068ba41caf694bde111973c26352b161005a54170bd08303d8fc040403028180e88ca7434cf13a43086489c100964082424288c3256082424288c3a564a14b7480f0b1a003105088012342103e9f1c40008),
(0x231012c084e443c11c2e03c1b0ced30000000,0x2733a31cfa7e9c56af99eae5fb42288d57b01a28e71bd140e47aa4142e57b3de111995426352b1b100cc54340545c380c0bd081b181ec000202018100a06038c1380628165120c138880896501800e0080906853108f8a805f0042502c000b),
(0x215012b084e443c11c2e03c1b0ead40000000,0x274659dcfa7e9c56af99e8c572fda09e57b01a2e37a4164ea07ac1a2e9072bda52f784465cf098d03c58121b9502a2e1c0605e840d8c0f63500008080604028180e88cae3990f68649254b7400f131a90022428c9231690022428e922d8003a0400422a7c716185f6142103c000a),
(0x249012c084e443c11c2e03c1b0b6d30000000,0x4e674639f4fd38ad5f33d5cbf684951aaf604991c9f71bd1c8f5834a120e5513de111973c2656403304882780a8b8701817a1036302e0ac040403020140e80026530e922e4080d228d8780886a1ca7a4ab88e4003703fd00914c0117c1a02c0008),
(0x24c012c084e443c11c2e03c1b0b3d30000000,0x9cce8c73d9f4fc02ad5f33e272446a793ee47ac1a2e9072ca545088cb9e1236201986e413c0b870394206c745c140ac040604028180e0808539a2394040804a3959159a400300250070a84090041a02c0008),
(0x254012c084e443c11c2e03c1b0abd30000000,0x9cce8c73d9f0055abe67c4e488d4f2bda28e7a41540f58ba41eca273c26352b1b1986e543c0b870181ca10603a140ac040604028180e080e428e069444080e33122594040804a3959159a4721aa7c8ac88d2003004068420240102c0006),
(0x205013c0866449c14c2b036198fac30000000,0x9a946773e9f99d38be89ab97ed092a7a088e71bd162c269ca120e57b4a6111984c686c121b8545c184206cf635280080c0805030812c44351e4030c101ca39460220c311ca1945e02081014e3945423083114e1945003000b814b3a88602c80005),
(0x219012b084e443c11c2e03c1b0e6d40000000,0x13a32cf67d3f33a2d38ad5f33d18ae5fb415ec068c993ef482a81eb068ba4164e57b4a5aaf7844658ae784c6a560f1610024412a0545c380c0bd081b3d8d4000202018100a0603a211156a320ec90c2292270406192441b8e64c1a07a432152d3200f72432152d3a00f7243215ed020297000fc18210048b03c2502c0007),
(0x207013c0866449c14c2b036198f8c30000000,0x4e8cb3b9f4fc029c56af99e8d4f38a088e71bd20b2747ac584d348395ed297bc2254e784cac6c52168dc5c5617a10607b280080c080603a232b8e643da4920952dd203c2c6820348a261e041820348828158718203c8828156618209120a130a95800c418010dc602c82c0ac0007),
(0x261012c084e443c11c2e03c1b09ed30000000,0x4e674639f4fd38ad5f33d5cbf684951aaf603464c8e71c15c8f5834a120a172a8a32e784cac8066091a0f015170605e840d8c0b800010100c080503a000994c3a48b9020348a361e02208311627034c19000d40ff414c09006a017c1a02c0009),
(0x305010f0866449c14c2b036198faf00000000,0x14e28cfa7e674e2f918bf684953ce279c111ce37a49d62c269c5d64e57b461aaf7844658ae7848b024370a8b830840d9ecc4741a940040604028180e0b0643e22204b110d47900c204d200a27614628cd2102277102290c7102038c8230c472865178082040538e51508c0039060998b629896200006),
(0x21c012b084e443c11c2e03c1b0e3d40000000,0x13a32cfa7e0133a2d5abe67c913cc068c553ee37a41540e48345d20b272bda52d57bc2232c573c26342c200dc8254170e072841d1ec540202018100a0603820299111306a90202c84389d0622432152d3204f72432152d3a04f7000dc1001084531c88b03c2502c0009),
(0x307010f0866449c14c2b036198f8f00000000,0x659f004ce9c56af99e9e713ce088e71bd20ab16134e2ee57b461ef088cb9e131a200b46e2e2b0bcb08418168c4743f941d2fa85bbc040403028180e3146494450038e5a984402128a422901219831508e28cd210227710231467202508844310672825088442906730250884490c4773431221e2906638250884490c466b831221e90c457b431221c30ce2291e1944028cc2391c1944028ce2311a1944000350ea6c0002),
(0x215013c0866449c14c2b036198eac30000000,0x274659dcfa7e674e2b57ccf89ab97ed08a2353c8e71bd20aa058b4d20e57b3de111973c2634362014824372a0545c560c21036303d8d4000202018100a0603a2329d0d33c2e90c118227140859020230e65416592400920b2a44a61a8715e254a291800e014010a0602c82c0ac0007),
(0x307010f087844e417028c31986f8f00000000,0x1967a0133a71c0f1812795ec068a3960c1692c584d359395ed186abde111962b9e131a200b46e3821958d43922161083a23168f6623a1fca0b663b61780202018100a06038a419a511400a3883130e65456590c5182270c05220c419ca0942211120095ed1408870a419cc0942211120099ae1408878a4198e094221112009dcd140887a4f69dc059a280a4e695e051a280a4d715e051e2808831194c3c40b908311d4b3440c90831156a3440c902093d28338e26820939282bcc26820935282bce27020148a441d233020148e4419232820148c441d232800f454f5005805fc8605),
(0x22c012b084e443c11c2e03c1b0d3d40000000,0x9d196773e9f804ce8b56af99f244f2bd809f71bd1c9068bca142b272c22332a84c6a562c200dc8268170e03039420c0f65c15008080604028180e890c773c0d0ca008072310b1408e90cad3112f409c90cae3912f409a0804a1956861e40034050042103e980240006),
(0x2c4012c084e443c11c2e03c1b03bd30000000,0x1399d18e7d3fa00055abe67c4e488d4f239c6f493b91eb06942414519518d8cc373c2082a38178e4363a2e0ac040604028180e0808628e0794440808339a2594040804c3995059646a1ca7c8ab88d220ca6081c79444002d05068530040004),
(0x22d012b084e443c11c2e03c1b0d2d40000000,0x4ee7d3f45ab57ccf462b97ed092abd80d18aa393ee37a415eb068bca120a159395ecd57bc22332a62b9e131a9583c5840330486e680a8b8706a0c0bc72840d8c0f65c5a9914c02d40a45a9904444d4864910c773c2d1460310e383c2e04644a14b7340f61644a14e5b0af682490022428c93b16003b07a8c010840f0884302c0008),
(0x2e0012c084e443c11c2e03c1b01fd30000000,0x2733a31cf67e0156af99f13922355ec068c991cf58345d20a172a8a111951c246c40331a0f082170e05e390d8e8b80202020180e0808618a07944a080516287024960804520d47944c002e03006a00240004)]

private def rows18_24 : Rows := [
(0x235013c0866449c14c2b036198cac30000000,0x9dcfa7ead5f33e26ae684524a8d713ce088e7a4164ea058b09a69050b95ecd57bc2254e784c686c402919824372a1a02a2e2b1a8302f2c21036302d1ed6a4c08c6864800c100e122444c39a84bcae58e4a10c3105f22c40e3800d812a42cc600042c0ac0007),
(0x231012b084e443c11c2e03c1b0ced40000000,0x9d196773d9f4fd169c56b3d5cbf684955ec068c564cf482a81eb0648285ecf784465cf098d4ac1e2c09150d015170e0302f4206cf635000080c088882752cd01b24308e41860594404a14b7340f6164003403006a30242202c0006),
(0x245013c0866449c14c2b036198bac30000000,0x4e8cb3e33a715abe572fda11492a353ce279a39c6f482ac5852848395eca284465cf098d4ac6c40290486e780a8b8ac1817a1036301a800040403020140e8848762cb01aa4204b2309478806188ae3990f692490026530e912e090866438e9035e080d22898781060037060042c2cc600ac0006),
(0x233012b084e443c11c2e03c1b0ccd40000000,0x13b9e4fa7e0145ab57ccf57b01a31593239e90593a81eb068ba4142b272bd9aaf78446654c573c26352b161985a54340b8706a178e508301d1eda9729f02ad0491a87262f2ad4390c3209f22c40e3928531ae03c2591285396c2bda091285358b2bdc0924259d8081a2a0800cc1ea40240103c221087102c0009),
(0x247013c0866449c14c2b036198b8c30000000,0x4ee793e00a715abe67c4d1ae279c111cf482c9d1eb16134e50907b4a544d57bc65cf098d4ac6c40330b46e7817158d42f420c0b47b080c74c08b13246a1cf2c53212866a1d113d522a4608086530e912e45222d62ca971246a1ca7a4ab88a4080d220a0549c6002f07004b20b00004),
(0x234012b084e443c11c2e03c1b0cbd40000000,0x9d196773e9f80516ad5f33e489e57b01a31571bd20aa07ac1942e57b3de111973c26342c330dca868170e072840d8e8f62a010100c080807211107894c080721122641ca6a5ca7c0ab4124721af5246c8964003004a90010840fa601a0242202c000a),
(0x254013c0866449c14c2b036198abc30000000,0x9d1967b3e0099d5abe67c4e488d4f3cd1ce37a41540b161241caf6513de10e78d4ac6c401b950f02e2b060b0842d0a8040403020140e080e55c4ca14240806689c502164080648944a31e490866438e9235e0030040046000cb30ac0006),
(0x235012b084e443c11c2e03c1b0cad40000000,0x4ee793e9fa2d5abe67a315cbf684953caf603462af482c9deb068bac9caf66abde111995315cf098d4ac1e2c2019824372a1a02a2e1c1a8302f1ca1036301d1eda9729f02ad0491a87262f2ad4390c3205f22c40e39285396c2bda091285358b2bdc092400890a324ec5800e41aa41caa3024010847003c2202c000b),
(0x255013c0866449c14c2b036198aac30000000,0x4ee793e4e2b57ccf89ab97ed08a235c5044738e0b27502c584d34839652a26abde32c573c26563620148cc121b950f01517158d41817a1036302d1edc97b5901290691a873cb14c84a18203484361e0429a87444f548a91820348a261e0418e190cc0890b011a87262a12de59080348a261d211880348e26152118622c820699072000d428602c8010b00005),
(0x25c013c0866449c14c2b036198a3c30000000,0x2773e00814ce6956af99f13922353ce279c1162d348395eca27bc218b1a95900a4413c0b8ac2f420c0b4020302020399702b05190203957132850906231d2f2b40e90622990e3a40d90203c8828162618202156a3444c9062291a83240e9062311c93a00f9000a022a2180b20040005),
(0x10251012c084e443c11c2e03c1b0aed30000000,0xc6659ea715abe67ab97ed092a355ec068a39c70550391eb06483d944d57bb9e131a958d8806609150f015170e0d418178e5081b180e8f6341a8080808050320431dcf03429922329dcd13c289103215ed044497124199ae1400879cd792238153241ee6910391a1148e3248a17c5a610e41c8c06c1e5082011d4b3406c90201194c3c06b92432b4c443e227041048e3645462a4433ca34b6007000e0340f0042517c0b05),
(0x102c1012c084e443c11c2e03c1b03ed30000000,0xac18e7b3f4e2b57ccf572fda11492a355ec068a39c6f482b91eb069424164a26abdd47091b100cc123c2082a2e1c0605e390d8c0745c1a0d4000405058321c735e440e05926288c857b428149c104121917151ca08046530f01ae40804752cd01b2420c468940e386420c478940d30641041220d7151ca8002752cc923243100381c4f28646a1ca7c8ab88d200380b0045f0680004),
(0x270013c0866449c14c2b0361988fc30000000,0x13a32cf67c010299d5abe67c4e488d713ce09265024142e57b28a10e784900a454341e05c562c210365a150080c0805038208ca0b13067502011a27240a390203c4a25ca041800ac0c01180b30ac0005),
(0x249012b084e443c11c2e03c1b0b6d40000000,0x4e8cb3b9ecfa7e8b4e2315cbf682bd80d18ac991c9f71b91eb068ba4164e57b28a111962b9e131a078b024413c0545c380c21036302e0d4000202018100c88445628e822e4104b230d4788087a5cc6a0cb80e4208e6286039440725e88306a69a40037051c401a84091c01a02c0008),
(0x10a83012c084e443c11c2e03c1b07cd30000000,0x2a61d950c843eb1a204e44231abdccc73d00a715acf46abd80d14738de905723d60d17482c9cad58446547091b100cc2d413e85c388686c747b38ae8c50a03020140e384101113258cc290439180e386220c459180e38623841019172488c20c459180e09e220ca66b82f04a208046530f01ae480407524d22316080ce10e0561c870c857b408326282567601a67a8220ca66b84f04a288cad3110f909c01300d0041a14c2504),
(0x24b012b084e443c11c2e03c1b0b4d40000000,0x2773c9f4fc028b4e2b57ccf57b01a3154fbd20af58345d20b272bda52a26abde111973c26562c201985a413c0b8706a178e508301d171c97b5901a90691a873d511ad2590e4116120342689a87452f2ad4390201194c3a46b91684a9f20442c68201c84441d25302019532128864000c02072024010884203c0007),
(0x22a4010f0866449c14c2b0361985bf00000000,0x15832cf67e0145ab57ccf46bce088e71bd20ab16134e2ea17b461ef088ca8e131a160d88037410b8ac6a1796108302d1ee1c50498281c102041128d7251cc5a98440211924290c46438f1235e90c46438f10b5e90c46438b1235e90c46438b10b5e6a5cf2c10712a4080711124c414c60024428c9145688404428d21b160808638a2960ca0808530d4794440806231107944a00310d0300102),
(0x24c012b084e443c11c2e03c1b0b3d40000000,0x274659dcfa7e0145ab57ccf9227980d18aa7de905723d60d1748395ed295142232c573c26352b161006e413c0b87039420e8b82a010100c08050302029d1112c6a902020e25120c791898396a321e29000d00c0108472a847003c1a02c0009),
(0x24d012b084e443c11c2e03c1b0b2d40000000,0x9dcf27d3f45ab57ccf462b97ed092a795ec068c55c6f482b91eb0694395ed2951355ef088cb9e132b078b08066090dc82780a8b8706a0c0bc72840d8c0745c725ed6406a41a46a1cf5446b4964290f2005a688c46a1d14bcab50e410026530e91ae45222d62ca970640038061c809004f8a7c2503c0008),
(0x622c010f0866449c14c2b036198d3f00000000,0x659dcf8020533a2d5abe67a353d0458b09a71759461aaf784315cf098d03c806863b605c56350bcb10d18168f70e4dc70040604028180e2040c39952596262d11501e49242188a6201c792422040628a3261c608087315638c8408086395838c840805221871414e0805239071414c0805231071414e188a74b4cf03a418a457a40e0a1a08086289878c860808690a2561c600310d3ecfa02),
(0x251012b084e443c11c2e03c1b0aed40000000,0x9d196773d9f22d38ad5f33d18ae5fb415ec068c991ce37a4164ea07241a2e9059395ed295142232c584c681e2c20048a8780a8b870184206c603500008080604028180e8844a1956861e43889208cd1800a910c773c0d1260910ce38d2d801e910cf28d2d801c9258f839045a8c184a2902263a08003c07088710042103c0006),
(0x253012b084e443c11c2e03c1b0acd40000000,0x13b9e4f802ad5f33d5ec068c564ce37a4164ea0723d60d1759395ed2951355ef088cb9e131a958b0806616950f02e1c1a85e39420c0747b825cc6c8cb79148a1aa7c8ac70d67a5cc6c8cb8110721aa7c8ac88d26a1ca7c8ab88d228c826c8d1038e08046530e91ae45a12a7c8110b1a0031081c8090042203c0006),
(0x255012b084e443c11c2e03c1b0aad40000000,0x2773c9f22d5abe67a315cbf92a7980d18ab8e0b27503d60d1748395ed2951355ef088cb9e132b078b08066090dca8780a8b8d4181ca1036301d1ee09609c65914f9228505a560d6e918982dcf1214691488b1ae0a56591488adcd0a58591488b58b2a5c190400994c3a46b9000d01c090041a03c0005),
(0x182d0012c084e443c11c2e03c1b02fd30000000,0x14c0b2a1d387c9d0609b00c6212e286cb505f182a6266030a98ccb3e00ab57ccf89a355ec04738de90550391ea9072bd9aaf751b9c6c40331e16c2e1c1a9d4fb178e508301d1ec4ef049808080806038e6240604c9e208e41c8c06c1e508c41c8e0741e50820144835c94728201148351e32320691dc90102c78833480171de51040094e48a54332432b4c48bd0172432b8e48bd016820118a361e51202011ca359a5120201156a3486c88a21c480929060a432b4c443e2272432b8e443e226808c4400901)]

private def rows18_25 : Rows := [
(0x261012b084e443c11c2e03c1b09ed40000000,0x4e8cb3b9ecfa7e8b4e2b59eae5fb424aaf603462b2671bd20b27723d60d179424142f6513de111973c26352b078b024683c0545c380c0bd081b181706a00010100c080603a229060b1b087508239861816510000f40871006a30242202c0007),
(0xe10c010f0866449c14c2b036198fff00000000,0x519ecfa7e010299d16ad5f33ded1884465cf1a17158d42f2c210605a3d8d804080503020228c55c9878881028c55c9878820214c351e321020214e351a3210202446259947288138a209186b288130a2091c6c288128a2091c6a30202156a3244c88800956a3244c882021d4b3244c888009d4b3244c88202194c3a44b88800994c3a44b88203906259a3228203106261e3228202906251e3230202146251e3230007c4aa50300103),
(0x264012b084e443c11c2e03c1b09bd40000000,0x4e8cb3b9f4fc02ad5f33e489e603462ae37a4164ee47ac1a2f2848285caf65142232e784c6858661b9a0f02e1c06072840d8e8b82a010100c080603a23249ed0202772096396a335e291c86bd491b2259000d40c0122c2103c250242202c0009),
(0xe30c010f0866449c14c2b036198f3f00000000,0x1467b3e9f8040a6745ab57ccf4f2c584d372bda30f784465cf098d0b0822e2b1a85e58420c0b47b3152c040604028180e2040638a32614608085389468ac62040530a3251c608085309478b062040538a3251860808a3157261e20808538d468c840808638a3261460808530a3251c60808538a32518608085189478c8c002b0ba940c6303004),
(0x10270010f0866449c14c2b0361988ff00000000,0x659dcfc020533ab57ccf46b89e70458b09a6a159289aaf784316352b16100a86817158d42f2c210605a3da298e020303a2311dcd04828782021d4b3444c9020112232c8c83820148c38950720628a1ed0482772445158049a0b082010cc441e322800ac1c010300003),
(0x2d0013c0866449c14c2b0361982fc30000000,0x9d196773d00814cead5f33e272446b89e7265030920e57b4a545088ca8e131a20148a878410b8ac2f2c0c0b40203028180e188b17200f0c9a080d2288f1810608044894ca38e46a1d193d432a440808c399505964002c050040002),
(0x102e0010f0866449c14c2b0361981ff00000000,0x659e8040a6745ab57ccf46b89e70458b09a72850b95eca27bc2146e7848b080683c2085c56350bcb08418168f66401018100a0603a210118a148685820244a25a1471841180c441e3228208a18a124645820244e2521651820244c2521651841180e441a32284100ce58c9043020148a389d043020148e3899042820148c389d0428202146251e513000bc300c01),
(0x82c4013c0866449c14c2b0361983bc30000000,0xcb3b9e804cead5f33e268d4f389e68e71bd20b2747ac5849072bd944f751c686c40291986e78410b8ac6a1796108302d141260203020140c0822482c6c2c945002482ca914588840482cb21a982002538a2950cc0808538a3250cc2041110d7251ca91a07724020b1e08085309478c860808590a2750cc0032092cea202),
(0x2640170087844e417028c319869b8f0000000,0x9cce8c6659ecfa8001703c60513922795ec068c5560c1694591f2850a458a52331dc6e683c0e08639420e8620202018100a0603820188e481a51282019cc484a222820112072c4d2198a92462441c4582019e4289a0428623902059a502800b818cb0700003),
(0x2a40170087844e417028c319865b8f0000000,0x4e674639ecfe8001703c60513922795ec068c5560c1694591f284828522a329198ee68410e08639220e8620202018100a060382019cc484851282011607234c3924852dc923d8568623902059a502800b4126b32c0003),
(0x2c1012b084e443c11c2e03c1b03ed40000000,0x4e8cb3b9f50138ad5f33d18ae5fb415ec068c551ce37a4164ee47ac1a2e9072bda52a27bc2232a362c681e2c091e10415170605e390d8c0b8350000808080603a219090a1b0855a097b1ab329c790832984171e51016a6090084a2908202c88351d023000e41471006a66182103c0007),
(0x2e0012b084e443c11c2e03c1b01fd40000000,0x9d196773d9f80516ad5f33e48af603464c8e71bd20b27723d60c9050b9545088ca8c5866341e1042e350bd08301d170040404038201458a1a09258201188361e512820144a35c94722097b1ab329c790201948241e513000b814010240003),
(0x30b012b084e443c11c2e03c1b0f4d40000000,0xcb3e0099d38ad5f33d5ec068a7e0ae47ac1920e57b4a5ef088cb9e131a850b45c38350bc7284180e8b83e5e1d9de0202018100a06038c4116110382790c410e072bc11908229a470402388c2390208163218c221ca184a2018201948241e4931200898a1c0885a0431dcf034498a04399af0384989cd791038162990201c84441d2530209312812cc3502092d28130e35000c034220040b03),
(0x10a8301700866449c14c2b0361987c8f0000000,0x157319967a0102a715acf713ce091547ac5849059395230851c24cc7716a09f42e2b434605a38ae87c02030281c160e064e1040824c965186221646038e1886221a45038e18820248e25416518e1040c25c9241862216460382788203c0a25c9241862299ae0bc1288e21c0a07a5a609695025041d8d08e21c0c06a5e508203c0a25b92418e1040a25c9241862299ae23c1288c524402939011a445158041a2b08208496913067502021d4b3244c9000ac480101),
(0x329012b084e443c11c2e03c1b0d6d40000000,0x32cfa806756af99e8c572fda0af603453ee37a415c8f58345d42b27bc2232e784c6a1412340545c38350605e394206c607b2e0f9783500008080a06038c410e070bc11922431dcf0b4528224399af0b85280202c88351d0230c209ca09422321cd791038961249cd791038162992410098a1c48858410194c3c46b904101d4b3446c9000d8282203c0102c0005),
(0x207811c0846449c14c2b0361b8f8e30000000,0x9a15476823f9c548051810e0a4e91d6041b55dc2033e01389d55cc2639f4fc029c56af99e9e713cd1ce347b0a50b272bd9ef088cb9e1236200b46e2e354b83084181eca00202018100a060384a283104391c11285e080d220a076146080d218987810a080b220a07518620c4f29a51400e0230053f00c636a7174120040008),
(0x1a08c01700866449c14c2b036198ff8f0000000,0x157319967c0102ab57ccf89bcd62c269a41ca917bc218a52331dc5c56353ec5e303dbf4782780c70040808086530f212e2080855a8d2132208085189478c8c0806481cab30a4891456010692c2835ee5c84a19d2080911896651ca62a290811071160808638a3261460808538a32518600250aa940c02),
(0x215811c0846449c14c2b0361b8eae30000000,0x2469d950ca3e0ca9414e012a9d558c2639f4fd38ad5f33d5cbf682791ce37a49d1ea059395ed297bc22332a73c26343696048a815171a83084181ec6a00010100c08050301c25080d220a076146080b220a0751863140381c51248293c446a0cb3b9218886285e792009002452ca9141818892081e641ca18892081e7418a0134083b6a80318da9c120040008),
(0x1a28c01700866449c14c2b036198738f0000000,0x157319967c0102d195abe67c4d3cf347ac584d348395ec916ac218a52331dc6e825b360ac6a7d8bcb084181ec4f0103020140c0808a3157261e218a077342f049208085309478b060808530d478c84891456010692c2002d05a96943f40c04),
(0x2348113085844e417028c319a6cbec0000000,0x6a41d9520cbe95a20146040b9d55cc2639f4fc028b703c6489e57b0160c16928142d58446654c584c6858521b950d038354b87284231ec540202018100a060384a28080c33922593c408064399122c440806489c4f2c8c940455a4cd3b143040728a3278c818885648f002cc080c7909e58906080c7289f289060808f19a51408e013009aa4f52180004),
(0x245811c0846449c14c2b0361b8bae30000000,0x275563098e7c9c572fe4a8d4f3891ce37a49d84b272bda52a27bc218ae784cac6c52090dcf015350605e840d8d4000202018100a284e33022494043025019581490e204f200a2658ca080865c85019d89258e5a8cd78209258643c0282dc3025011581490e080a620e07928418886285e79200080d220a07614680026530e92ae478866438e92364002e0caa804048070040006),
(0x270811c0846449c14c2b0361b88fe30000000,0x9d55aae6131cf8020556af99f2446b89e72647a8142a27bb9e131a95900a454341e0d42f420c0540203038321f128a020388c5892501820114e35489130e101862848b120e1044a25ca041820192272acc29020148e51c22430e1040858c96230e313ca48c9a0302011e451c2243000a82412aac0003),
(0x307811c0846449c14c2b0361b8f8e00000000,0x29f5629984028b4e2b57ccf89a79e68e7a49d1ec269ca164f66abdd8ae784c685852090b8d42f1809c040606040321c3104391c11095e08170430ea9112080b210e08518818886081e7920a18887081e6920a08067410ab30a40805230d07490a080825a0c91b24002a083f2acee85d04),
(0x3078113085844e417028c319a6f8e80000000,0x2ad583098c029c703c51a9e57b022ab060b491ec269ac9caf66abde10c573c246c52168dc706a1c910b03a231687c7f63b34080203028180e3102391c1113ca8c06c2996e51e4400254b48a13dc30ce5082048c8430c9111650604e188865c81009d828c873025088440808f11a4940ce310e028de294421888730250584a08242799044b8e080e5311a393c428c5021a51500e08092289e641c608092289e7418600320f3f8f302)]

private def rows18_26 : Rows := [
(0x22a8012b084e443c11c2e03c1b057d40000000,0xcb3b9f804ce8b56af99eaf603462a9f7a415c8f58345e509050bde111951c26342c201988268410b8d42f1ca10603a3d992380202020140c208c7082059446910ce38e2d805e1041119152594c910cf28e2d805c080463919288ca60022428c91c5688402428d223161002638e29610a082224288c349690ca77240f0a1a0804690e27610a00320b0269e02),
(0x315811c0846449c14c2b0361b8eae20000000,0xab560c2639fa2d5abe67c4d5cbf682791ce37a28184d359395ecd57bc2232c573c263440090dca81535060b0840d8c0b47b139fd120001010100a06038c3206471440f28c53848280e3202300b0a65b94790c1182272405228a100e071448690a119cc09422411e311dcd244c891e3119ae244e890821bc06925013a440096833cec4a400914b2a0506062248207990728622482079d062800d834edab275636a705),
(0x22b0012b084e443c11c2e03c1b04fd40000000,0xac196773f0099d16ad5f33d5ec068c551cf482c9deb068ba85ef088ca8e342c20198a868170e0d42f1ca10603a3dbf61c5049808080606038201448354965318b4454078a4908410448354965318a4456070a4908206090a244c959800890a324915a210090a3486c5820118e48a583282011cc3596512020194c241e512244395e9138d06800c82c720240103),
(0x325811c0846449c14c2b0361b8dac20000000,0x2ad5830cfd16ad89ab97ed04f389e68e71bd24ec269ca142b27bc2232e784900cc120a8b8302f4206c605a13800140204030c1390a088e5010622988071e480a000956a324ec90800c8435a187286221ca079a480862218a079e4808402c82441d2330800a8435a187286201d050b4c49062200e64164f0800b02a78636a703),
(0x20d81540846449c14c2b0361b8f2ab0000000,0x9d558c73e9fa715acf572fda09e79a7dc6f482a3da6b272a45aac573c2656363b8486e410a9a8302f4206cb435000100c0806094a13906089a5010813480289d8518a1192470445030e3148a07c1a409e21992e3a08d91e863972336244820248e33418228813164088cec1000b8208e074020a0196380007),
(0x21a8030b084e443c11c2e03c1b0f4540000000,0x53eb05331d78028b4e2b57ccf922bd80d14fc1a5090593da3108848b0ccf9091045c2f181edfb0e01010100c0e0ac823142081e51188231c20816511820118e38a18428201308654965882011cc4596511820114c451e5118201458a3249258e51c882441a0302052e48132254820118e38c9842800a4287101),
(0x3348113085844e417028c319a6cbc80000000,0xab560c33e9f80516e078c911aaf8aac182d250309a6a1593de111973c2458661b8e07244420e88c7b1f0101402060403e22080c33922593c408086289e792060806489caf148c080a6209c79206808655a8c93b242887220208518208087289e6920620452018af40ce288881824a4982080823990593c6002c0aaa40002),
(0x21581540846449c14c2b0361b8eaab0000000,0x20a99d14c6776558017201629d558c2639f4fd38ad5f2b97ed092a79e6e37a45a4e8f502c9caf694a45ef2a62b9e3436294b024540a8b8d4184206c60481a800040403028182528c0191c513120080f23096581067a18e2262232e49002452ca914180809238cd0608a184a79022481840134060d58f030280541d0080008),
(0x334811c0846449c14c2b0361b8cbc30000000,0x2ad583098e7c0156af99e9e713cd1ce37a281849050ac9cb186ac218a4033150d06a17a10607b3a1fc1402040301c1f110a02030ce58925010c1044838498538c13808281632182031d9012c728a010194c3c8ab8a0101d4b348ac89e311dcd244c891e3119ae244e890821bca69250038201922712ca69242291a833cee48202c06694542382031e4281225182031c8284a251800b03aac01),
(0x21981540846449c14c2b0361b8e6ab0000000,0xa4ea15d041a52877836601469d558c73e4e2b57ccf572fda08d713cd3ef482a3d40b272bd9eee784948ee12209502a6a0c0bd081b1a80004040302018252846291c11240c3846590811810c9002452c693418284e2182323408012c044b18f0305d074026408e0a0151cc1700c000e),
(0x6238012b084e443c11c2e03c1b0c7d40000000,0x196773e0099d16ad5f33d5ec068c553f174828564f784465cf098d0b080662a31db02e350bc7284868c0747b8726c040403020180e308e40820594460804c39952596262d11501e292420804638d858ac808046391858ac60804730d658b0808047311658b0620ca6101c7924208047315648c8608046395848c860804628e3261c820ca74b4cf03a490ca47240f0a1a0804690e2561c8002f0ea7b7e02),
(0x507811c0846449c14c2b0361b0ffe00000000,0x2b05330d6c028b5f33e26af713ce088e71bd24ec269b95ed2984466131a160e0d42f420c0b47b660d1e00230c4f29251704e30ce4081e58c8462d12029f022423104391c11095e314e120e02944093c6e219ac41e238cb11124f680c30cb11124f700e080b210e0851880808718966920a20408389925986204082897261c6080522991050ce080883899259860804520d47920c080825a0ca1b240026103f019ee80004),
(0x22581540846449c14c2b0361b8daab0000000,0x13aab984c73ea02717cae5fb424a8d4f3cdc6f482c5a4e8f6128564f648b558b098d4ac6c77090dcd015174b85e84181206a00010100c08060384a28184a491c11140c3104f08e51400e0035027f82863c1d01c190080008),
(0x23181540846449c14c2b0361b8ceab0000000,0x9d55cc2634e2b59eae5fb411ae279b8de90593a3d40a159245eee784c6a5636291dc24540a9a830580d9686a00010100c08050304a28184a291c11240c94005624ee1ad4888ce38d4d405e1888179c112c8c3088f08e51400e184e22823234080030061e80c1741d2380206),
(0x23481540846449c14c2b0361b8cbab0000000,0x9d558c2639f50002ad5f33e488d4f38de91693a3d40a148caa3436294b06e54340b8d42f420c0902a010100c0a060384a281840481cd2144a1840281cd2244a0806720a068c8a0806481cd2144a0806730a128948080b030e51508e0806790a258188002c07134150080004),
(0x23881540846449c14c2b0361b8c7ab0000000,0x13aab55cc263a08055abe67c91c49f82a3d40a148b9e34523b904a868350bd085a150080806040301c19128a020388a389a5020e100cc2848b120e1044625ca04302018a472c4903020148e33422428e1040838c96228e32c84483da0302011e43342242820310e26165118009c24151cc0003),
(0x515811c0846449c14c2b036190ffe20000000,0x55ab0619f22d7ccf89ab97f25713ce088e71bd24eb161419caf694b55ef1973c26340f1c3a830584206c605a1e980fc503b2940002050301c2b500244aca814183140191c7120a05002492ca814182846089c90148c9402c2996e51e230ce520a2193c030ce4285e29440500814ac502a1830ce2285e494403041228d91810e78c4773491322478c466b8913a242040a1897261ca080475106b316400330eaba75646ad3b4070648f08),
(0x24581540846449c14c2b0361b8baab0000000,0x13aab184c73ea051538be67ab97ed04f3cdc6f48b49d1ec269ac9ed2951316131a1b1dc24780a8b8d4184206c60481aba8000202018100a060384a2820ca291c2f044c080a320a07928c788ce38d0d49242841020e51508e003504abc1501c1d0080006),
(0x24981540846449c14c2b0361b8b6ab0000000,0x9d55aae639f51538ae5fb41c4f34fbd20a8f612c9caf6513dd8ae784c686c7709104f015350605e840d8d40004030201825204f200e26588a9258e5a8cd78209258b7200d8194002c034b2aa0541d008902382863c072d2b0020000e),
(0x26181540846449c14c2b0361b89eab0000000,0x9d55aae639f4fd38ad5f2b97f2546b89e6e37a4164e8f50ac922a26ab16131a958d8ee12341e02a2e97061081b181206a0002018100c07096496380a794cb808311cc08c9e12800c8087aac5920749001eb00080009),
(0x5348113085844e417028c31986ffc80000000,0x53ead57299867c0145b81e32446c5560c16949e0c908c4223309160d886561c911083a231807c7f5200820190e07c442515858c103ca48c9c338c1380a27923218c103c4474a2539e0099ae224e888201922713cb231e009dcd224c888c3394208125110c104443749e5382030ce48964f102031dcf134728820192272bc52302011d051b4c490a21c8808214608201922713ca69020214e640e4f1020208e64164f1820218a279e4818a224866441403800b44aa901),
(0x10254012b084e443c11c2e03c1b0abd40000000,0xcb3b9e80516ad5f33d3caf68b8de905503d60c905939544f784315cf1a958b0806685150f02e1c1a85e39420c0747b450080808050308231c608164908a3220e0745a609ee6910391a1149ed7122349e08902011d4b3446c902019651128874020194c441e32124433ca34b60271898396a321e29000c0240103c221c82105),
(0x28581540846449c14c2b0361b87aab0000000,0x9d558c73fa2a715acf572fda1254f3cdc6f482c9d1ed372bda52916aca946c58d0d8a41241054d4181786c60481a8000c0805030e0940c358524286129cc484811102024865341823a0009d8b2a46a91e86193220a2b71e863972336244800b8183505c020a0190740007),
(0x2b081540846449c14c2b0361b84fab0000000,0x4eaae6131cfa800156af99f2446b89e72671bd20b2747a81429151c68a4772a1a1046a1786c902a010100c0a0603844281840730a122c4818452014d0890e0806730a05944808044898ac38e492567540857b1a30c4f29232700e3086f29232700e002b0781815d700004)]

private def rows18_27 : Rows := [
(0x102c4012b084e443c11c2e03c1b03bd40000000,0xac1967a0133a2d5abe67a795ec068b8de905723d60d28482c9caa26abdd462c2019a1478410b8702f1c8c07464010100c08050301c160c870c2390608164908a3244c06a1c708a3244e0721a60820194c441e321223215ed0a01270209090a230d158209090a230f15820148645c5472a4259d8049a0a0800c824010840f0887205),
(0x2c181540846449c14c2b0361b83eab0000000,0x2755631cfe8a9c5f33d5cbf92b89e72671bd20a8f942c9caf6513dd471a1b1dc24820a8b8d4181786c60481a800080604028180e184a23822694081848091450344e3825010d61490a9256d628ee78203825020d21598a8002762ca91aa4002e062b402240ac0740006),
(0x2e081540846449c14c2b0361b81fab0000000,0x13aab55cc60156af99f2446b89e72671bd20b1693a3d84a148a89471a291dcd078410b8d42f180a8040403020140c0c872200914b1a050602019c8281a51282011a242b0e390e32c84483da0324952cad41d8e8020190e58c8503000ac1a062d05e03),
(0x31581540846449c14c2b0361b8eaaa0000000,0x454bb2a1900fd626409a2045356ac184c68b4e2b57ccf89ab97ed04f38de90550309a6b272bd922f773c26340f3bba024372a054d4182c21036302d1ec9c896f400000403020140e184a489c12140c184a289c12240c88ca77342f342460161411468264184a039a0494442840391c5121a02846730a1288084802452c681418208cf00e49404e93cc28b88d430691002620ef1ad21009208d07498a9002452ca8141801350d0d4d1074b504),
(0x32581540846449c14c2b0361b8da8a0000000,0x29f56299867d4045ab626ae5fb413ce279b8de90547b09a728482c922d57bca98ae78483ca4120a8b8302f4206c604813800140403020180e184e5312029440200c1289879206208c7281e39202208c3281e792022805208d10490e208c038d0593c20032067f9d8056b201c0006),
(0x33181540846449c14c2b0361b8ce8a0000000,0xa7d58c33e9fa2d5aae5fb411ae279c99c6f482a8184d350c6122f79539e131a1b198ee12350605e840d8c0902700028080618824898af048e1888179cb1048c08087648501996080b220a0750cc2803220a0850cc208c7281e39202188248980f29e418881798b1048e200322896861cc200b208d07488c2808808a4a48cc400855a4ca1324002c0c1e9d8030543fc0006),
(0x33481540846449c14c2b0361b8cb8b0000000,0x1152eca86403f5899026a8114d5ab061318055abe67a79c4f371bd20aa06124142e57b461232a62c68eec61b9a0d42f2c210605a271d200e805008080e1840489cb2140c1840289cb2240c080d128d90510e1840281cd2244a0806539a0494440806589c5221a0080b030e51510e93cc28b88d4306080c438d859444012b09134071501504),
(0x34581540846449c14c2b0361b8baaa0000000,0xab560c2639fa2d5abe67c4d5cbf68279c6f482c591ec269ac9caf6513558b098d14824373c054d42f2c210605a2409d12de638000406050301c2b88ca77342f24241848089c50348a1848089cd0148a601680c9265408184a03920694443086f29132700e2846289c1234083088f00e49404e788c3438ed2264788ce38d0d49242841020e51508e00340babc0301c010740006),
(0x36181540846449c14c2b0361b89e8a0000000,0xa7d58c28b56ab97ed046b89e72671bd20a8f6134e50a18c289aaf762b9e131a1b148cc12350605e580d8c0b4270002804040302062215e70c81130800c8c25a1872820248e334182288208e4703ca688803482341d8228800a8c25a1872a40299491b0504082300e34164f0800b8207a7f81d3fd920545d07),
(0x51581540846449c14c2b036190ffaa0000000,0x1ea610d94087e0cc544d50229ab560c33e45af99f13572fda0af79c11c6f482c59630659395ed2948bde54e784c681ee8170e0d4184206c605a3d8f49827272940002050a1402052b140a8618b492017811151400924b2a050622329dcd0bcd090c3390a178a5100610164714486802028c8281e4a31400912b2a050624f30a2e2350c18402482341d462840218a141e4a1804c82e0dab99134435dd2ad07),
(0x52581540846449c14c2b0361b0ff8a0000000,0x29c24d15886370e1544ea024aa9876543210fac68813a20a529f562998516be67c4d5cbf684955ee279c11c6f482a3d84d394241caf68c246551a07b18702f2c21036302d0f4988827201b208060384a2b3103110d8f900e310e3281e28c82408a66b80f22a430c4f091d1914e20ce6281e28c823903110d6f900c20c4179c112c8c20cc7281e28c82908a34342f229c9002452c68141888ce66c82e241e184e531202944020803918af0a0e28872301a871c82805208d10510e080b220a0750cc080628148a31e4023211400151cc020380006),
(0x53181540846449c14c2b036198ff8a0000000,0x226995c90c075e1c444e6024a8619754230abba8c113920a529f56299851713574951ae279c99c6f482b09a706483d922f773c26340f630b8ac181786c608866138e80406064382515858c313ca48c9c1398b912017811150c3388a07923208c208e4703c8588c238ca0792320862205e7044b23061394c281251006231dcf034328862092262bc123862205e72c4123062398a07923208a00c88282143308231ca078e480882314e34064f00620922603ca790800c8a25a14731040196c2bc4a90a0248234414238a21c8c06a1c7202019205128c790202486261d462820228e5641669008b059d81e9006380005),
(0x53481540846449c14c2b036190ff8b0000000,0xf53086ca043f0662a2688114d5ab0573098c02ad5f33e48af713ce08e37a415630648395ec91953185c56178c1104e1aa014a0207058321c140ae0101d8b2c86a8a0009d8b2a46a882019c8281a3228c33902079651106100a07348912820228c25c987282010d45340e49004a41c4d23d91056b305),
(0x102210114081e449c14c2b0361e0deeb0000000,0x14da713ca33d9f4fd38ae5fb42292546ac1c6f48b49d1f0650b55ef0862b9e1236091a02a380c210367b1a1386a50140ac04060603861218e08c2422800bc04b6ad402016b404c0e1d00009),
(0x54581540846449c14c2b036130ffaa0000000,0x1530eca86421f58d102760125546ac5730d659f13572fda12557b89e70471bd22cc2942c9caf659c22131a07948d479640605e840d8c07a4c80018140e140aca119207148c08a4c59140899f040a138cc2812320061394c2812320020348a354182386101207144d228612022534052386120225140d23a4328a2d03c9072400914b1a050622329dcd0bc909083398a178a510083388a179a51002028cc281e4a202029cc28124a1820248c25a9872820248455a98730c22c86453dc038e1244039416228c2248017a9032a4230d0e0b48a7a423150e3b40f50c20488353d0138203c8a25aa0431400b046821659004b4641d01c0003),
(0x102230114081e449c14c2b0361e0dceb0000000,0x29a4fac1967d4200a715abe67a35c4b071bd22c8f6134e0ca16ac218ae71b1485a680a8e05e8418138fe50010283e2228cd010247710230c472823091023104589c0f08e41888589c0d09a49254b7200f0b1a002a052d801ada9c651931d00008),
(0x56181540846449c14c2b036138ff8a0000000,0x2a61d950c843eb1a204f00285a7d58a66145af99f13572fda12546b89e6e37a4151ed3483d9670873c26340f633a85e840d968f64c441386a04030384a2b20c4579c32044c390313096f9006939a578a06545020c4079c322c4c900265a8e8141820ce2281e68c82208e3281e68c82900265a868141818826890af048e18887281e68c829002452c681418184e520a06944088c47734900be4200c1289879206200323096861ca20803918af0a0e208c538d0193c0920c07b0ab5388280d208d10508e920c57b80d5304012c141e9001cd8e6480006),
(0x102290114081e449c14c2b0361e0d6eb0000000,0x29a4fac1967b3e4e2b57ccf572fda11492a35c49f71a3e0ca172c1def089531656362904882680a8e0302f4206c60343f8d40002050383e22204d200e27608a304472823091063104589c0f186428c47302506902180b010647490c6a5ca7c86b81500032062dab7651931d00006),
(0x61581540846449c14c2b036190eaab0000000,0x2a3572b9867d3f4e2f99eae5fb424a8d4f38de90558c19caf694a45ef1a291dca83835060b0840d8c0b4481e810100001028a3006471448680610164714486802028c8281e4a302029c8281a4a18c3388a17925101402052b140b26000b018350645423ead05c0007),
(0x102490114081e449c14c2b0361e0b6eb0000000,0x5349f5832cf67c9c56af99eae5fb42288d79a7dc68f83395ed078c4a5450862cac6c5209104f0151c0605e840d8c068741a800040a070643e22204f200e26588a284473023091062904689c0f186428872091d1698e180d010647490a9254d62c6f70100033062dab7651931d00006),
(0x62581540846449c14c2b0361b0daab0000000,0x89a75634201dec68813a20a52ad583098e7c9c5f33d5cbf682353caf79c11c6f48b23d42e57b245eee78d0d8a4771b8e0302f2c06c605a2622008080503223399b20b8907883398a078a320861394c480a5100e3005e42c60230c40c86263e203883308e1796510081300e36165110c413c23945003804b02007400733fc1905),
(0x102610114081e449c14c2b0361e09eeb0000000,0xa693eb0659ecf938ad5f33d5cbf684524a8d712c1c6f48b49d1ec269c1942e57b28a132b1b14824683c054701817a103634270d4000203028321c0f8886121cc08c24228c521c60941e2086221627034c191c97b1b232a054000d810b6add9464c74ad80007),
(0x63181540846449c14c2b036198ceab0000000,0x168957243a0d7a8c113920a52ad583098d38be67ab97ed046b89e6e37a4591ea058b09a70650b95ec916abdd8ae784c68a4772a1a05c560c0bcb01b18168c08866020080a060643816184a291c11240c30ce2281e48c82188c773c0d0ca2188e6281e48c826124a7a0090996188cf081c789482803020e49508e888666b8283c9e080648144a31e43082391c0f2922188c4385e5944090085624f01ad43088f08e51400e01360d3fd0002),
(0x63481540846449c14c2b036190cbab0000000,0x546af582b9867c0156af99f2446a795ee37a4162cb183285ca916abddcf098d148ef2c3447070ea17a1060481e810100203038502b1840589c5221a00806589c5221a030ce2081e59448002f031348f056b30040006)]

private def rows18_28 : Rows := [
(0x64581540846449c14c2b036130baab0000000,0x546ae5730cfa7e9c5f33d5cbf684951a9e79b8de9058b23d84d359395ed2959bde10e784c68a4773c0e0d41817a103630240f4080c01018140e140ac83394c28864f002028cc281e4a2020248455a98730813c8028996328c2248017a90329e2338e3435249020288e351a502000d41c191500aac80301c0007),
(0x66181540846449c14c2b0361389eab0000000,0xab560c2634e2f99eae5fb411ae279b8de91647b09a6a17b24544b36abde10c573c2634363b9a0f02e3c8605e840d8c0b44c3f221980c00010100a20ce2281e68c8288c47734900be49040482cd11a98188ef081a689482803030e49508e2082391c0f29a2208cf08e51400e90205624e61ad4003408ac407074ff400736399208),
(0x102c10114081e449c14c2b0361e03eeb0000000,0x5349f5832cf6809c56af99eae5fb42288d713cdc6f48b49d1f0672bda0f1894a89463629048f0820a8e0302f0d8c0e034270d4000203028321c0f88861214e08c24230c521c60941e2086221a25038e192495b58a3b9e04000d410b66059464c74ad80007),
(0x102c80114081e449c14c2b0361e037eb0000000,0x29a4f32cf67e01a32b57ccf89c911ae279a7d1f0672bda0f08518d8a4413c2085c3817960b4701a0a8040a0f88820114e38c24430c521c60941e208a311cc0941a4082011a241b0e5902010ca451e5132496adca3b1e34000a018b6ade8bad80005),
(0x81c8032c084e443c11c2e03c1b0d3130000000,0x55eb0639e8055abe67a355f264fb8dc8f583285caf648b5524c533204822e1c3a9f62f420c0743f0202804060808628a0794461002538e28510c080511917251ca080462918794460804a2157261e20804729166944650991424050ae450971424050b2439872201107882100255a8c91b2240cae3992f68a400270b00),
(0x22a481540846449c14c2b0361b85bab0000000,0x2ac6131cf802ad5f33d1a9e79bd20b2747b09a6f648b55eec5848d8ee37342085c6a17960605a7ec3a3e4c2742e380202020140c0e0ae200acc48214361848a9e8024265a210120b3486a6061010e58c8d010202c8648454730833082079e5128208acc484943624581dc90082a6a4279dc9214c86800c02773654072de0505),
(0x20781c40846449c14c2b0361b8f83b0000000,0x26a1d95048feb1a2012f80189d558c2639f0068a9c56af99e8d4f389e6e37a49d84d38345e50b272bda5291952486c81168b8d42f2c0c0a02b01020140c070a0832982089e5012010112b2c86a6081040435c98728e613ca3945002004b811010dc010080005),
(0x20d81c40846449c14c2b0361b8f23b0000000,0x4eaac6131cf938ad572fda12546a79e69f71c158517942c9caf694a465436408486e410a9a85e580d8d4000202028180e204a61822794042046591811808e2041010d7261ca2840491871808e8040452c712c98788674b4c823a4788664b8e8236428486182323c04002b0865817ae091408284040008),
(0x2190115081e449c14c2b0361e0e6ea0000000,0x2733a319967b3e9fa2d38be5fb411ae24fb8d40c272bda0f1894bde11199539e120f1b14824412a0545c184206cf67000008080604028180e284c338a049440284c238e249400284c7202038c84288d2081c788c8900814ac4a321828cd2081c780889008142c6a32589008142c6a125800320865eb901413004100340008),
(0x21581c40846449c14c2b0361b8ea3b0000000,0x13aab18e81454e2b59eae5fc953cf371bd22d2750309a717593da52917ba486c77091502a6a0c1603630240d40002020281828184a62022794041848591811808e1848691411140e2840391891808e8002452c692c98800814ac6a2c980808728d6694046a1eb724ea88a4002d0805d0124502ae8280040008),
(0x21a0115081e449c14c2b0361e0e5ea0000000,0x1399d18ccb3d9f4fd16be67c913aae46b89e69f71bd11ea061395ed078c4a5ef088cb9e131a078d8a4412a0545c184206cf67000008080604028180e314e1102049446314e01862494041003239471510c1003231471510e1025119507510c1025119506510e1865011527510c1865011526510e00350865c01aec100340006),
(0x22581c40846449c14c2b0361b8da3b0000000,0xa895476231f9a94804ce006275573098e7d3f4e2f99eae5fb424a8d4f389c6f482c5a4ec269c1a50a1593952292958d8ee121b9a02a2e97060b030240d45600010100c08060384a283984f08e5140080136010a2bc2450201c190380008),
(0x21c0115081e449c14c2b0361e0e3ea0000000,0x4e6746332cf67d3f45ab57ccf922fda11492a35c49f71c5940c272bda0f1894bde11197383c6c521b904a81517061081b3d9c05600010100c0a06038a130ce08125110a1300e38925010c500e271409208203164488cec1000d412be2c50301413006bbaf40009),
(0x23481c40846449c14c2b0361b8cb3b0000000,0x13aab18e8001a2ab57ccf92279c6f482a822ea148a486c771b950d06a178c0902a01010140c070a020198a489e501061248062c6023861010e6848b1102019ca489a501020194e6848911081040435c98729a87adc93aa2290008c1c9105c15ae80005),
(0x829481540846449c14c2b0361b86bab0000000,0x618957243a0d7a8c1139018c6629d58d08077b1a204e806256819754230abba8c1139014c66a1d950c843eb1a204e80525abd62e2639f0055abe67a353ce279b8de90593a3d40d359395ec916abde54a362b9e3436291dc6e82171a85e84181ec984e283a1f40202020140c140ac2018a253a89030623480171de522486388f50a2b32495b48f50a0c39e8491c25998d9020310a361e511010d8192d1360f03129840170540109),
(0x2210115081e449c14c2b0361e0deea0000000,0x9a94672639ecfa7e8b4e2b97ed092a355ee2932c1c6f48b49d1ec269a860ed57bc2232c573c241e36091a02a430c210367b1a8080c080603861118e5242209061298e2946002062298e1945c02081018e294585184100ce4945453000c816b5ad0130380005),
(0x829881540846449c14c2b0361b867ab0000000,0x6131cf802ad5f33d1ae279c993ee37a4591ea06134dcaf648b5654a362c68a4772a208d4182c210365a3db309c3f743e9d4fb010100c0a0603820148a33422438a00c482821433020228c25c5872820228e36416628a00c0838a54238a1044628494730a1040438c946382010d45340913820189453c4903020248455c58730a1044828494330a1040838c9423a4f111a33250e3800cc340c2c7724beb205e960545400c010b),
(0x225011c081e449c14c2b0361e0dae30000000,0x2733a319967d3f4e2b57ccf5fb42292546a79c4f34738de88f69c1942e583b56111995316131a958d880521b9a02a2e0c0bd081b181ec502b010100c0a06038c1380838165110c3148242c5c03a421950d024ca72421950d0248a70203964480ccb1000e01678b000203abfaac0007),
(0x24981c40846449c14c2b0361b8b63b0000000,0x9d558c73ea3a717cbf684951ae279c993ee382b09a706942c9caf694a4544923ba0424413c054d41817960363500008080807094812886089e503081040c35c9872881196420460638a1012421c60639e86b9721322749e86893239a2b7020240c35c9872800b81d02ae101245960a0070040009),
(0x2340113081e44e417028c319e0cbec0000000,0x1399d18e7d3f00a2d5ae078c913caf603462ab060b4a2c8f50285ef088cca9cf098d4ac58522a1a05c392221074463d8a0040403028180e30ce208205944830ce028a2494020807220a2651ca080a66c85119dc9214d6240f0b96003105412c2b041c110012e00008),
(0x26181c40846449c14c2b0361b89e3b0000000,0x1512a8ec463f3529009bc00c4eaac6131cfa7e9c56ab97e8d713cdc6f482c5a4ec269c1a2ea15924544921b1dc24683c0545c2f2c0c0903515800040403020140c07094e233c23945002004c406bc4099240491658070040009),
(0x2250115081e449c14c2b0361e0daea0000000,0x4e6746332cf67d3f45af95cbf684524a9e712c1c6f48b49d1ec269ca142e57b461aaf78446654c573c241e36290486e680a8b886184206c607b140ac040604028180e184c4396229400204065c85119d81841231450510e003b039cd03012c0014130080e04810034000c),
(0x27081c40846449c14c2b0361b88f3b0000000,0x275573098e7d4000d155abe67c911ae279c99c6f482c9d411750a89247740950d078350bc3648150080806040281c1f128a020188a489e503061010e2848b13061148043c2262820190e281a512820194e2848913081040c35c98728e313ca48c9a0302019ca48c85030e21bca48c9a03000b0259805c0003),
(0x245011c081e449c14c2b0361e0bae30000000,0x1399d18e7d3f4e2b57ccf89ab97ed08a4951a9e713cd1ce37a49d1f0672bda0f29513de111973cac6c52090dcf015170605e840d8c0e0280000808060503a000994c3a4ab90a138cc0892501020215923c04b30c0940456052438a33888169a5102484b5ca58dec1000dc180401401aac0005)]

private def rows18_29 : Rows := [
(0x2260115081e449c14c2b0361e0d9ea0000000,0x4e674639ecfa7e8b5f33e489d46a79c4f35838de92747b09a6a172bda0ed57bc22332a73c26352b078d8a437340545c4317a10607b140ac000604028180e30ce120205944430ce0286249404200265c85119d8200d208a2561c6200f208a255986310e5181e294421841239450510c1841231450510e00370840c03010920081200410034000a),
(0x254011c081e449c14c2b0361e0abe30000000,0x2a983576410fa56880d0c220e733a319967b3e9f8055abe67c4e488d4f3891cb071bd24e8f5034dcb075142232e7848d880522a1e05c382c210b4701400808060503820298e38125110201c4c5542423820219721406760a33882069a512004c01001b0c0003),
(0x82c881540846449c14c2b0361b837ab0000000,0x55cc2639f0055abe67b89e7264fb8de91647b09a72872bd922a38d0d8ee41411a85e5818169984e1fba80404030281c190e0ac2028c8251e1130a00c0c38a542382029c8251a111a200914b2a0506081044625c98728202c0c38a542382028c8281e513081044c25c98728202c0c38c9423a4f119a34248e3800b428151528b1be9005c0107),
(0x2310115081e449c14c2b0361e0ceea0000000,0x9cce8c6659ecfa7e8b4e2f99eae5fb424a8d57b8a4cb071bd22d2750309a6a172c1e30d57bc2232c573c241e3609150d0151710c30840d9ec502b000080c080603861314e2812510061144a6542403a402052b128c86000e80cb91840504c0e048100340009),
(0x2c4011c081e449c14c2b0361e03be30000000,0x2733a31cf67e0156af99f13922353c8e5838d1ee57b41e30a27bc2232a3738d880373c2085c3817960b47014008080a06038202988381e5110201c8e2899452020148a61c1443a484b5ca58dec10c53902078e501000b016c4afc014140005),
(0x2320115081e449c14c2b0361e0cdea0000000,0x1399d18e7b3e9fab57ccf4eb42288d57b89e7265838de91693a3d40d383285ed076abde111973c26340f1b148a8680a8b8862f4206c607b140ac040604038c338440816512222181aa320ee90409442640d443800dc0cb9184030982d1140204810034000b),
(0x2340115081e449c14c2b0361e0cbea0000000,0x2733a319967b3e9fa2d5abe922b97ed092a7960e37a45a4e8f5041942e57b461aaf7844658ae78483c6c372a1a02a2e21861081b181ec502b000080c0a0603861314e0812511061044a6542423800e008b140c61014130080e2e00009),
(0x2e081c40846449c14c2b0361b81f3b0000000,0xa895476231f9a94804ee00627556318055abe67c911ae271bd20b1693b09a7179428564915124946363ba04d078410b8d42f2c0c0b42a15808080604028180e080668104c396408045890d03c8618406810523c4a0822452c501a187a1ae3a62612e4080b010e5151880806438a12894c0806490a07894c012e08b157202),
(0x2380115081e449c14c2b0361e0c7ea0000000,0x9cce8c73e9fa2d5abe67c915cbf684524a8d713cd3ef48b23d410650b95ecf784465cf098d03c6c5220950d0151c0605e840d8c0f62b000080c0a06038c138c408165122200896a320ec902011a43894ea2000d80cb166461020061140504c0009),
(0x2450115081e449c14c2b0361e0baea0000000,0x1399d18e7b3e9fa715aae5fb42288d57ac1c6f48b49d1ec269ca1caf683c6252a2844658b09078d8a4121b9e02a2e21861081b181c0500001018100a06038a308a27348102061048851454638a309cc08ca0411285396c13da09000dc128d6080441805a30030400009),
(0x2460115081e449c14c2b0361e0b9ea0000000,0x9cce8c73d9f4fd16be67a755c8d4f2bde6b071bd24e8f6134dcaf68c4a544f784315cf098d4ac1e36290dcf015218bd081b181c0000202018100a06038a33848081a5110a3380c18925010a314804345c138800c8653458238803c8228996328809444361d0628c19404560d243861048e51414431885a9f203a24488038e41898ab1000d82804004030400005),
(0x2490115081e449c14c2b0361e0b6ea0000000,0x4e674639f4fd169c56b3d5cbf684951ae279c993ef447b09caf683c6252a27bb9e131a9583ca412209e02a2e0c0bd081b181c05600010100c0805038a138c8281a5100a1388c3892500081048453458338a23c82069a232081048a23458338a33482071e0220a238c8169a51008138a40898ab1861048e5141443000d4240441c05004030400007),
(0x10223011c081e449c14c2b0361e0dce30000000,0x18ccb3d0081538ad5f33d1aaf713cd1ec269c19caf683bde11199539e352b201485a681710c5e58420c0b47b3fa00040606039200914b2a05061021954d22411725169dc2599ea1a5059d80699ea08c43946278651002021972140676020148a61c1443862216270342690209298b140644820215923c04b302092a09130655820148e51c14430203964480ccb1000b434b9a7108006ab05),
(0x102640113081e44e417028c319e09bec0000000,0x54c3b2a19087d634409f006a3530eca86421f58d1027a01a298ccb3e00a2d5ae078a795ec068ac182d28b23d84d350b95ed0751422131a958b0a437341e05c38218e48858420e88c5a3d938a00202018140c814c773c4d1a644002553489145c94167609a67a8694543681875b820806589c4d3124188e43156194000824e8a0ad31140808589c4d30e40806239146944a914ce8240d089e18885648f002cc02330b0041c02),
(0x2540115081e449c14c2b0361e0abea0000000,0x9cce8c73d9f4fd16be922b97ed08a4951a9e79ac1c6f48b49d1ec283395ed078c28a111962c241e36290dcf0151710c30840d8c0e00001020180e184a63820494441841131550908e6216a7a40e892400340304c61016c6b0c0006),
(0x102c40113081e44e417028c319e03bec0000000,0x639ecfc034645ab5c0f157b01a2b060b4a4ec269c19caf683ca544d584316122c290dcf082170e0863922161083a23168e04e2800a210154d2486870c219c808264508c51920703c229062215923c00b3020188a451e51320219d4b324ac90c51120703c2390202988371e5112485358903c2e5800bc24fe0040003),
(0x2580115081e449c14c2b0361e0a7ea0000000,0x2733a31cfa7e8b56b3e48ae5fb424a8d57bce4c9f71bd22c8f5034e0ce57b41e30a26ab9e131a0794882543c0545c1817a103630380ac000202028a138c4081a5122200898a3a0ab90a23c82069a232000d00d9b5f845014016680007),
(0x3e081c40846449c14c2b0361b81f1b0000000,0x55ab06131cf8034656af99ee279c99c6f48b309a717482ca30a2331a05c6a17960605a271d014020406438221404020188a489e503061200e68163212000914b1a4b1602010e442c0c7882019624348e282210114b1c85060208914b14072624679dc82146c48202c043945462000a4245eb159c0ed7205),
(0x2610115081e449c14c2b0361e09eea0000000,0x2733a31cf67c8b4e33d5cd092a355ef39338de91693a3d84d350b95ed18513de10e784c6a560f1b048d0780a8b8861817a103630140ac040604028180e184e520a069440184e231624940020412188d1614e188e5205a6944010464902263a8a00360500d07184050080006),
(0x10a83011c081e449c14c2b0361e07ce30000000,0xa9876543210fac68813f10896ae6332cf6820102a715acf46abdc4f36134e0ce57b41e30d57bc2232e7200b504fa1710cb0303d8f0e2dc49c2e200203028180e28c51091b271cc18a2d31512511c48026530ee12e0188869140e09e2188910164e404c0824a62c501912080f2309654906080c720a124946080e64c08c12e408207524d22b16012e0a57d8d0181204),
(0x182e0011c081e449c14c2b0361e01fe30000000,0x2ae6332cf80205a32b57ccf89abdc4f347b09a70650b95ecd551b1480785b0b8862f2c0c0b42778319ae02030301c190e0ac20188a451e323020244e262966182021c6259a512820148a389d4430628aa48038246a0531dc90343278c53902078e501000b01d9db1c010ee9505),
(0x5e081c40846449c14c2b036038ff1b0000000,0x3cd021b2c10fd110e899c041b152eca86403f5899026c8114d5ab0573098c02ad5f33e488d713ce4ce37a4162e908c2cdef085a39e1236333185c7917960605a302209c745280810190e0a061200e6816321020190e68163212010118b2c86a8820112432c0c78a000918b2a46a882029c8351a5010202988351e50102011623340f220e6148a07a90308208112b2c46a60a1010e68486a1008b42c5e6717203),
(0x2c10115081e449c14c2b0361e03eea0000000,0x4e674639ecfd169c56b3d5cbf68235c4b071bd22cd383395ed078c28a111951c241e36091e104151710c302f0d8c0e00006038411924089caa318b41140786299000b40983a3d81679071840007),
(0x60781c40846449c14c2b0361b0f83b0000000,0x2ad583098c029c5f33d1aaf713ce08e37a41584d38345dcaf694a45ee92738d9022d350bc605a1eaa9d31c010301c190e0a081040e3649662a010112b2c86a60832982089e5012010114b1c8a96020240c34c9622883015e60c60238202c0439254620c410e47044257883308e578651002018a05328e490e613ca3945002000b02c1501)]

private def rows18_30 : Rows := [
(0x2c40115081e449c14c2b0361e03bea0000000,0x1399d18e7b3f45ab57ccf922b9a11446a79c4b071c5a4e8f6134e0d2872bda0f185142232a38483c6c373c2082a2e218605e1b181c0000204028180e184a62020794442003110d7261ca0806490a272a8c003503b1105b20921840006),
(0x62581c40846449c14c2b0361b0da3b0000000,0xabd60c2634e2fda12546a795f0471bd20ac269c5d42e57b245ee92738d8ee37340b8302f2c06c605a1e930c0cc020080c080603861218a089e50122f338e36350490800c0e3649662820194e282a4432012024b1a8b16020240c35c9872883005e62c60238800c0435a5872820240e36496628c40c86263e2038e613c23945002000b82ebc6580706491ae90207),
(0x66181c40846449c14c2b0361389e3b0000000,0x2af583098e7c9c5f33d5cbf684951ae279b8de9056134e2ea17b24566d5842498a363b9e1d4181796108302d120c07e66030000202018100e2003038d92598a788677348834a20806538a0a910c1882491c0f31620808728d6694048048092c6a2c580809038d92598a2003030d6961ca188273024f89482082391c0f29a21882491c0f29a2388cf08e51400800320caf007246ba4059606),
(0x6e081c40846449c14c2b0360381f3b0000000,0xa8d5aae5730cfc034656af99f2446b89c7058b30a2ea172a4567091b204d078171e45e5818168987e0700810190e0a02010e442c0c7882019624348e2802011623340f220e6148a07a903086101a04148f128e62a8409212308202988351e501000a81ec55c85e672b80ec0007),
(0x21a403700866449c14c2b0361988f0b0000000,0x55eb0639e8055abe67bce08e37a4164e8f69a85449262c686c772a1a05c5617960605a32020180202058321c2002638a2860ca20026530e912e228864748e8034c4a14471566636438870281f269820027059af7332cb704),
(0x21581d00846449c14c2b0361b8ea2f0000000,0x2755631cfd38ad5f2b97f254f389e7048ab8de90593a3d40c259395ed2948bde54927394902121b9502a6a0c1603630240d40c0a06038612984089e50206111646046043820940c259587186111a4504490386201a05238e190a100e461460439cd80d322be2a11e85b5893ba249020248a25c1871862048c42be013a400914b124d062400914b124f06020248625c1872820248a23c16618c4048620bd853800c03c170a0010080005),
(0x23481d0085844e417028c319a6cb2f0000000,0x4eaad5731cfa7e01703c605139227960c193a3d40a148bdd24523b8dca8681c10c72441d0c45402040301c2508043918b1810e0806728a269408080468148e38e40806539a121448940a26a40b0b947a16d624ee89240806690a253c0808052310af80ce188b201207504c310f2009e5404662d24509e3442400270bb240002),
(0x23481d00846449c14c2b0361b8cb2f0000000,0x2755631cfc034556af99f244f389e71571bd20b1650285232a292046e5434054d42f18120540202018100a060384a281840239a122c4818452018b1810e0804690cb1240e0806539a12144890865734890be0080921897061ca0806628a323c080806690a253c085a1ed624ea8924002a09b24170540004),
(0x1022a0115081e449c14c2b0361e0d5ea0000000,0x2b0639ea2d5abe67a755cbf46abde69f5838de88f6134e0ca172bda0ed57bc22332a73c26352b078d8a42d209a02a2e1c10c30584206c605a3fa00000202018100a0603a051b8e64bda190c53c86078a04098b4a8888442f01231154d2402870c43c80178e2511000914b2c4496224030e643d6291cd428a98c04f19cd50d029161148c43944078e5108400c8861c54538402482389d062880089723446c3a2020968328ec9203285a9328ee9000f03eca67d0902006048010400d09),
(0x24581d00846449c14c2b0361b8ba2f0000000,0x4eaad5731cfa7e9c572fda09e79c122ae37a4162c8f6134dcaf694a8924c53ba0424370a9a830580d8c0903500008080604028180e128a0612904089e50306111644046063862048c42be01386111245044d03881048653458238622c0c06c9c70a42199ae024f07a42199ae02490786201a05238e190a21c0c06c9c70800c4280405cb40a001a300007),
(0x26481d0085844e417028c319a69b2f0000000,0x13aab55cc2639f8068ae078c0a27244f2bd60c16949d1ec250a8924c5291dc6e681c10e5c39220c4540202018100a060384a2808043910b1818e0806728a2694080806539212144c080468148e38e4188b201207504c390cf18251408220ce208166944a002d076800002),
(0x1024a0115081e449c14c2b0361e0b5ea0000000,0x15831cf67c8b5f33d3aae682355ee24fac1c6f447b09a70672bda0f1894a89ef0873c26352b078d8a42d209e02a2e1c10c30584206c605a3d9d0ece8853a6160002018100a0603a453b4c38b9e08245399af038318245389ed0b8908a4538ded038318245389ed0b81088a43984078e5108a238c8069a5108800c84564566388009d92144665a20209883a8ab920950d81699cb9000fc2c06004030400005),
(0x102620115081e449c14c2b0361e09dea0000000,0x54c3b2a19087d63440a2006c3530eca86421f58d1028601aa54c3b2a19087d63440a10068b530eca86421f58d10282019a54c3b2a19087d63440a00064b5831cf916ad5f33d3aae682355ee279ac1c6f493a3d84d350b95ed07514218ae784c6a560f1b1485a683c0545c380c0bcb01b18168f64e283a4000202018100c814ce38d2d7864188f2005a689484002452cb112588900762c4f1a24188e5201a694421006139146944a100720922651ca88082620ea1ae43142481c0f10e4818a1724ec1be405390ab28016840204),
(0x2c481d0085844e417028c319a63b2f0000000,0x98a76543201fac688137f800e75573098e7d3f00b81e313922795ec068ac11f2859395ec915128ca47740cb0f0821c1a872441d0c4542b010100c08050301c1f1109420148c42be033820112033c4d22820194e484a2232495b58a3b9e281e85b0e98988d902011205344f218a314080945460804c01da02b80003),
(0x2190117081e44e417028c319e0e6e80000000,0x9d1967d3f33a715ae078a31c2f246b01a29f5830540c269b95ed078c4a5ef088cb9e131a078d824540a8b88884231ece03500008080604028180e314e17c46e04243087209491600e314e310604944062d04509e34c640034040043c221a342acb6880008),
(0x2240117081e44e417028c319e0dbe80000000,0x13528cf67d3f0099d16ad703c6489e6034a4e8f50c1e10c51b0dcd038218e5083a3d8d4040604030201c4a451e42302019626138e490c329c809460208c429c60945e20820298e3945c2202029cc3945a22083118e094585088311cc094565082010ce4945453020110e39450530008c280001),
(0x102c20115081e449c14c2b0361e03dea0000000,0xab9967c8b5f33d3abf682355ee279ac1c6f48b49d1ec269b95ed078c4a544f78428e120f1b1485a784105470430c0bcb01b18168e04e283a1f2e900010180e9146e39a2f6820914677348f0c60914677340f0c60914666b88f0c60914666b80f0c6090c45534900c5c2003210d7161ca3146481c0f1064188a6201c79442188a7201a694421006129147944c882445206c2896100920962740cc900825a02a3322900825a02a3b2282567605a67aa462d004c8818bd40038110080002),
(0x3c481d0085844e417028c319a63b2b0000000,0x7a984365021f83561136408962a5d950c807eb08684cd020dab560c2639f005c0f18144d1aaf603462ab060b491ee5513dc6c521b8e0d4392221074462d0d07ccd6f010040a060383e220806539a048c8408064814d238a2080678148d30a4080a6189c79408609681c9265408589881c927540818402894d239201840539212888c3988f1024940c22040339a322bc4919e7620020b9228c50202515182022c0c683432b80004),
(0x2250117081e44e417028c319e0dae80000000,0x4e8cb3b9f4fcce9c70231c2f24f2bd80d158305a5166134e0d2850b95ed078c356111995316131a9583c58121b9a02a2e1c911083a231ec6a0001018100a060388308a26030a7908311972044276061048c41454538c33948180a510240089a82a4ce5240089a82a4ee5240089a82a46e5240089a82a48e5000e422ccb005221cba0f00007),
(0x102c80115081e449c14c2b0361e037ea0000000,0x18e7f4645af99eae5fb424a8d57b89e69f5838de88f6134e0ce57b41e312951355ef0873c241e3629104f0820a8b8701817961081b18168e0341a80008088802452ca8149862d414020492623142481c0f10e41009219627404c1009230e27404a0804329147944c825a770d667aa4003707685091be8b248050040008),
(0x2290117081e44e417028c319e0d6e80000000,0x4e8cb3b9f4fd38ad78a315ce1792355ec068c993eb047b09a70694285ed078c355ef088cb16131a078b02441340545c4442118f63500010100a0603a2220568328ec9082199720442761a9729f002d0590c43944178e5102400950d1a4ca70c53c84078e040a400950d1246a7000d41c0168c5221c880f00007),
(0x22c0117081e44e417028c319e0d3e80000000,0x4e8cb3b9f4fc028b56b81e3244f2bd80d14fac1a4c269c1a50a172bda0f186ac2232c584c681e361b904d02e1c11108463d8a8040403020180e080a66c85119dc0805239071514c0805231071514e9254b7404f1b1a9086452ca832589086452ca83a58310e5081e394440824a734511950003308b300168d0a2200006),
(0x22d0117081e44e417028c319e0d2e80000000,0x4ee793e9fa2d38ad703c55ce1794951a9e57b01a29f58305a5166134e0d2850b95ed078c355ef088cca98ae784c6a560f160d8a4121b904d015170e086442c21074462d1eda9729f002d0591686262f1354490e620df20c01128e621632040417928531ae13d60924569dc079a0909285396c03da2924459d8279a281948489a06056e904008d122a4c450401c8c451d212800f42ecc0041c42c522200007),
(0x63481d0085844e417028c31986cb2f0000000,0x55ab06131cf802e078c0a269e6034560c16923d62c269c1942917ba48a4772a1a086561c910b03a23168666066020080a060643816080c773c4d1ca20806728a269408080478148d30e46124a7a04919965924a7a04919d80806239a0594482887020249518208043798b1810e28410389d2698628410309b271c6080c438de5944452564849056344188855a8d003243988f182514082002f0eb26a902)]

private def rows18_31 : Rows := [
(0x66481d0085844e417028c319269b2f0000000,0xabd60c2639f005c0f18144d80d15849d1ed350bd922b36ac212477409e086392216074462d0ccfccc638300406040384a2b0804490cb1340e0822d21e1270de08087289e68c860808638de59444080478148d30e40808579c72144c90c4482cd10a9808043790b1818e28410389d2698628410209b271c6908655a8893b202040379c5229a2080468148e38e4390cf182514082002c0e6836602),
(0x2380117081e44e417028c319e0c7e80000000,0x2a61d950c843eb1a2051665039d196773e9f80516ad703c648af603453eb060b4940a16abde111962b9e131a161488254340b88639222108c7b150ac040403020140e080583e22080464446e22a40805119912510e080512195240ce0805219227418a0805228e27418883da7715668a646216a7a44e89240804690e253a88013408692cb68801b340006),
(0x2390117081e44e417028c319e0c6e80000000,0xa9876543210fac6881461940e773c9f4fd169c56b81e28c57385e52546abd80d14fac182d247a8184d372bda0f187bc22332a73c26352b078b06c5209104a8680a8b870431c910b0841d118b47b080583e225a58f5408d40e45a18f5448d48a4314f2005e3810483da7715668a645222c6b84958645222b7344960645222e5b02968a462d04509e34c64013e0842c880041cb2da2148ba0f0000a),
(0x122a80115081e449c14c2b0361e057ea0000000,0x1530eca86421f58d10290091918ccb3d45ab57ccf572fda11446abdc49f583d11ec269c1942f683bde111962c241e3634209b015170e0861817961081b18169fa3480a4c000203020140e20402644f21acc38cb010532680c39603919226bc280e4772425329a394d02064978066002452ca832620808c10d6689ca814ed30e4e7852494ce38d8d78208802452cc814981009208e27418a200511864c414c200512864c40cc080469106c29e201370e186cf0b4fdb381306),
(0x22a481d00846449c14c2b0361b85b2f0000000,0xa43b2c99507d62608a38248b530eca86421f58d1028e090ad5ab06131cfc02ad5f33d3cf371bd20b1693a3da6f67ba494652408dcd06a178c0b47b7ec387a3e2842e380202020140c0e0ad848a9e8024265a210120b3486a62200acc482143606209a05238e09061010a28c8d038202c8648454230833082079e51288331c207965110a21c0e0749a609e431d881ac519008b42a6bb26052dd9505),
(0x2490117081e44e417028c319e0b6e80000000,0x274659dcfa7e9c56a315ce1794951aaf603464c9f583062c8f6134e0d2872bda0ea2844658ae784c681e2c091e02a2e222107446380d408060403222205883a8ab90821c825345803a096396a335e390a43984178e510189829ee1a16690a138a408988d188238ca159a51004121640898e81800d020010f10a2e80005),
(0x24b0117081e44e417028c319e0b4e80000000,0x2773c9f4fc028b4e2b5c0f157b01a3264fac182d28b23d84d3834a1caf683c6252a26abde111962b9e131a958b06c5216904f02e1c10c72442c21074462d1c2096396a335e392285a9f213984698982dcf1a14690e520df21401130e411a321bc0b29c84a9f20442d61a84a9f20442e5820299b2124677082195723440c388219d9204426582010d122a4c45020195321388a3000e031840f0010700005),
(0x24d0117081e44e417028c319e0b2e80000000,0x9dcf27d3f45ab5c0f157385e5254f2bd80d14fac182d28b23d84d3834a1caf683ca544d57bc2232c573c26352b078b06c52090dc82780a8b870431c910b0841d118b4708258e5a8cd78e45a1898bc4d5124394837c830044c394268c80f13484a14c6b84f58244a14b7344f6024284046c8d1138e2840774851199a4a14e5b00f68a4188865c80909d810023448a93114003c0bb303c004ba2200006),
(0x1323209380a605601b03707fe5ed0d00000000,0x542e655a00040a1167b81e29e824564cf56a41e32e7743e4606e189710c5e1f95a190e8f8080c10128a061280e64113211004856c138656861280e4419321061280c441d3210201148341d323020220a26a5c71861014e444922312812ca07b20309004ac2c138656a51340e253dc4184100ce44492530622162703c2690622982081e482020114e444923302010ce444925302011648230c34820288e6411321820288c441d321820288e4419321800944c321984819d1c0a8c82743e0c4570b),
(0x160280115081e449c14c2b0361e0ffea0000000,0x51abdacc73d9f4fd16be67afda11446abdc4b047b09a70683bde10e70785486843d9c8683f5ec4a5a0001020321c0805119247514c20411288f258cc100912864740cc1009118647414c3046720211914462d04501e14ca2204e3882462ac4200e3886462ac4204c3882472b04200c3886472b0462d04501e1926262d004c48193d4310a71025178c200290d694bb3f503b380006),
(0x162280115081e449c14c2b0361e0d7ea0000000,0x146ae639ecfa7e8b67ab9a11446b893e8f6134e0d076abde111973c26340f1b1a02a430c0bd081b3d8d17a0001020180e0805119247514c20411288f258cc1023209903510e0804438e2b918a1009118647414c30467202119144310a71025178c22002628a3261c62002728a325986002b09699a52eece2480006),
(0x182e00115081e449c14c2b0361e01fea0000000,0xab98ccb3d9f51916ad5f33da11457bcd60e37a4591ec269c1942e57b355eea3078d8f0b60a8b870430c0bcb01b1816868f05a800080805030e62c0814c9e018e5340814c9e018c53c0814c9e01841180a451e323020188a451e323020244e2629661a202050b1a852602010cc551e2920a3388c1692500020244c25c98718c538d302380f9000c82da96a19db1ecf69c3bb4695b40610b),
(0x1e00c01d00846449c14c2b0361b8ff2f0000000,0x1134eca86403f5843426f0160946ad573098ebc0102ab57ccf89a3d22f7739dc5c2f181804e3b01020321c0806539211908c20411194f2588c080659105181cc0804428d67640c0804531071830e080911896661ca0804539871848862d24501e14422204e2882461aca080e4189668c8a204c2882471b0a080c4189878c8a31047281f190c2011b0d6310c02),
(0x1e20c01d00846449c14c2b0361b8f32f0000000,0x146ad5730cf8020556af99f134f23d84d383395ed1848b561092629dd02410a9a85e303009e960203020180e2840289872810e080453921150cc0806539211908c08045392111acc08045312111b0e31047281f190c20804539071848c002707698176303004),
(0x10272087808e05c01e0361f07c01f1f0000000,0x599fd080203038442f6367b81e3058b49da9078c4a9cf0c8ecb8746e1da18787d6b810140e0024e6b16a1041104043955258cc1040a30d92594818880399455c8218880315475c821040a28db259c818880395465c820804a7306822da20ca67c81109e00804520d87928c00210a00),
(0x5078313085844e417028c319a0ece80000000,0x55ab1722b9867c014e2b5c0f18123580d15849d40c269ca164e57b3ddce36290b65a2e35110b0841d118b47b12140c8c76c0080c0c0b07c44250804ca3310e28865000c43942088e4f102019945238e2902019d45234c2902023ca64492238202192f138689020215e7134669020110a341e4a30201288392506282011945238e3902011d45234c39020289aa3206e9000d430fea5c0003),
(0x515831c0846449c14c2b036190e3e20000000,0x546ad582b9867d3f45af99eae5fb413ce279c113ee37a28162e57b355ef0862b9e120f200dc5c382b0605e584206c605a3d8f46a503b0100c08010281c250804cc3394828864f00c1048a364604382021ca259a4a18622192f0382890402482541d433000e414070648fab80005),
(0x534831c0846449c14c2b036190e3c30000000,0x2ad582b98c02ad5f33e489e57b8a089f71bd140b148395ecd57bc218ae7201986e2e1c0bcb0302d0f46a50020181002060942013080c33962494043041128d92810e0805230cb1510e08087289669286188864bcae022420869281ea4182002e062cea223ead646b306),
(0x51583540846449c14c2b036190abaa0000000,0x55ab05730cfa7e8b5f33d5cbf682be08e37a41540b172bd944f77383cee371c1a830584206c605a240f46a8002020180a07094201328c0191c5121a01840591c5121a008087289669286308834bc0e0a242002a38992598a002f050d4070648fab80006),
(0x53483540846449c14c2b036190ab8b0000000,0xab560ae619f4feb20156af99f2457c11c6f482a8162d348395eca27bca9ce372a0b8702f2c210605a240d5000404030040e1840589c5221a00806481cd2144a308834bcae02242040a1897261ca002c04134071508f64415acc0008),
(0x3130117081e44e417028c319e0ece80000000,0x32cfc02674e2b5c0f146abd80d1932c182d250309a6e57b41e30f784465cf098d4285a2e1c10c72442c0e88c5a38139783f63b60040403028180e30c4594490030e3146481c4f04640824a73449195048025534901a1c894e66bc4e1ca0894c773c4d1ca09086452ca80c580804438e49414c188c4395819440188e43156194400824e4a0ad31140824d4a0ae39140809219507488c08044548a930d000340e6a86202),
(0x3150117081e44e417028c319e0eae80000000,0x1967e674e2b5c0f1462b9c2f24f2bd80d158305a4a06134e0ce57b41e30f784465cf098d42824370a8e086392216074462d1c09cbc1a800040404028180e3142394410138e3146481c2f046462d4340a048a6483a2c2bd49934c8362b2bd49938e90405534511a1c30c2289c10248a30c2728250890462d2a222121bc44886452ca8041828c27302508904814c773c4d1a6228c26382508904814e66bc4e1a6290405534911a1c284d200a2770c831427182508904284c038dc49444284e030da49444188920056661ca1009219507484c00371542c6202),
(0x5070117081e44e417028c319e0ffe80000000,0x1530eca86421f58d10293c0701967d430099dc0f168ac182d247b09a6e57b41daaf7844658ae78d42886392c0e8b41e301c8fc4e7822d98ce03020140c070acc538c418123200c3216470404188c3394418123200c3394208123210a321a470404188a43984178e3202277920558e4d30a321e460404188a431c4178e3202267920560e4e3a0f49dc6595ac88c51920713c1288c5192070bc1288a331c208123210a3398208123210e41c44593d6030c41c44593d803883308e5606510083388c55865100a033c2281dc3220f69dc559a4989cd9152f0442882277920548d6d32267920548d8e38c538df10242480e530df1024248004b46ad26aacb03),
(0x21a405230866449c14c2b036198ff580000000,0x3134a8ec461f356020c340249544a9bb020f3660984a1208b57ac14cc73f00a2d7ccf92236091571bd20ab16145decf7493161236409585e303dbf61c3d26330c42a2844804040302018100e094502b20406530f212e230ce2285e4848008086530f212e262e29082087914188e6081e5848808066910ac38a2188c773c8d04a0080669104c29e20804441c6b316492145581c76b0228872381c869829214b7340f0952080443959232061888081c2f2c8c02310eb4dab02)]

private def rows18_32 : Rows := [
(0x7050117081e44e417028c319e0fae80000000,0x146d73f33bc518ae70bc93cc058305a4c269c19caf683c61aaf7844658ae7850485c431c911083a231ecc07227338000203028180e0f8882016284d110dc79008284f200a24698620c228980c396420cd210227614228cc7102048c82900226a0a93394900226a0a93b9420c4638651600a20c4730651580a9090450163624200330a6890b0f06242886b500008),
(0x7070117081e44e417028c319e0f8e80000000,0x32cfa840133a71c0f168ac182d247b09a6e57b41e30f784465cf098d4286f0b8e10c72442c0e88c5a301c8fc4e7831db00202018100a06038c3216511400c3883115923c40b3083115723440c38a331c418123200a321a470404188a321e460404188c520de70c04088c520de70402288833484089d8508c5192070bc4088c51920703c22882074948288cd48206c948288ee4a424114058d890800c839aa006d52e83c05),
(0xa8c0117081e44e417028c319e073e80000000,0x167895430a2fab88114a10926a61d950c843eb1a205284229ac19677410099d16ad703c53caf68a7d60d247b4e0d2872bda30f784465cf098d0b06c37208b870432c0e88c5a3d8c8e2dc3242c040403020140c290c7081e39444080859444e1a0c080a7311a3944428411111b271cc62a481adc98c040804e2155140cc1889200587598a188e42816692420808231507944690c47524d02b16188876480909969086a5a40809d802340c2e80102),
(0x21a407230866449c14c2b036198dc580000000,0x14fac14cc74200a2d38be67c911af3823d162c269a85ecd57ba498a2c40be424682b3a9f62f2c0c1facc968098e0403020140c0e0ac62216060382790206112a144c85820230665496588202458a32472582019a44130a78820111071acc591800c50923cca5820148c32c5072020114e39250430c2191f02c80e382029d2822c4a9020218e28c9832800bc31ab01),
(0x602c05230866449c14c2b036198ffdc0000000,0x2af5831994020545af99f0458a41ef089539e132b16198ac2f8f0c21c4c6618a240204064382815818c3111f02c80e3a200910a324ec5820230e654965888101d4b3484c882021d4b3484c88810194c3c84b88202194c3c84b8820230e653d658820214e2921433020119641c4a760202446251d65318b44541791320081018a28c98719685240c93da1882021ca28c9661800903d0c699ac03),
(0xa980117081e44e417028c319e067e80000000,0x659d804ce8b56b81e28d57b01a3264fb4a2ca069c19caf683c61ab088ca8e131a160d8a4412a0b870431c918b47b191c5b83f010100c080503041044654494430208b9482a4c2684104485549033221009c82c8cd50201448553903302014465439443221009a82c8ce5083388a059a4908201164389cca22477920548d6d302029cc269251188311d92024265800cc300101),
(0x602c07230866449c14c2b036198dcdc0000000,0x562e46300814228b5f33e08b16134d20d56283cccea179621b1e1816a1c7e66336580204028321c098582021cc3596321020218e36163210009458b5250105600c58823cea48202446251d65302021d4b3204c88202194c3a04b88622160603827902042a2b2924960009424fb3e9ac03),
(0x612c07230866449c14c2b036198dcd00000000,0x29f7229994020545af99e8d822c584d350b55eec5161018cd785048d056753ec5e588f0c0b47b873325abd01018100a060383825140ac6231dcf23412802021cc3596321020218e3616321020230e65496589600c50923cea602011105348e91820148e41c505302011105328e390204494913065582021ca28c9661800c028fb3e9ac03),
(0x181c0117081e44e417028c319e0ffe80000000,0x9a4320876158d7d481499808eb0659d804ce8b56b81e3167b41e30d5844658b098d0b06c2e1c210f631380c8e29b5e808140c070ac20299b114867702029dd11486668202988371e3210c538c208125110c53902078e511020134c5445443820298e37122d1020298e470e2d1020138e544544302029cc36922e102029cc468e2e10202986271e3220202988271e3218201446541d4431cd8a4207aa054148934205c522722531e090342e7820298828c9c7182029c828c9a61804904c3c01),
(0x8107072c087044e417028c31986d3d00000000,0x14fab560c263ad80516e078a7980d147305a4b16134e52f7844a9cf091619882382b0e4883a230f4fc50968100c0a01040321c0f888261608082818af1c8e0808281caf1c8c28028389c9698628028309a971c610403399122bc850d228aca4449828c482013251823040728df280880804628df23a080804728de692080804628de79208080433990593c800310c00),
(0x1a1c0117081e44e417028c319e0e3e80000000,0x659dd00026745ab5c0f146a795eb08b23dcaf683c61aaf7844658ae784c681e3629105d2fa170e1087b189c064714d808080604028180e284066c45219dc314e30820494440804d31511510e080a638dc48b44080a6391c38b440804e39511510c080a730da48b84080a7311a38b841888628187924290864524c83b1690864624080a9600310b42c3c1890a004ba06),
(0x814507230864449c14c2b036198dc980000000,0x1530eca86421f58d102964142d3ead722998538be67a317ed092a35c4f371bd24eb16134d42e57b245aaf762b9e132b1b198ee2d0a958302f2c06c605a44330ed150000814100c870261618880818af0c8e1888081caf0c8c08086530e812e4580324248f3a98400265a4af12980809210d47594c505208aca4449828869301a871c2284082093250cc204b210d47880c100c7285e49206100c3285e79208080a64a08c12a401370d00),
(0x65030117081e44e417028c319e0ffe80000000,0x2690c821d85635f52051602c49a876543210fac688145808e0a33ea1804ce8d57b01a2b060b4a2c8f83395ecf784465ce361c10c72442c0e88c5a301381e0403020140c20c51094f2580c28cc7082048c84290c7081e38c8418885302279302188910816661ca20c4638232614230ce5082048c8420ce2081668c8a20cc2081878c8a20c47644090996188865c40909d8208665c40909d820c465c40909d8188e4081668c8a188c4081878c8a31227189207b0a208e3081668c8a208c3081878c8a30e2720920830a18886081878c8a0226143ded7b583ab49aa06),
(0x67030117081e44e417028c319e0fce80000000,0xa33e9f804ce9c46abd80d158305a48f6134dcaf683c61ef088cb9e142d1c10c7244420e88c5a3d980e44ea5808080604028180e28cc7082048c84290c7081e38c8418886285878c801881229031518e18886081878c8a002e05229a22243a3dd0b0f062b5d0a0c1aa0c),
(0x2110134081e44e417028c319e0eecb0000000,0x26a519c98e7d3f4e44d5ce1794524a8d57b01a32658305a51693a3d40c269a41cb076abde111962b9e131a1b14824540a8e488841d118f63501018180e1047121547900c18440898902c8e0807229147808c1888638651600a0807228a075188314871865178040036064381c110874340006),
(0x5e083c40846449c14c2b0360383b1b0000000,0x54c3b2a19087d63440a64042b56ac15cc60156af99f2446a79c4e382b09a70648395eca259bddce36330dd042e3c8bcb0302d1f86a3f02038040808065890d238a018406810523c4a39849281ea40c24886e39a28681e080a620d479404012905b1407066b80ec5e06),
(0x5c483d0085844e417028c318262f2b0000000,0x14c0a1b2d387c53a20a64043351ab560ae619f805c0f18123580d160b4940c272a8967091b149046a418e488841d118627e28190100c0700814250804c2019205348e2882019e05234c2902010e45244c780202986271e502062310e56064a0062390c55864a002011203344f229421b0e68216590e61488053d030804ac25a02b80003),
(0x2310134081e44e417028c319e0cecb0000000,0x4e6746332cf67d3f4e2b5c0f189ab9c2f28a2355ec068c9960c16949d1ea08324143076abde111995315cf098d4ac6c5233048a8680a8b87244420e88c7b00008080604028180e1840694051228e1844694410228e0807220a0651ca0807228a0651c8188865c81109d893c855a0cd3b12003f060050e07044148874340008),
(0x2450134081e44e417028c319e0bacb0000000,0x1399d18e7b3e4e2b5e2ae70bca4a8d4f305a51693a3d850694241caf651316132b1b19824373c0545c3922210742b010100c080503a000994e3a46d9061390c0896501083388a159a51016863d49236229000bc110eb6044434014181c1480009),
(0x2510134081e44e417028c319e0aecb0000000,0x2733a31cf67c9c56b81e31357385e51492a3580d193305a52747a8184d3832420ea284316132b2919824543c0545c3922210745a1580808060402a000994e3a46d9061388c0896502062390a159a5101e963968336049000d010444350e0041c1480007),
(0x2680134081e44e417028c319e097cb0000000,0x2733a31cf67d4100ab5c0f189c911ad14fa3d20a151316132b1b148cc683c0b87044420e88c2b01010100a060382038c8281a512820388c389650202020e47140b1302011e438c08a3020148648994729885a9f213a24488238c2059a51282011243898ea2800a022d90040003),
(0x1c23209380a605601b0371e87a02f2f0000000,0xb995e8001028442ecf703c6091593391ead483bde32e784ba9f630370c50c322f0fdaf0a8747c0406040301c251406461014e4549623020228a26adc71840094e452163304100ce4549653020288e65116c1a2431dc81347248622162703c2690622982081e4a20201164a230c35820288c451d721820288e4519721820114e4549633000a83027329f21312527f3a07),
(0x2c40134081e44e417028c319e03bcb0000000,0x1530eca86421f58d1029bb20194d1c3aa300ebe344070e0817399d18ccb3d9f50802ad703c6272446a7982d28b23d84d348395eca2518d8cc373c2085c381c9107446140ac040403020140c070583e22080662920794440806439a2594040807131152808a080672921234440806539a322404023105b600002),
(0x2160135081e449c14c2b0361e0e9ca0000000,0x274659ecfa7e6756af99e9d572fda09e713cd60e37a4591ea06134dcaf683bde111973c26340f1b0b46e151710c5e84181ec540001018100a06038a3119b20442770600c8e51454430600c8c51454438a0148e32450130a0148c32450138c3384a08125110c53906078a510800d01dad0982daec100340007)]

private def rows18_33 : Rows := [
(0x102490134081e44e417028c319e0b6cb0000000,0x54c3b2a19087d63440a7806a3530eca86421f58d1029c0198c0d39a2b1486f2b440a08064a6332cf938ad703c55ce1794511ac068a7d60c16923d84d383241caf683a89ef0873c26352b1b148cc12209e02a2e1c10c72442c21074462d1ec683574800040403020140c284f200a26690662d4388a044c90941a7701667a82945a179d4472ca94143681875b822902689c0f18a4080e530da494042082389c0b3164208676481109962904689c0f18649088c8a06a31562087209591598e180d211207484a90d865244022e0033d0e071af6b8520040006),
(0x2180135081e449c14c2b0361e0e7ca0000000,0x13528cfe826756af99f24572fda12546b89e7264fb8d410648395ed1984948825421961085a3d8a86a0001010140c080512154790cc30467282518104314871025178c228866382517102288673025169020808638a5160ca0808730a5158ca08043315479448100853865140cc002909a580002),
(0x102c10134081e44e417028c319e03ecb0000000,0xa68d521d80759c868383040aac18e7c9c56b81e2ae70bca292546b01a2b060b4a2d2747b09a70648395ed07513de10a373c246c5233048f0820a8b8863922161083a2316868355b000040403020141662d4340a0492621889138592598a188913057261ca18492018b0888e18886285879440188815c4ca03248888342caa0c988002e3994968e4919e7724802b20013c096bd0f6b81c0040006),
(0x102c80134081e44e417028c319e037cb0000000,0x1530eca86421f58d102a1b201d5cc6659f0055ae078c4e488d57b01a29f58305a48f6134d20e57b41d450851c246c5233104f082170e08858420e88c5a138a96ae87c8080806060382c1f110ae5069dc0599ea0a5050da061d6e0a5050dc05998d082021e251b4c290202988271e51182010ca451e513020289b13286e92441156833cec8a42232281a8c55a4222e281a8e5624679d8928c8e80c33c802815212004e4310f0040003),
(0x2190135081e449c14c2b0361e0e6ca0000000,0x9d196773e9fa715acf572fda11446b89e7264fac1e9165034d20e57b41e52d57bc2232e784c6a560f1b14824410a8e0302f4206c607b1a800040404028180e89447434cf0ba41041239471510c314e4105e394409008142c6a32589008142c6a3a58304e328a0494409008142c6a12584a16a7c80e611a003808ae402014100340006),
(0x21a0135081e449c14c2b0361e0e5ca0000000,0x4e8cb3b9f50116ad5f33d3abf682bdc4f39327e2ca069c19caf683ca5ef088cb9e131a079485a412a0545c2f420c0f62a01020180e888a06a0ca3ba41003229871510e100a4399039442314e4101e3944262d24505e04424002f0565c01440260b40006),
(0x106090134081e44e417028c319e0f6cb0000000,0xa357b598e7ef157385e51446b01a29f60b4e0c9083b56103629198242e1c0e5083a231ecc03467000100a0f88850160807229147808c080d2189c78148284d1189c790083045200c90894e284f100a4668c830467908118148800236a8c93ba4290c7181e28c822086638651600a2086730651580a002a0a6b844b680004),
(0x1060b0134081e44e417028c319e0f4cb0000000,0x15732cf803464e381e28d57b0182d247b0a0c9083b55ef088cb15cf1a1b148cc1220c2c703922160745a301f8fef049b1db0cc0102061040464c94438c51124703c2388c51124703c6188c41164703c61886104086549223a2f230a65b9079020394c36925010821997204427620100da9348ee502080e464894e38600c08653d223920099ae1bc8a812009dcd1bc8a820100dc93c8cd5082195723440c3a4220d0b2a83160a41446693d003800bc45b04340103),
(0x2150147081e449c14c2b0361e0eab80000000,0x9d1967b3e9f99d169c56af99e8c5fb413ce279b8de91693a8184d38345dcaf683c61ef089539e131a9583c58121b9502a2e218605e840d8c0e03500008080604028180e28ce66c48e0424290f20820678c4900225a0893b14900225a0891b14003c04004060f4bc1540504c0d6c4000a),
(0x2190147081e449c14c2b0361e0e6b80000000,0x9d196773e9fa2d38be67a315cbf682bdc4f39327dc6f48b28184d383395ed078c245aaf7844a9cf098d4ac1e2c1b04882540a8b8302f4206c60701a800040403020140e894e2834ce0be45a58a7c00d41249002442c6932989002442c491a98003c040043d6c8552380504c08034000a),
(0x21c0147081e449c14c2b0361e0e3b80000000,0x13a32cee7d3f0099d16ad5f33e489e713cd3eb071bd22ca08345dcaf683c6122d584c6a562c1b0dc8254170e0b0842d1c0540202018100a060382031d1122c4c9020148e51c54432431154d240c970209298b144644000cc1001018bc24ebdb6c0007),
(0x122830134081e44e417028c319e07ccb0000000,0x55ccb3d9f80538ad78a355ec068ac182d28b23d8506483960ef784466123629209b0151c0e48858420e88c5a7e9397a9385c3804083841028d32688c20c510957261cc20c45644f202cc48023728ec236048026538ec136048026538ec23600806730a4981488040772472329a8886452cc82c9820865644f202cc208b100e4c404c002f0b6c1b36b844b700106),
(0x2210147081e449c14c2b0361e0deb80000000,0x9a9467b3e33a717c8c573424a8d57bce4cb071bd24ec269c19430748b55eec573c241e123405486182c21036351f8080806040306209626038e4908329cc1946001062298e1945c0206229cc1945a02081018e294585188101cc294565184100ce4945453041018e3945052000b822b5ad00003),
(0x2230147081e449c14c2b0361e0dcb80000000,0x9d196773d9f005169c56af99eaf713ce4cb071bd22d276141a2ee57b46122d57bc2254c573c26342c169a05c430c16108301f808080604032221994e3a08d91889242072de65169429f20402c6948924206b1c25800c8129c004460183d034552f00009),
(0x2250147081e449c14c2b0361e0dab80000000,0x274659dcf67c8b4e2b57ccf462b97ed04f389e6b071bd22cc269c1a2f2850b95ed186abde112a62b9e131a9583c6c121b9a02a430c161081b180d4000202018100a0603a243acc1831e39083316270404190a43c820819e31128531ae03d62912852dcd03d8290201486441d462a4250d2d014287000f01c06118016c4136d00d0080009),
(0x24a0145081e449c14c2b0361e0b5ba0000000,0x154b43aa1886be344071f0161399d18ccb3ea022d5abe67a755cd046abde69f583d22cc269c1a2f2872bda0e91513558b098d4ac1e363b904f01517060b0840d8c0e000010100c08050301c25290e1102069446290e018626940428872010d1704e1003221471518e1025119504518e1025109105518e1865011524518e200e2906262ac6013908010010dc030400006),
(0x2290147081e449c14c2b0361e0d6b80000000,0x13a32cee7c6745a715abe67a315cbf682355ee279a7dc6f46134e0d2850b95ed0748b56112a62b9e131a9583c5812209a02a2e0c161081b180d4000202018100a0603a243860b3304f90c21c8242c5c03a451b4874bdc0824328a0d028c972432892d3a810724328a0d028297000ec1801009b102006034552f00009),
(0x2540145081e449c14c2b0361e0abba0000000,0x1399d18e7b3e9fa2d5abe922b97ed08a4953cb071bd22d275030a0d1772bda0f1848c218b09078d86e543c0545c430c21036303800004080603861290e081a51106104485542423a42338e3435202928729ec12da69000cc1111016c6b0c0005),
(0x164030134081e44e417028c319e0ffcb0000000,0x1350eca86421f58d102a101644d43b2a19087d63440a6c058851ab98e8401bea3560c16923e0c9072bde10e71b1987039220e88c4e0a8100c08050301c190e09483144253c9603062214c089e4c08c301ca28464120622442059987298b4092490d4f88833882059a32288238c2059a3228833082061e32288230c2061e3228201c8828194728c33c4028152120088c2cf743ad60ead7436d2b62da09),
(0x2580145081e449c14c2b0361e0a7ba0000000,0x2733a31cfa7e8b56b3e48ae5fb424a8d57bce4c9f71bd22ca06134e0d1772bda0e915139e131a079dc82543c0545c1817a103630380ac000202028a138c4081a5122200898a3a0ab90a23c82069a232000d00d9b5fadd014016680007),
(0x166030134081e44e417028c319e0fccb0000000,0x28d5cc73e9f805388d57b01a2b060b4a2c8f72bda0ef784465cf098d0d8a466168e0863922210747b2752c04040302083144253c96030c301ca2846412000a808f76cd0eb583a6b81c2284422430b68010d),
(0x2340147081e449c14c2b0361e0cbb80000000,0x9d196773d9f00516ad5f33e489e712c1c6f48b2820d1750b9630d584315cf098d0b06c372a1a070432c210605a15008080604028180e080c34448a13240807211227518a080648984c29e46a5c883c4b5164725af520ac80a40805219107518a0030060043d2f04624cb868c0008),
(0x2850145081e449c14c2b0361e07aba0000000,0x2733a319967b3e9fa2d38ae5fb42292546abd60e37a45a4ec269c1a2f2872bda0e916ac2254a362c26340f1b1dc24820a8b88618179603670140ac040604028180e18487316029440184863962294001841221450518e290c7185e2944028cc2205c79440204c3902272b04928025a02d1b12003a070040002),
(0x2350147081e449c14c2b0361e0cab80000000,0x2773c9ecf9169c56af99e8c572fda09e57b89e6b071bd22d2750309a7068ba85caf683c6122d57bc2254c573c26352b078b06c77090dca8680a8b870430c0bcb0840d8c0b47b5a58a7c00d41248a18e5a8cd78646222b73c2951a4394668484f03484a14c6b80f58a44a14b7340f60a4290f20820678c4003e0724db40043d020bc11855b6c0d68c000c)]

private def rows18_34 : Rows := [
(0x2860145081e449c14c2b0361e079ba0000000,0x552d0ea8621af8d101c9c0184e674639ecfa7e8b56af99e9d572353caf5838de91693b09a7068bb95ed1894a4610a384c686c77168dd041521860b01b181c0000202018100a0603883280e189a50108329cc080a5108800c8653c56230803482289d8328a300a260b8e490813c8028196328a308a07034c4924852dc903d82688030e4189cac1004d42403010010dc0005),
(0x23a0135081e449c14c2b0361e0c5ca0000000,0x29e25950c483e41d305460505a8796543102f90ae11514182aa61d950c843eb1a2054483309dcf27d3f45ab57ccf922755cbf684515ee279c993eb071bd22c8f50309a70672bda0ed58446654c584c6a560f1b148cc2d20950d015170e0861817961081b18168f61009894502b5a1914bc0d512473505509e34c647352550de24424735024962353e44a1ee5b0aa692462d24505e0442462d004922153e45222d62c49702410246186243a8a10246292213a0618646292003a4403400b441ad006bb00c0202010034000a),
(0x2390147081e449c14c2b0361e0c6b80000000,0x2773c9f2717ccf462b97ed092abdc4f39327d60e37a45940c28345d42e583c6122d57bc2254c573c26340f160d8ee1220950d015170e086182c21036302d1ed69629f003504922850981699cb91888adcf0a54690a419a1203c2938413486441e2029488b1ae0a56291488adcd0a5829242719a341e2a2800e020930043d11805022db0340009),
(0x2940145081e449c14c2b0361e06bba0000000,0x2733a31cf67e8b56b3e48ae5fb42288d4f389e6e37a45940c28bb95ed0748c2254a36283c6c372a2082a2e218605e1b181c0560001018100a0603861290c081e5112200996c1a0aa90a300a26238e190201964289cca224852dc903d826820310a361e511000d019044440003),
(0x2450135081e449c14c2b0361e0baca0000000,0x9d4ee7b3e4e2b59eae684513caf713cd60e37a4591ed383241caf683ca544d57bc2232c573c26352b078d824373c0545c430c0bd081b180d568629f1035249128531ae03d6290a33888169a5101285396c13da091494358b141c09061398a480a510000c81812a303700d060400007),
(0x2490147081e449c14c2b0361e0b6b80000000,0x9d196773e9fa2d38cf462b97ed057b89e69f5838de8c28345e50e57b41e30a26ab9e131a9583c5812209e02a2e0c161081b181c06a0002018100a06038e4285f11ac109128629ee0356690a238c8169a510240099482246b6000d810461888e004081540007),
(0x2460135081e449c14c2b0361e0b9ca0000000,0x13a32cee7b3e56af99f244eab93caf713cd60e37a23d84d3834a1caf683ca5451962b9e131a078d85a373c0545c4317a103630150100c0c89005620ef1ae42003228cd1608e200628942831e48258e5a8cd7864290e6181e29442721af524ac88a428ce2201a694426216a7c80e8912200e3906262ac40031090103700c010400006),
(0x2c20145081e449c14c2b0361e03dba0000000,0x1399d18e7b3e9fa2d5abe4eafda11446abe4cb071bd24ec269c19caf683c6122a28428e120f1b1dcf0821710c5e580d8c0e02815800040403020140e20ca110207944c188a06c4ca0ba4202513096361ca188a6201c7944220412194d0608e204e3902062ac410064906272a8c00350701003b740004),
(0x2540147081e449c14c2b0361e0abb80000000,0x9d196773d9f4fc028b56af99f2446a795ee271bd22d2750309a70672c1e31295135610e784c6a562c1b0dca8781c10c30584206cb47015008080604028180e88cb28340a09dc0807231147888a08092194d1608e4a1cd63c4b51a4625f04388a59a40038050044624db10080006),
(0x2580147081e449c14c2b0361e0a7b80000000,0x9d196773d9f4fc028b56af99f2446abdc4f39327de91650309a6e57b46144d562b9e131a9583cee543c0b8865842168e02a010100c08050302011d111ac8a90201448544946382014883899072a4479a0748d8b29897c10e229669000c8140166c3d6680005),
(0x2610147081e449c14c2b0361e09eb80000000,0x13a32cee7b3e45a717cae5fb424aaf713ce4cb071bd22d276134e2ea172c1e30915139e131a078b06c12341e02a2e21860b0840d8c06a040302a22185ca3a08d912862dcf0354690833944181a510128629ee0356690623948169a51024009948224ab6000cc18011183d1540005),
(0x2560135081e449c14c2b0361e0a9ca0000000,0x13b9e4f67c8b56af99f244eab97ed08a2795ee279ac1c6f48b49d40c269c19caf683ca544d57bc2232c573c26352b078d8a466168dca8780a8b870430c0bcb0840d8c0b47b28cf2201a688825a1914bc0d5124204d200d27608a28cf2081a68888721af524ac88a46a1cf524ab88a428c406c8d10b8e28c4774811099a6216a7a40e8924204065c84919d85a1898a88d78248258e5a8cd7864204d218987480a3064320a003a4a003d0e6b40102037034030400008),
(0x2650147081e449c14c2b0361e09ab80000000,0x4ee793d9f22d7ccf572fda1254f389e6b071bd22d276134e2f2872bda0f1848a89aaf784315cf098d4ac1e2c1b1dc2437341e02a2e1c10c302f2c21036302d1eda9729f012d0591aa7221112d2390e32163203441812862dcf0354690e419a120bc1129285304e5980d90a2199b20242771285380c6984b91285358b13dc0908100d723444c3800e4283d0040003),
(0x2580135081e449c14c2b0361e0a7ca0000000,0x13a32cee7b4145ab57ccf922b97ed046abdc4f39327dc7165030a0c9072bda52a26ab15cf098d03ca4543c0b886584206c605a15020180e8802a2896861e4100a4385069446625eb7408a41a47260d63c6851a47a58b7408d41a4003105b799b0057e6680006),
(0x2590135081e449c14c2b0361e0a6ca0000000,0x2773c9f22d38be67ab97ed08a4951aaf713ce4cb071bd22c8f50309a70648395ed2951355ef088cb15cf098d4ac1e362919824412a1e02a2e1c10c302f2c21036302d1ed897add02290692286a9f2131c559e962dd02350690a23c80169a2321a8729f212e2548a2185b23440e38a219dd20442669684a9f2045846880099721246761c9831aa321e39209731aa32de390803482249d832880348e261521188090ca2484c83800f03801010020480d00c0007),
(0x2740147081e449c14c2b0361e08bb80000000,0x2773c9ecf802ad5f33e488d57b89e6b071bd22d2750309a7068ba85caf683a89aaf784315cf098d4ac58363b8dca8683c0b870431796108302d1ed897b9703290491287358f12d4690a430df21400939c84b1aa345e2912873d4d32d8290a2199b2024277168531b203c3148201923212caa382011d523448818a2191d23a40d3000d028f924c010f4086c40007),
(0x2890147081e449c14c2b0361e076b80000000,0x9d196773e9fa715abe67a317ed092a355ee279c993ee37a45984d38345dcaf683c6122d57bc2254a362c26340f1604882820a8b8302f2c06c60701a80004040302a2850981699cb90413486441e202a096adca3b1e391a982dca3a1e390a230c8171e5101a9829eb1a1c79000e818010f48e04c061180d1540009),
(0x2580154081e449c14c2b0361e0a7ab0000000,0x55306aec821f4ad101a38441ce6746332cf67d3f00ab57ccf89c911a9f71bd11ea069c19cb0748a89ab0862b9e131a958d8a47720950f02e1c161085a380a0560204028180e0806594051228e0804594470228e08092114d160ce0805219227514c0806281491348e013305005992519b6680006),
(0x1028a0145081e449c14c2b0361e075ba0000000,0xaa5a1d50c435f1a203978030319967e8b56b3d3aae5fa355ee279a7d60e37a309a7068bca1caf683c6252916abde10a362b9e120f1b1dc5a41410545c38218605e584206c605a38188c90a85800040403020140c070965068de7511cb2a50585e75158d2251601e65156e2251709e6511ac28a3148e1741a620a21c8c06c5c72081048e36416628800c8c25c58728a419a0703c4190a409a0703c4390a411e260bc6090a401e260bc629080099721446760a200e260b8e490800c8a25c5873240509880986b88a308a07034c49081048a3641663a4150d6901c4c8005084d97004100343700c0007),
(0x2610154081e449c14c2b0361e09eab0000000,0x1399d18e7b3e4e2b57ccf89ab97ed08a4955ee279c9960e37a45a4e8f6134dcaf648a89aac584c6a56363b9a0f0151710c302f4206cb42b01020140c184e020a06944a188e5205a694400807220a0651ca0035031e81db7cb4240050040008),
(0x102980145081e449c14c2b0361e067ba0000000,0x9a073456218de505314400e52681d58d08637b014c53c0389a9876543210fac68815200e165a921c814c63cbd20528035890a74365281fa568813d00d52285d58d08277b014c4f8031c8a175634209dec4c814300c66069d950ca43eb1a205080315ac18e7e8b56af99eae5fb42292546abdc4f34fac1c6f450309a70672bda0f1848b554709078d8ee412a2082a2e1c10c302f2c21036302d1c06835000100c0806038203484361e2428201488551e233204385eb1b0a99040098e38a24520a3148e1741a62081048e3641662820248c25c58728a208e26238e090a308a07034c49020248455c587302010cc551e5122200896a320ac90403486489d0128a200e26238e190a419a0703c4190a314824741a63820e84197b74050040005),
(0x2940154081e449c14c2b0361e06bab0000000,0x1399d18e7b3e9f8055abe67c4e488d4f38960e37a45a4e8f6134dcaf648b56112a51b163436291dc6e821c10c5e582d1c0560204028a33082071e512020310a361e511000bc0929135900040005),
(0x2980154081e449c14c2b0361e067ab0000000,0x9cce8c73da00055abe67c4e488d79a7d1ea069b95ed0794a4546523b904a882170e05e580d968e02b01010100a0603820248453c56330201486489d453020148e38994520201164389cca21887b96932a2490a230c2071e512000a81b724bc940040005),
(0x2c10154081e449c14c2b0361e03eab0000000,0x2733a31cf67e9c56af99f13572fda11492b89e72671bd24e8f61395ed2948a8947098d0d8ee123c2082a2e21860b01b181c0500003020140c8002762c692aa4184a2382269408003202b7d9e004900740006)]

private def rows18_35 : Rows := [
(0x2c80154081e449c14c2b0361e037ab0000000,0x9cce8c73d9f8055abe67c4e488d4fb8e2c8f69c19caf683c6122a28428dce523b904f082170e030582d1c0500203028180e080a320a07944c080825c4ca1b240804490e272a8c28ce2081a69408002c041bc012d00004),
(0x10a920145081e449c14c2b0361e06dba0000000,0x1530eca86421f58d102a8212c54c3b2a19087d63440a98843957319967e8b56af99e9d573411aaf713cd60e37a45940d3833da0f1848bddcf09078d8ee54413e82a382186036303d8f094dc2737dd093010100c0805038e1240034c96228a300a460b8e488a300a46238e1886201a450b8e48a431154d3409172431154d34031706229cc0692510a0409d8b2bc724a040aca793d8348e4806454816f1a0191d89190aa58813c0435b9202a04385eb1b0b24a0921dcf0b56c28e42c0c1925e01840184c551e512062016510b88a3240619480888b88c2044239390428c20448393901288101d92124665808dc551101),
(0x2c80147081e449c14c2b0361e037b80000000,0x13a32cee7e0133a2d5abe67c911aaf7127dc6f48b309a7068bb95ed185128c5877209e1042e218bd08302d1c0540202018100a0603820111111acaa902014464449462820148e38990428e519a1213c0d20201124389caa3000bc14012f1b41bc0005),
(0x102a10154081e449c14c2b0361e05eab0000000,0x186521c8168e3caf0452803946914027853a71606f14a00d86b0639ea715abe572fda11446abdc4f35838de92747b09a70650b95ed0748b5546c51b148ee12342082a2e1c10c302f2c21036302d1ec683500010180e814e37b40e0a64890c17b04b1a249454170966634694143581c76b02188b2305b171c8188258980e3924188858980e38647a18b7488d89920236081cc546d401ac8050080008),
(0x106090154081e449c14c2b0361e0f6ab0000000,0xa357b598e7f424e2b97ed08a235c4f371bd11ec269c19caf683a45ef0873c24a477208b8701817a1036701a33800080c87050160807221547808c080f218966810a204d118987900a204f100a4658ca2845200cd0890e0807230a0551c82846790811818880023628e92ae42886638651700828867306516808621eb7488a8992002e0b03ae023854b7c0006),
(0x1060b0154081e449c14c2b0361e0f4ab0000000,0x7a95634281ddca8113a20986af7331cf8029c5f33d1aaf713cdc6f447b4e0ce57b46122d584315cf098d0d8ee41858e0305818168f6723f1d19c937d008140c3144491c0f18622904691c0f1862890c763c4b2a240820391d2252ca180302154f488e0808938d90598a08066909253a884802762c6f32a038cb0301a9788280403624f22ad428864748f1034c890cf920ab3898012e0cb841db7c0104),
(0x182300145081e449c14c2b0361e0cfba0000000,0xa35731cf67c8b56af99eae5fb411aaf712c1c6f48b28142916ac218b098d03c6c54340545c432c06c688a0000820144a61c94438201124351cb130400c4861c94538400c4a61c944386121cc0846451000a016e66dae5b92e3b8add4440009),
(0x182b00145081e449c14c2b0361e04fba0000000,0x32cf67cad5f33d5cbf684511ae279b8e2ca061395ec916abde10a36283c6c685b0545c38218605e584206c605a1a33800020403820188c551e3220e5240c14c9e018e42c0c14c9e01841180e6516322020188e65163220a43c0c14c9e01820228c25c58718622a8c06c5c70a049156909c6c7a093914b2b1ed0a093954d239eb18623142071e512041180e551a3220203106261e512a095b48f5164c38403482489d032840344e192904182011951230a39000b849a969d1103),
(0x10a830154081e449c14c2b0361e07cab0000000,0x2a61d950c843eb1a205604261a9876543210fac68815610896af7331cfc029c56b3d1aaf713cd60e37a4591ec269b960f1848b55cf091b148ee827d054705818168f63c251c5b84e5ea4e171001018140c3841020d32588a28c51091b271cc188869140e386228c44744f2034c90c45534d00c5c0807011649510e80407624722a960806728932818848023628ee32e028864744f2034c89882620ae1be43089100e4e404a080876484919960806730a12494802320e1cdb76d40104),
(0x122a80154081e449c14c2b0361e057ab0000000,0x2a61d950c843eb1a2055c1261a9876543210fac688155048c6e6639e8055abe67c4d1aaf713cd3eb07a23d84d383285ec916ac218b091b148ee826c0b870431796108302d1ec4f015ab1926b6010100c080603820112461b0e5882011a441b0e58a0519dcd0bc1248201b04484545302092cc48454562243324802c227a26209e80382c924519e0933c8e68a311dd2024266808d024bbb380103),
(0x60b0147081e449c14c2b0361e0f4b80000000,0xcb3ea1004ce8b4e2f99eaf713ce4c9f71bd22cc28345dcaf68c245aaf762b9e131a161dc5b1d17a10605a3f2647ee977008080604028180e290c379c500464290c794410089e0824b52089389830a51091c540ce4802442c6f2a98480265a06f2a9879ca46c00b3262480265a06f3a980804339649510c288c3391c194406224b081e989940824c5248b30d00824b5248c38d00807231147488a00320e0f6dbb84016c85506),
(0x60d0147081e449c14c2b0361e0f2b80000000,0x32cee846745af99e8c572fda08d4f3cd3ee37a309a70672c1e30916ab15cf098d03c58363b8486f1d0c0bcb0840d8c0b47b3f2646a00010100c0806038a430de70c01191cd8154378a2990a43bc2081a2311cd4c04a7c8a81a41019681c4ea6227291b00acd27a41019681c4aa62410110b1c4aa6081300e560e511081380c558e51124101968144ea624101968144aa6000d831b20045503),
(0x2c10135081e449c14c2b0361e03eca0000000,0xa9786543012f99aa015999032a61d950c843eb1a2056661249d196773d45a715acf572fda11446abdc4f3932c1c6f48b49d1ed383241caf683ca544d58446547098d03ca4123c2082a2e21860b01b180d45600030301c22188a16c4ca03a4184d2110f1800a825ec6acca71e462d04501e18a6410464902272a8c208a1902271a0c023806606a6678010200006),
(0x20b21a8084e443c11c2e03c1b0f4570000000,0x13a31d78029c56af99eaf603464c8e4fc15c8f58345e509094bde112a49101022d208b85e1b3d9707e0202018140c208c50822794061041019152594c804024a8d223160805019152594c082024a88c34966a1c578d478a640804628d8784880804690e07610a0029080240002),
(0x424c0147081e449c14c2b0361e0b3b80000000,0x32cee7c0133a2d5abe67a355ee24fac1c6c269c1a2ee57b41e3091513558ae784c681e363b8dc822e1c0bcb084758c0f67685808080604028180e290e3082069444204055c4d2130e0804b29111518e390b1181eb81822002730a295946914f010e2e785a6aa481b9698c0492142601a672c2188a66c80909dc0034090998c119b21540106),
(0x42640147081e449c14c2b0361e09bb80000000,0xcb3b9f004ce8b56af99e9e712c1c71693b09a7068ba85cb0748a89ab0873c26342c1b1dc6e68170e0862f2c211d6302d1eca0b68e008080604028180e0804b19111518e390ab181f18182835e7715638a64080649444b2a8e0808638d8594440805238d11518808043448912994915e66a4823c1c909066a4050a9c0036090980102),
(0x24c21a8084e443c11c2e03c1b0b3570000000,0x4eaae63af0068aad5f33e489e57b01a29f82b920d28482ca52a28424880661b904f02e1c060721b1d3f61d302e0a8040403020140e0805019152594c2040239612344620406396121446080453114794061041019152594c7a1ab724ec88e408050628d12496002f0784ea10240004),
(0x42680147081e449c14c2b0361e097b80000000,0x15832cec026745ab57ccf46abde7264fb8e2cc269c1a2ea183c61450873c26342c1b1dc8268170e0862f2c211d61b2d1ec7e0202020140e1041129112518e0822b520893898080511910b518e080512910b518e88402620923ad4884025a0923b140805119112518e0804490e263a8a394668484f034800310924db46940104),
(0x26421a8084e443c11c2e03c1b09b570000000,0x4eaae639ed7802ad5f33e489e57b01a28e82c9dc9069424142a249424cc811b9a0f02e1c060721b1d170540202018100a0707c2020cc289e50284104064549653020118e464a032881008e3848d12881018e384851282010e44344b0382011243346053841040a45c94731c86bd491b2259020114c451e501800b42aa00240003),
(0x3140135081e449c14c2b0361e0ebca0000000,0x538a33e9f99d16be67ab97ed08a279c4b071bd22ca083241caf694b55ef088cb15cf098d03c6e541c161085a3d8d09c2a000080c0a06038321c0f888201c48551e4230a33444091dc408203486261e24282019226130e5906131ca08125110c521c60945e208a3118e0945c408a311cc0945a40820218e394582282021cc394562282010ce5945443000d42c0001),
(0x3150135081e449c14c2b0361e0eaca0000000,0x1350e68ac421bca434280814c0c53b2a19487d63440a0a0513350e86ca421f4a434280812c0c53ab1a1486f63440a0a0492659f19d38ad5f33d7ed08a2bdc4f35838de91650309a70672bda0f296ac2232c584c68cc121b9502a2e1c10c302f2c21036302d1ec684e3f9d9d2fa85bbe220002018100a06038c3096110384790a3119b204427718b50500812299061048a6145443a4350a2d094107061298e29422020c3082271489028c119ca084a2410c11822714890286129cc29422021cd50d02816299010fc2ee8b9c100340005),
(0x2160155081e449c14c2b0361e0e9aa0000000,0x13a32cee7b3e9fa2d7ccf4eab97e9e57b89e6b071bd22ca06134dcaf683c6252916abde10e784c6a560f1b0b46e151710c5e840d8c0e02a00008080604028180e1803239451510c1803231451510e314e4181e29442905404ac641418003904ba401018b50982d1140d254000a),
(0x3310135081e449c14c2b0361e0ceca0000000,0x1350e68ac421bca434282814c4d439a2b1086f2b440a720513350e86ca421f4a434282812c4d43a1b29087d2b440a7204935832cf8ce9c56af99eae5fb4228af713ce4cb071bd22ca06134e0ce57b41def088cb9e123609150d015170e0861817961081b18168684e3f8fd6cef000100c08050301c161844694410228e93cc7640ab23a262d41402048a64104603994594483044489c102c8662d414022484921047229147880c30c2489c122c041844730250890a1844638250890a93c855a0cd3b123044089c902c86200a218507924c188c5385c49440188e5305a49440200b218507488c043d10ba0010080004),
(0x2180155081e449c14c2b0361e0e7aa0000000,0x13528cfa7e6745ab59f24572fda12546abde7264fb8d410672bda0e916abdd8ae784948825421961085a380a86a0001010140c080512154790cc28467302518104314871025178c228866382517102288673025169020808638a5160ca0808730a5158ca08043315479448100863865140ca002d09a580002)]

private def rows18_36 : Rows := [
(0x2190155081e449c14c2b0361e0e6aa0000000,0x13a32cfa7e6745a717ccf572fda11446b89e69f71bd22ca06134dcaf683c6252f7844a9cf098d4ac1e5209104a815170605e840d8c0e03500008080604028180e894ed30a0e7864284c389c1020a41041239471510c200d208d07608a9008142c6a32589008142c6a3a589008142c6a1258910065a06f125800390825ab9004130180d2d40008),
(0x21a0155081e449c14c2b0361e0e5aa0000000,0x13a32cee7d3f45ab57ccf4eafe28af713ce4c9f5838e2c8f50309a6e57b41e312948b55ef089539e120f1b1485a412a0545c2f4206c607015000040604028180e894e2834ce03e41003239471510c100a48982819e462160791468a64905404ac64141800390500510ba8260b40803403040000a),
(0x5050135081e449c14c2b0361e0ffca0000000,0x29c519f508cecf572fdc4f35838d1ec269a41caf66abde32c573c685c1817a10363b301c8684e673c25aac01018100a06038321c0f8886121e460404588813480289d83286121a47040a2886120226140b238c53904078e3208c43944078e3208c3384408163220c138c408163221e962dd02350689e9735902ad0689e95b1b02390789e96b9702b10788a43984078e3208e6884a44820f18e688ca44820f0800c03eebaa00662d8a62588b501209),
(0x21c0155081e449c14c2b0361e0e3aa0000000,0x9d196773d9f4fd16be67ab97ed092a353ce24fac1c6f447a81caf683c6122d57bc2254e784c681e36290dc82540a8b870584206cb47015000040403022200994c3a0ab90a130e27140809020215923c44b32431154d240c97243138e54c14469496a212131c35800d81806af897005b4af4452d40500c000b),
(0x7050135081e449c14c2b0361e0faca0000000,0x519f99d38ae5fb4228e279ac1c71647b09a706483960ed57bc2232c573948cc371710c302f4206cf660390d09cce000080c08050386121e4604045886121a47040a2886129e460408288a3148243c5a0306121e46140a08881048653c56230813480289d832861244062c242386131c40816322000bc2406baea80201262d8a62588b50000b),
(0xa830135081e449c14c2b0361e07cca0000000,0x167895430a2f99aa015b1091aa61d950c843eb1a205704245a9876543210fac68815b108aaa61d950c843eb1a205684229ac196773da099e8c8b56b3d5cd08a2355ee279ac1c6f48b23da70694241caf683b55ef088ca8dcf098d03c6c52330485a15170e086580d8c0b47b1e128e2dc3224c000202018100a06041cd50d0281649898a9202b72630025009d493346c59c228d0d0a8c98a221954d220d27020390a359a491020390a259a491862048850c5473082280c341e51082021d92124665a400a969120676011082db70195f00c0105),
(0xa920135081e449c14c2b0361e06dca0000000,0xb43caa19507d63440ad084a82cf12a86145f335402b421230b43caa19507d63440ae084702cf12a86145f335402b82115560cb3da0a2d5acf922755cd08a2355ee279ac1c6f48b23da70648395ed076aa8dcf098d03c6c52330b4a815170e086180d8c0b47b1e128e2dc1524d6cd801018100a08059cd50d028164989cd4154278e49886229cc06925109ca8a06d6265011c88a8ad6264f122870992281af516963c3041c8a90622b80169a2720402c86141e2431c21954d220c988401c82489d4531c228d0d0a8c988a3012260b8f211696408f51c2890a300626238f2108138e40498ab108138a40498ab188138a404986b2840184c551e512040290c341e510810f450080180103),
(0x2320155081e449c14c2b0361e0cdaa0000000,0x9d196773d9f2b57ccf4eafe28af713ce4cb071bd22ca069c1942e58c245aaf78439e340f290b4a8681710c5e8418168540001020140e8886a301a871e41007220627518a100c438d05944262160791468a640030042e40101110642ea0982d02012034000c),
(0x207a18c0846449c14c2b0361b8f8730000000,0x2746131cf8029c56af99e8d4f3cd1d276134e0d2859395ecf7844a924c51b101ae2d1b8b8d42f2c0c0f6fd981400406040281c281888079c282c8c1888730512780a0820b31152495808086389858486080901157261cc08086289878486080b01924c508c38c4f29251400c0808690a076146002e093f1b80800004),
(0x18130135081e449c14c2b0361e0ffca0000000,0x2a61d950c843eb1a20576602cac196774033ab6288d57b89e6b07a45a0c9072bda0ed5844658b098d03ca415170e1087b1d920e03c251c536bd02018140c070ae2569dc279a481862299b104827722369dc281a4a29cd4154278d3288622988171e320062298e07122d0862298e47062d0062298e17122d006229cc06922e086229cc16922e006229cc46862e00622982071e3220c309ca09460410a33888169a3200a238c8169a3200a33088171e3200a230c8171e3201cd4154278e498862299b10242770a2199b10242770c338a41890b001cd495437891088c5390627865101aa7221212e234a2569dc2499e819a8729f212e254a2369dc249a0a2804b86eec00c0403),
(0x19110135081e449c14c2b0361e0ffca0000000,0x1350e86ca421f4a4342b301621467b41a199d5abf46abdc4f35838de9064841dab088cb161236330545c2f180ec903c25180684e5ec49580202018140c3044391c1021621047201227514c184a79181011221047201227518a188a6385c494401041229871510e3045120cb0900e3045100cb0910e30ce1202058c847352550de2442228ce2201a68c82188e5201a68c8228cc2201c78c82188c5201c78c8231487186517804188a774409099a188a66c40909dc184e6202058c84304e3202058c841040339651510c288e3201a68c82288c3201c78c8230e27289208382012b17baee8ae6ec04),
(0x215a18c0846449c14c2b0361b8ea730000000,0x13aab184c69c5f2b97f2546a79e68e7a49d40d3832c9cb297bca924c51b205ae121b9502a2e35060b01b3d8d4000202028180e284c32022794042848690c11808e1888730112784a2840690c91808e200301157261cc200c118987848a800814acaa34988002452cc92c980808638985848678c4772091349a0808690a076146002d0b6e017bb9b9bb40006),
(0x1a120135081e449c14c2b0361e0edca0000000,0x28cee826745ab57ccf4ea355ee279b8de91650419caf683bde10e78483ca42d2a0545c180d8ec903c250a8080605030a300a460b8878862298e07125108401c82489d4530622c42071da430622c48071da130408c8664054538400c8a61c54438400c8c51c5443840248662c50138401c82489d4628c309ca09460410c521c60945e1106229cc069251098b49141781109000a8380801803010020381207),
(0x1a130135081e449c14c2b0361e0ecca0000000,0x659dd00ce8b4e2b55d1446abdc4f35838de91647a8120e57b41daaf7844658ae784c681e36290b5d2fa0a8b870843d8ec90701e128e29b00008080604028180e28c466c41209dc188a66c41209dc288666c41209dc188a6381c48b42188a6391c18b40188a6385c48b40188a7301a48b82188a7311a18b80188a7305a48b800808628d8792441881231431510e90024524c83b1630ce2906242c00314e4189e1944090024624481a9690024624482a96080923096549c6003911bb00202),
(0x245a18c0846449c14c2b0361b8ba730000000,0x2755631d068a9c5f33d5cbf684951a9e4749d84d3834a164e594a8924362035c24780a8b8d4182c06c60fd980d40002020281c28204a3302279404200301957261cc1888179c082c8c2848638e1204440808628a0764862840490cd1808e200301157261cc200c118987848a6a1d21bd474c4480026530892ae4080863899280ca002e0b6e2ee6e6ed01c0006),
(0x1b110135081e449c14c2b0361e0eeca0000000,0x28d0282674e2b97ed08a2355ee279ac1c6f483241caf683b56111962c246c540a8b85e84181ec76481e128684e5e800040403028180e184a79181011221047121547900c188a6385c494403044391c1021623045120cb0900e3045100cb0910e31487186517804304e3202058c84900814ac4a1a18003009bac06ba2ec0080e0340008),
(0x2c4a183085844e417028c319a63b7c0000000,0x9d558c26300a2e489e57ac182d26134e0d2859395eca251b1458811b9e0706a1c8e88cfd15008080605038441f880254348a1bdc20472018af888e08067291123444080678944d31242040728df2344420865640f202cc7840772092345a2040539a321bc408066410af144e18885640f202cc1888638592800a080668904f39580808628df23c4400280da20ae02),
(0x2460155081e449c14c2b0361e0b9aa0000000,0x13a32cee7b3e9fa2d7ccf4eab97ed046a795ef371bd22d2747b09a70694395ed078c4a544d58439e131a9583c6c2d1b8545c430c0bd081b181c0540002018100a0603a232ca0d0288770a320627140c090600c8851454638a43986078a5109c9431aa341e290a3105b23400e3800ec1804004950400005),
(0x215015c081e449c14c2b0361e0eaa30000000,0x274659dcfa7e9c56af99eae5fb42288d4f2bdc4f3472c1c6f450309a6e57b41e52917bc2254c573c26352b1b10024372a0545c1817a103630380d4000202018100a0603a253b4c3839e19061048e51454430203c8c2596041a400914b3a45062400920b1246a61887b96932a249000f01801b9c13014030400007),
(0x315a18c0846449c14c2b0361b8ea620000000,0x2ad58b914cc33f45ab57ccf572fda09e79a39e9275030a0d1759355ef0849316564040ad5aef9090545c1817960365a7ecc0c00004008080a060383828284c320227940420c4579c120a0c18886381e59202600814ac6a32202024b3051048d808087315639404601614914692201888179c122a0c080901896661ca2840690c91808e200522851048cc080862898784865808c9202a81d200360dbc2efbb40104),
(0x24a0155081e449c14c2b0361e0b5aa0000000,0x9d196773e9fd0516ad67c913b1457b89e7264fb8e2c8f6134e0d2872c1e30a26ac21cf098d03cee2d209e02a2e17a10607015008080688082620ea2ae420032114d160ce1003221471518e100863950394428254d62c6f70645260c6b82858e4288e3201a69442621607c9468a4800300801801ba80004),
(0x345a18c0846449c14c2b0361b8ba320000000,0xab560c26345ab57ccf572fda09e79a39e9276134e0cb272a89ef088ca498b2b201dd6ac6090545c2f2c06cf6fd98180fe000600808060402838280808638a0861468040452cd12a58204a73022394043086f29112700e60172805064a88601690c1065488080b01924c508c1888079c282c8c188c4381e592022848638e120444080901896661ca2840490cd1808e602065242822e43080820e4f494e188c03910593c200340fbc2efbbaed04),
(0x3c4a183085844e417028c319a63b380000000,0xab560c26300a2de32446a795ec068ac182d26134e0cb272a45ef088cb146cb5630dd04431c910747b7e980ff0081010180203020140e080704a2820c45640f202cc08064418af888e080668944e39242841138dd269883040f29112708e6097280d064a88609691c10654880805220cf1418a188b00124c504c30408209d2794e30408289f2710e18885640f202cc0804c28cd141c8080c23910593c600340ea20ae02),
(0x2340153081e44e417028c319e0cbac0000000,0x13a32cee7b3e00a2d5ae078c913cc068c5560c169459410650c1e30917bc21cf098d0b0a4372a1a070431ca10745a15008080604028180e080c3444aa13a4080a4748e8134c9086452ca9341800310300504b0590110fe2e00008)]

private def rows18_37 : Rows := [
(0x607a18c0846449c14c2b0361b0f8730000000,0xab560c26300a717ccf46a795ef382239e8c269c1964e57b3de10921b101ae2d1b8e0d42f2c0c0b4fd98180fd2c74810040604038382820c4579c110a0c8040452cd22a581888079c282c8c20cc7081e58b040820b3115249580809019532588c2002638a0f61460808618987824a0808628a07648608086389858486080901157261cc080a490a07328638c4f29251400c00300dbc0fc6e6f104),
(0x25a0155081e449c14c2b0361e0a5aa0000000,0x9dcf27d3f45ab57ccf922757ed08a2bdc4f39327d60e37a45940c269c19caf683c6252a26abde10c573c26352b078d8a47716904a8780a8b870430c0bcb0840d8c0b4705a1914bc0d51245222c6b80958a45222b7340960a428c416c8d0038e288606c8d10b8e2886774811099a5222e5b0496824204d210d87480a204d238985480620403648e912cc003c0a441ad004960100d25c0008),
(0x25c0155081e449c14c2b0361e0a3aa0000000,0x2773c9f4fd5abe67c915cbf684524a9e57b89e69f5838de91647a81a70672bda312948a89aaf784315cf098d4ac1e36291dc6e412a1e02a2e1c10c302f2c21036302d1c20b8b58a3a5e190e100e322404b29287358f12d4690a13c84389a0021c84b1aa345e2912873d4d32d8290a3105b23400e3862299b2024277128729ec12da6902021d92144665862291d23a40d3000f02dad004030400005),
(0x2640153081e44e417028c319e09bac0000000,0x13a32cee7d3f00a2d5ae078c913caf8aac182d28b23d84d3832860ea284315cf098d0b0ee37341e05c381ca10744615008080604031887b9713292490201c8c451e222820188e451a512820218e34165111c97b1b0329059020299b2120677000bc1801240b43f80005),
(0x263015c081e449c14c2b0361e09ca30000000,0x2773c9f0040a9c56af99f1357b89e72647b09a70694285caf683c6122a26abdd8ae78d4ac80523b8b4d0781710c5e58420c0b47b725ec6c0ca4164621ee5c4ca49246a14e5c84f1c52188858c8cd020e188a66c80809dc621e98acca7124521ae5c84c1c52080b220927818618885448ee044c08085648e912cc080b220a0649c6080d2389246146002e0c24001422f200c0006),
(0x2650155081e449c14c2b0361e09aaa0000000,0x9dcf27b3e45ab57ccf572fda11492a795ee279ac1c6f48b49d84d3834a1caf683c6122a26abde10c573c26352b078d8a477090dcd0780a8b870430c0bcb0840d8c0b47b6a5ca7c04b41645a18a7c40d4924384648480b11624a18b73c0d51a44a14c139660364288666c80909dc184f200a0689484a14e031a612e44a18e029e232e4184f2302258104003c0a258040040004),
(0x1207a18c0846449c14c2a0361b8f8730000000,0x153ab562e45b30cf8029c56af91ad1713cd1cf46134e0d2872bde10c51b1006f0b174b85e3a3dbf476606c8100406040301c1c128403e282041039592588c208c7081e5930620c4579c110a0c20ca289c2f048c2040c1897281cc08087309659306080b01124c50cc080823158794060804c2925048cc0031093f02002),
(0x26a0155081e449c14c2b0361e095aa0000000,0x4ee793e45ab57ccf922755cbf684515ee279c993eb071bd22c8f6134e50a172bda30a26abde10c573c26352b078d8a47716904d0780a8b870430c0bcb0840d8c0b47b725ec6c0ca4164621ee5c4ca49245222b7340960a428c22848cd024e1009208d07898a28c466c80909dc5222d62c497024200225c8d11b0e200468c82c19d028c268480e11d2184b22020649c4003b0b24001018960359f00c08040000a),
(0x1215a18c0846449c14c2a0361b8ea730000000,0x55ab1722d98538ad5f2b97ed092a353cd1473d140c2832c9caf66ac2254921b10102d71b8545c1817960603a3d9c0c0d90200004060402881040e5649623081040655c98731800914b124c880800c0e56496230800c0655c9873081030e2849653081030625ca0730c3394828864f00c3388a1411f10020230a259a071820310e36161211800914b3245281800920b124ca90202c044931433020214c281e4c18a101a432460238800b0a25ca0730800b0e28496530800b0625ca073020115843c0723080130a1941233000c456ef01ef103),
(0x1245a18c0846449c14c2a0361b8ba730000000,0x2ad58b9184c69c56ab97ed092a353cd1713cd1cf46134e0d28593954508493146c816b8dc2a2e1796108301d169fa7030364080001020140c2041039592588c208c7081e593062003039592588c200301957261cc2040c1897281cc20ca291c2f044c20ce2285067c40408ce38d8d485e204a33022794048040452cd12b24600265c04922a4080b01124c50cc20c2289c0f31642840490cd1808e2002c2897281cc08082315879406080449187039583004c2865048c8003212bbc0702),
(0x81300135081e449c14c2b0361e0ffca0000000,0x54c3b2a19087d63440af608154e28cfa866745ab97ed046ac1c6f469bd9aaf784315cf09078d82a380c0bcb0701a1399cf096ab0000202018180e0c870400c4861c9453820144a61c944386104486149453861398a480a3202096396a335e18a09731aa32de3886131ca480a3202095b58a3b9e18a096adca3b1e388411922091caa30201922291caa30c339221908b000c139223908b0022a08d690344c8004ac39b6b96e4b8ee205),
(0x22a4a18c0846449c14c2b0361b85b730000000,0xab560c26300ab57c9e79a39e9276134e0ca1593de10921b205ae37342085c6a17960607b539825c0206038382b0822b3111050d8204103963258cc2041110d7261cc8802452cc81c188002452cc92c588040452cd22b2220cc7081e59444080908acca2c98080649184c29e28840452cd21c180822b3125050d808065898503c888040452cd22c58788e34a08e349a080b019251508c0808690a0761460028106e0170542004),
(0x82700135081e449c14c2b0361e08fca0000000,0x9a703456812dc286b1520192669c158d204b742b845480646ac196773d33a2d5abe67ab97ed08a2355ee279b8de91647a81a69050bd944d57bc658ae784c6a560f1b148cc54341e02a2e1c10c302f2c06c605a3da2a3800010100c08050301c28184e6102059448290c7105e39240290c7181e29242920025a88d2b22920855a40d131e290c7185e29240915c6424441b5e91186424050ade0240086edbabd6f4bcd99004bd08),
(0x82d00135081e449c14c2b0361e02fca0000000,0xcb3b9e99d16ad5f33d7ed08a2355ee279ac1c6f48b23d40c269a41caf694a89ab1951b16340f1b148cc543c2082a2e1c10c30584206c605a3b24c000202018100a0603a2350a4d0941070c43944178e49022228d0d0a81270622c4e0729a608c43944078e490a400914b2a0d162400914b2a0f160c43946278649002010ce48c945304008ce48c945302010cc489d522a4681d891902e7a4459d80499e808402906141e513000f03af7bd9a7b78f405),
(0x83300135081e449c14c2b0361e0cfca0000000,0x1467e6745ab57ccf572fda11446abdc4f371bd22ca07b3de111973c26340f1b1a02a2e1c10cb0842d1ec684e67000040403030600c486149453841044861c94538201188389e4a28400c4a61c94438201122391caa306131c40816512248215690344c7800b41ee66dae5b92e3b880007),
(0x8254a18c0846449c14c2b0361b8ab730000000,0xac184c60156af99e8d4f3cd1cf45034dcaf65131656816b8dcf06a0c160605a7ecc19900282d5d20203020140c0e0a081040655c98730202c44382144382028cc451e301020218a261e0a1820215903a84b30800c0455a58732010158a248cb88202c0648b14730a1010e3848d110a1018e384891102029cc450e30102021cc558e5010202c4438494438202c0448c9433000a839b805ef103),
(0x31c015c081e449c14c2b0361e0e3a30000000,0x314eca86521f580a627c8142d60cb3d00814cead5f33e269e57b89e6a06134e0ce57b41d23089531634c6208b8862f2c210605a3d9d200806c0080c0a060382029a111306791cd92862826254020148a61c5443862218a041e4909221954d2400870c53902078e511020310e560e511062935282b8e450209298b14464802029c8281a321862291d23a00d3004b42d08af80103),
(0x82d0a18c0846449c14c2b0361b82f730000000,0xac184c60102ab57ccf46bce4ca06134dcaf651355eea362a05ae543c208d42f2c0c0b4fd664007eb57d8080c08060383828601690c1065448080a2311478c0608085640ea12cc20025640e912cc080b138a0851062841130a125106080b01122c50cc2840418a12344e080522907089cc080a2312279406080b138a12510608087315639404002c0c05db9bc2f104),
(0x354015c081e449c14c2b0361e0aba30000000,0x134e86ca503f4a0a62888142cd43b2a19087d610d09f204c3152e86ca403f4a43428881129967a0133ab57ccf89a795ee279a3960e37a49d40c269c19caf683a89aac584c698c372a1e05c38218bcb0302d1ece900282d9d20202018100a0603820196511408a38a118247140c48a431154d3442870202486564566382021d921406658623480171d0520203c06259a242a431154d2442870e51c440941a408a33882069a5120201c445941443a4433d282ace262443312802c227862291d23a00d300cd43af8f700103),
(0x605015c081e449c14c2b0361e0faa30000000,0x29c519f508ce9c5fc524a8d4f389e6b071a3d84d383395ed078c245aaf784315cf1a1b10024371710c30840d8c0c0721a940040604028180e080643822204d110d87900a204f200a2559862840730e51808820c4638651400a003604ac18f04826b518b62989620000a),
(0x607015c081e449c14c2b0361e0f8a30000000,0x2a51d820c8565dda2057c82c4a9876543210fac68816020986a61d950c843eb1a2057c8234ac19677420099d38be67c4d1a9e713cd1ce37a49d1ec269c19caf683c6122d57bb15cf098d0d88077168dc862f2c0c0b460391f8a09374be8040403020140c07088c41965113c08398b940207a62450e51c44493da030c47c40540d8238201124349caa31200920b13caa612009d8b13cca80a3308e47065100a3388c46865100c41c44593d003a4b6120041e2908201164349cca2083308e5406510020941492b0e2582093149240c2582092d49240e2600ce842b0422d503),
(0x8270015c081e449c14c2b0361e08fa30000000,0x196773d00814cead5f33e268d713cd1ea072bd922a27bb9e132b20148ee543c0b8862f2c210365a3dba404060403a2101d8b1486a8041180e551a3220203c4c25aa041862299b20202770203c4a25aa0418208aa0b148676062291d23a00d3000a41dbb005996a50805),
(0x20b6138084e443c11c2e03c1b0f4c70000000,0x9d18ccb3e00a715abe67abd80d14727e0c90593de112a73c265640291998cd7169045c2f86cbc610e980fc040604028180e308e4082259406080463918582c60804731165830620ca6101c792020804c3995259600804628e1261c80804730d6584880804638d8584880804628d8784880804628e0764886a1c578d528a480804690e0561c8002c0c00),
(0x3150155081e449c14c2b0361e0eaaa0000000,0x629d950ca43eb1a20509029818a76543290fac68814340a26b0659e99d38ad5f33d5cbf682795ee25838de91650309a70672bda0f1848b55ef0895315cf098d3a024540a8b870430c0bcb0840d8c0b4701a3790100000080806040281c2528c268440e11e428c2281ccd04646224f02dc932881841229851510e928235c00d132228467302128904184a730a1288084802452ca81418814677340f0a6262d41402248492814677348f0a62814e37b40e0a6228cc2385c49440928025a02d1b121009208d07498a900825a02a3b12023e1001896b9c0304)]

private def rows18_38 : Rows := [
(0x30b6138084e443c11c2e03c1b0f4c40000000,0xac14cc73e00a2d38ad5f33d5ec068a7d1f06482ca530873c2458666335c822e1c0bc730d180ea1d30320080806040643828308e4082259406080463918582c6080473116583060804629187848608047315648486080463958484860804628e0764880804c3995259600804730d6584880804638d8584880814b9204c81520804728e125988002c0c00),
(0x3450155081e449c14c2b0361e0baaa0000000,0x134eca86503f5842629e8144cd43b2a19087d63440a1204c5152e86ca403f4ad1027a81119967c674e2b57ccf572fda09e57b89e6e37a4591ec269c1a50e57b41e30a27bc21cf098d3a024780a8b8701817961081b18168e0346f1918f0b00008080604028180e384648440b116428c2281c8d0464909c668d074a8a62d41402048a641848089c50348a100c42850792462846289c123408814e37b40e0a62894677348f0ca0909c6520602b5290142620261ad2033b0b418010400d04),
(0x523612c0866449c14c2b036198ffd00000000,0x198a5476230fa5213068603069f58b918e7d3f0081516be67a36092658b09ef087383c80c66b9585e58978c0b50e263324511322417806040643825158a0c3388a179232008101d4b3484c802021d4b3484c80810194c3c84b80202194c3c84b80202186261e1228c3111f12c80e3881018a284987182013c861c1053820110a359d883062915ed23831408101ca28496619a873d5212c65482021ca2849661804b03a9d01),
(0x3540155081e449c14c2b0361e0abaa0000000,0x4d3a1b2940fd2b4409ea0531350eca86421f58d102868131454bb2a1900fd61098a7a0464659ecf8ce8b56af99f24572fda0af713cd60e37a45940c269c19caf683c6144d584315cf098d3a0a8780a8b870430c0bcb0840d8c0b47b1a37854b663800040604028180e184a7312028c80894e37b40e0ca028c2281c0d2464909c668d074a8a9002b312285158184a730a298008894677340f0ca09002452ca81458910cf4a0ab389891882620ae1bd2208d208d07480a033d0bf72f9b189504),
(0x623612c0866449c14c2b036198dcd30000000,0x158b918c02054e2f99e8d822c584d348285ef0862b9c6c66630b4d02f978c0b47b98132232c0302881030e6549658020230e654965806231dcf234128820218e26160b182021cc25960c1820230e653d6580202194c3a44b802021d4b3244c8081018a28498719a8716224c94f182021cc558e1211a873d4912c659020218a261e12182021a428158718008c3a9dbb9b903),
(0x6070155081e449c14c2b0361e0f8aa0000000,0x32cee846745a717ccf4eafda08d79b8de91693a3d84d383395ed078c245aaf784315cf098d03c6c52090b46e430c0bcb0840d968f660391f8a0fa00008080604028180e28c44748f1034c28c446c8d1038e910c80822b78d889de59348332e028ce131202944038cb1091b2808c38cb1011b2808c0804490d272a8c39471091af808c394711120f684c3100f19511608e08043315479248910c07a06b1458900225a4883b14003c0eba496b5497040372540108),
(0x6090155081e449c14c2b0361e0f6aa0000000,0xa71467d4233a2d38bf684511aaf7127dc68f6134e0ce57b41e30916abde10c573c26340f1b048822e1c061081b18180e4351f808100a06038321c204d118987900a2844389c103124284f21822681041041221871514e2846730a518008200d208d07608a28866386517008288673065168082040638a5160ca2040730a5158ca208063865140ca00340b0381225c0004),
(0x60b0155081e449c14c2b0361e0f4aa0000000,0x54c3b2a19087d63440b0904c4659dd08ce8b4e2f99e9d5fb42288d713ce4ce37a4591ec269c19caf68c245ab0862c26340f291dc242d208e0302f2c06c605a3d980e47e1fa64000202018100a06038c41165103c28398b411407862990a23486089dc4098b41140885f248c403c456450139cd8154378a299082300e540e510a4100d893c0ab5004ec22eab84012580805),
(0x246014508e0449c14c2b03611eb9ba0000000,0x271399d184c73e9fd1d16be814913abf81c511ae279b8de9058b49d62c28bca164e548a89aaf762b9e131a9583cee2d3c158d4790c210363024094560003038603904189a4f2860384a479a51106011e440c5e6286111e44041e6286029e4123e261060390418c8af3000e01afa06c230080005),
(0x523632c0866449c14c2b036198d3d00000000,0xa7d60a6639f0040abe46a7a092658b0942f78431458406335e14373431cac2f2c16a1c3d91018100c070643825158586231dcf234128820218e26160b182021cc25960c1881030e6549658081018a284987182013c861c10538622a1c90bc126820230e654965802011105328e39000a8269d01),
(0x24a014508e0449c14c2b03611eb5ba0000000,0x271399d184c73e9fa2d9f0292275a1038a235c4f38227dc6f458c5e50e57b28966d562c26340f3b904f06a3c861081b181684a00010100c0a100e41862693ca100e1291e694461006791031798a1844791010798a100a79048f8986100e4186322bcc003206be81b08c020200006),
(0x294014508e0449c14c2b03611e6bba0000000,0x1530eca8265f58d100bfc0054e2733a3098e7e8b5f33e05245fb42071492a353ce28238de91693a8162b272bda312959bdd46e73b8dd0456351e4302f0d8c09025140080c0a0603861290c081e511020194e289a4f2020188c579e51202019cc57c8512060088c57c8f1202010e453c5e43004d4181b2f80003),
(0x298015408e0449c14c2b03611e67ab0000000,0x1389cce8c2639f8068abe67c0a272446c113ee382c5940b159461232a51948ee412a208ac6a178c0b425010100c0a0603820115e38c0d2382011cc57c8712020118e38964f20201164389ccf2020118e38c8af2000ac145b06c0003),
(0x2c1015408e0449c14c2b03611e3eab0000000,0x4e2733a30cfd38be8144d7ed081c51c4f382499c6f48b23d632859395ed1848a8966a31b148ee78411a8f2181786c604814000040604028180e104643822693ca18827291f2044c1802281c92315e08067311f2808a5218b7248d89a400330516c022f80004),
(0x2c8015408e0449c14c2b03611e37ab0000000,0x1389cce8c2639f8057ccf8144e488d8227dc7058b2c584b28c24544a3291dc8278411a8f22f18168500203028180e0804578e30248e08047291f21c4c0804490e272bcc0804438e322bcc00290416e5606c0004),
(0x2c2014508e0449c14c2b03611e3dba0000000,0x4e2733a3098e7e8b5f33e049d5fc0e28e279c99c6f493ac62eb272a4566a38d0d8ee7841158d4790c0bc363024008080604028180e10061291e7944c18807291f20c4c100653862693c81844491c1033ca002f04be80208c0004),
(0x18a83015408e0449c14c2b03611e7cab0000000,0x55aae6131d0403464e33d1ae279c11c6f482c591ec25946122b36ab9c6c523ba09f456351e4b05a3d8f094dc6fba16c0203039e009d891a0505820195e7224c2820009d891a8af586100a07248c5786101207148cf282010e47240c5792008d8f3b8cb802081d892bc725a0101d891c8af586101cc2849e5202079d891407259e101d891c8505862291d13c80d30823480189d032820115e33408e3800b43db716c0203),
(0x2c1019408e0449c14c2b03611e3e6b0000000,0x44d33a29896e195282a70015389cce8c2639fa717ccf8144d7ed081c511ae279c124ce37a4164e8f58ca164e57b46144b34928ca4813c208d4790c0bc3630240945000010100c0a0603841190e089a4f2820188c579e50206209ca47c8113060148253c1e4302019cc57c8502004dc145b2f80003),
(0x2c8019408e0449c14c2b03611e376b0000000,0x271399d184c73f00af99f0289c911b044fb8e0b1647ac584b28c289245240904f082351e45e302d094500203028180e08043291e7944c08047291f21c4c0804438e322bcc002a0316e5606c0004),
(0x1828a014508e0449c14c2b03611e75ba0000000,0x2e66131cf916cf812757ee279c11c6f458c5dcaf68c355eea362b9c1e7720958f2181796036302d1ec486267000040403020140e184e2291267c00184e0291267c04184ef3020849043846f302084904200323097161ca184f0311ea480a184e41012683ca184e51012683c838470311ea480a38c30311f2480a38470311f2480a184f0311f2480a28872011b171cc200321157161cc100d208e2f410e100d21862f410e100d23862f4106288038982e3924200322897161cc944082896e610c184e0291e69404002e1506c0108efa04),
(0x2c801c408e044e417028c3191e373b0000000,0x4e2733a3098e7d3fa0005c0f18144e488d8227d82d28b2c5652948acd2477409e10456351e4724418894500203020180e0806438a0693ca08043291e7944c08047291f21c4c0804538e3223cc188e40816693ca002b05bec0002),
(0x2c801c4081e44e417028c319e0373b0000000,0x1530eca86421f58d102c7b201d4c3b2a19087d63440b16c047399d18ccb3d9f4fc02ad703c6272446b013ec1833960f1894a4545084928c6c7740905042e1c0e4b03a380a0560204028180e0f8882019250144ca2820112511c0ca2820148c389d4520201446494146282010e24340f228201c0449454628201124389caa3008bc1e920040003),
(0x1060901c4081e44e417028c319e0f63b0000000,0x51abdacc73f78ab9c2f28a2355ec068a7d82c269c1a2ee57b41e30916abde109262b9c6c77408485c381c9608c701a3380008050301c1f110a081194e28464030812886091e3030a13446271e40208119642046073081016421c60730a00c0c36c9c7202019e05134c49082198e194580288219cc1945602800cc24016f2913d80005),
(0x1060b01c4081e44e417028c319e0f43b0000000,0x2ae6332d028401a3271c0f146abd80d160b4984d38bb95ed078c245ab08493146c810910616381c910b0841d118b4603f189e0c76c0080c080603a010154d1c889724b7913038e2d62010152d1c88a7082195923c40b3082195723440c3a000952d1bc8a70201c8c281d4520c4116511bc0c38e61446493d0028201c8e2819252000d02875005bc03)]

private def rows18_39 : Rows := [
(0x1602301c4081e44e417028c319e0ff3b0000000,0x26a1d950c843eb1a2058a02c8ab98e7b3e00ab51aaf6034582d28b41a2f0748bdd2436408b870392c118b44e5ec48080604070042b62d24509e3822220c465c41209d862e28189ea91122841038dd2698818887644120996188865c41209d82841030db271c8080b030db271c818886395818ac018887315618b008896760d06928862d234448283d4208e3285668c80188e4285668c80208c3285878c80188c4285878c80310a71825178445a24f530f16892012412bfafd6f48a226fc1d49808),
(0x1622101c4081e44e417028c319e0de3b0000000,0x146ae639ecfd38ae70bca292546b01a2b069309a70650a45ab08490d8ee81091a02a2e1c96074461a0d4080618486282478c04080878144d30e4204658881281cc20403908b181cc2803010dac71c818886385859440800a14b48a1c9c2086638232604a0027081d6b5260f604),
(0x1622301c4081e44e417028c319e0dc3b0000000,0x15732cf67c014e2b51aaf602c183168345e0e916abdd8a36409a18e151c0e48858420e88c5a272f4040a20c465c41209d82841030db249c88040572472229a080b038dd2498818886395818ac018887315618b00002506b72d6bf2fd228891d40108),
(0x1640301c4081e44e417028c319e0ff3b0000000,0x4d43b2a19087d63440b1c0591152eca86403f589902a1011c454bb2a1900fd63440a6c046851ab98e8401bea3580d158305a4d383395ec917bc2124363ba047039220e89c158733008080603838252841030db271c80804450cd02b16188910816661ca208e3081668c8a080b030db271c8208c3081878c8a20cb100a07484c0325076f43a3ded71d5bc262d2bf8f60a),
(0x1660301c4081e44e417028c319e0fc3b0000000,0xa35731cfabc014e2355ec068ac182d28b309a7068bb95ed078c245ab08493146c77408b470431c96074463813a960202020180e2841030db271c80807011132518a0807230a075148800254b46f229c002e046f43a228891d4016f0980c0f60a),
(0x9940313081e44e417028c319e0ec680000000,0x29f582998e7e0145a715ae078c911aaf5834a4ea072bda0ed57bb9e131a160d9ae122a0b874462d1ec642a01010140c110aca33082081e5120a331c20812511020196511388a302029cc3692511020298e28a1c32020248654452230201206474945382010ce451a4828e2248654416030206ba482aa274800b0280101),
(0x81700315081e449c14c2b0361e0ea8a0000000,0x55eb0639ea2e48ae5fb413caf5838de8a06134d20e57b46122f78cb9e132b1b1998ce8091502a2e0c0bcb01b2d1ec000401018140c0b0ac613944081a5120613984081651212893c046b1c25820248e26456618c5248e1441e018a21c8046a1c730800c8455a1873000c41dbebd6f4bcdba2f40107),
(0x1813031c081e449c14c2b0361e0e3e30000000,0xab98e8001028455a8d57b89e70672bda0ed595316132b290b886489012a42bc6335e14060507c442b314e018a0494423142481c4f1824188a7305a48c80188a6385c48c800805229870510e188a6081c78c88188a6391c18c80188a6381c48b42188a7301a48b82080e59120332c4189b1920aa3b9200240bafc0302),
(0x81d00315081e449c14c2b0361e0ea2a0000000,0xa7d60c73d45a715acf922b97ed046abde6b071bd140c269b95ed296abde32c573c681e7774048a815170605e580d8c0b42a000100406060382c2b1002339228514c184a7102069448188a7081a69448200c1389859206200e130965920688141909656246188b1381ca6982080922897161c639892285107806400825a4ca3b2400340a3d2debd89704),
(0x5070334081e44e417028c319e0cbc80000000,0x2af582998e7c0145b81e3134f301a2c16949d1ea0942420ed584316122c29319ae372a110b08423168f660280201402060384a2b30ce4082259404080a6209c7920630ce1292029440908834ac2a3218908834ac2a3a182905219911480e9088c4a06a31569088b4a06a395828408189b271c80805219910510e080474146d31240805238d0651480805230d075148080a26a0ca1ba4002e0e43c0002),
(0x50d0334081e44e417028c319e0cbc20000000,0x2af5831cfa7e8b703c626e1794953cc068a3982d28b23d4106483960f297bc218b0907949d0f91b95072442c21074462d1ece435040280006060384a2b304e0292039444304e418225940418092098b0408e18886281879202304e3292029440080e530da4940418887281669202408834acaa04981805209910510e0036096c00002),
(0x9830345081e449c14c2b0361e0ba380000000,0xa7d60c75c4e2b59eae682355ef3932c1c70694395ed0751355eee784c685877850486e15170e036303d8f094dc1f810180203028442b20ca638622940088c45534d0225c0808638a4860ca20ca730a0194400808730a4858ca3081220d11484a080444186c29e43841220d10588a080433994592080030096dd5fbfc3d04),
(0x50d0354081e449c14c2b0361e0aba20000000,0xabd60a663a022d7ccf89afda1254f389e68e71bd22c8f69c1a50f683a89ab0862c241e77631505c1817961081b181c0c03504030000605038a1380c480e5110a13906089a501060248253410238a138cc480a510080098e29218518623148071e4808c4148254452038800c8625a18731021b886525a09060148254414438600c844821453000c82db50740003),
(0x9910345081e449c14c2b0361e0ba2a0000000,0x55eb0639ea715acf572fda12546a795ef39338de8d383395ed0748a4a131a291dd6a121b8b870431786cb47b1e010180604028442b184a430a079440188a638228704888c45534d00a5c184a2392269400188a7305a49440104603154794483081208d11490a3901208d10588a002f08c02ff4449604),
(0x1020a010508c6449c14c2b036138f5fa0000000,0x5369c4f28cf67d3f45af93abf46b893ee36134e0d17942c9caf659b55ef1995315cf09078d85a410a9e430840d8c0c474321d8502b04028180e0b070803446261e41288009cc29456328a0098e2945432000d40cbf004260142000c0007),
(0x9910354081e449c14c2b0361e0ab2a0000000,0x157ac14cc73d56b3d5d2546a795ef3932c1c6f45034e0ce57b41d22d57ba49cf098d03c6cb51b9505c382186cb47b1e3706a04060000c0a110ac62298e08a1c1206229cc16925100c43944078e4808c22482344520290431d2f02c4c90e024823441622800cc1835c01b52549405),
(0x1021a010508c6449c14c2b036138e5fa0000000,0x29a4fac1967d3f45af93aae5fb411ae28238de90550309a70659395ed1894acdaaf78cca9cf099583c6c2d209502a18420c0e87f3b0080c160c870a0106261a88790c501c818c242188311cc1941e028a200e260b88790a200e270b486908101cc3941622969629f20b6044000d01c26017012fc0005),
(0x65030334081e44e417028c319e0cbc80000000,0x28d5ca73e00a2e268d6034560c16928184d3832420ed57bc218ae716148ccc66bc286e381c960744630010100a01018180e080864146e38a40805230d07514828408189b271c830c0728a119048080a26a0ca1ba4002c05228890e83c04),
(0x218c0354081e449c14c2b0361e0ab230000000,0x157ac14cc73d00ab57ccf4f23960f447b4e0d2872bd9452a629dd0254170e0862f2c0c0100c01010382b080a33120794442002638a2861468802b3120951580806c29151808c290c7081e39444188854180e09e40822b3121251584086e219a951e4002508a51b502),
(0x10232010508c6449c14c2b036138cdfa0000000,0xa693ccb3e9fa2d7c9d572fda08d71411c6f482c5a4ea06134d64f659b55ef1973c26560f1b0b4a8680a861081b18138fe50010282c1c3025120d42614e188058982e21e4080d210d87510a188e66c48e03e41880489c2f29a41880589c2d21a42040730e50588a2840638e5050885a58a7c82d811000300909b012fc0004),
(0x10258010508c6449c14c2b036138a7fa0000000,0x29a4f32cfa8c8b572fda11446b89e7044fbd20aa06134d64e57b46252a259b558b098d4ac1e3620950f0150c21036301a1d06a02040302c1c2844730e309008080a638944944620c4730650780a28c463865070082880389c8d30640804489c6b31642844790c1089889258b7288d79900032082fc06c040004),
(0x81700345081e449c14c2b0361e0ba8a0000000,0xabd60c73d45ab648ae5fb413caf713cd60e37a309a71772bda30a26abdd8ae784cac6c66633a024780a8b8302f2c06c605a3d8a8000401018100a0b0ac613904081a512840184c551e322040348e14452418a4348e1441e018a21c8046a1c730800c8455a1873000d819bbbd6f4bced96e8bdbfc9709),
(0x10270010508c6449c14c2b0361388ffa0000000,0x29a4fac1967d4645afda11492a35c4f38238de90593a8184d38328564e57b289aac584c6a560f1b150d0780a861081b180d09c350101810160c8706101cc48c2422862012272bcc190a3118e1941c0206201627234c190a1018e394142206111e44042262949731b232e054000d01f01660bf0040005),
(0x81d00345081e449c14c2b0361e0ba2a0000000,0x14fabd60c73d45ab648ae5fb413caf7138de88f6134e2ee57b4a544d549316343640ba024780a8b8302f2c06c605a000100406040382c2b184a410207944c1002339228514c188a7081a69448200c1389859206200e130965920688141909656246188b1381ca6982100d2285114906390d2285107806003109bdcf4bfc9704)]

private def rows18_40 : Rows := [
(0x20b010708c6449c14c2b036138f4f80000000,0x1399d18ccb3d9f005169c56af99e8d713ce089f71c1584d38345e50b272bda312959b55ef1995315cf09160d85a410a9a8f2182c210602815808100a06038a430ce28065100a4308e3886500000dc08140282000c01010c00780009),
(0x20d010708c6449c14c2b036138f2f80000000,0x4e6746332cf67c8b4e2b57ccf462b97ed092a35c4f38227dc7058b309a7068bca164e57b46252b36abde332a62b9e120f160d86e410a9a8f2182c2103630140ac040604028180e290c3386029440290c138e229400204e59022332c4003f03028130a42000c010780008),
(0x219010708c6449c14c2b036138e6f80000000,0x2733a319967b3e45a717ccf462b97ed046b89e7044fb8de90550309a6b27b46252b37bc6654e784c681e3609104a815351e4302f4206c6000010100c0805030c538c418125100c53848388a5002400914b124686000e00c200281e0080504c0800404300000b),
(0x225010708c6449c14c2b036138daf80000000,0xaa591d60c42cdda2035b80989cce8c6659ecfa7e8b4e2b57c8c572fda12546b89e70471bd20b1693b09a7068bca142e58c355ef1995315cf09078b06e68171e430584206c604814000040604028180e20cc1396229400204e39022532c4013c02a24140100a04c2908001078000a),
(0x229010708c6449c14c2b036138d6f80000000,0x1399d18e7b3e9fa2d38ad67a315cbf68235c4f34fb8de9166134e2f2850b95ed1859b55eec573c26352b078b02441340545c790c0bd081b18168500001018100a0603a032b48773d2690c4384a388a50008138a40894cb1800ec0c040082900408a64200780009),
(0x231010708c6449c14c2b036138cef80000000,0x9cce8c6659ecfa7e8b4e33d18bf68235c4f382499c6f482c9d40c269c5d42b27b2cdef1973c26352b078b0245434054f21817a10363024000040403020140e30ce4106059440188e66c48e03e41882589c0d21a49002442ca91298003804004040281e014133000008),
(0x234010708c6449c14c2b036138cbf80000000,0x9cce8c73d9f4fc028b56af99f2446a79c4f371bd22ca08ba8566d57bc658ae784c6858361b950d02e3c8bd0830240a0040604028180e30ce4082059444080c75448b1324080d110d52614e080658984a21e49214b7240f0b1a080e430d6594440030060040211c0004),
(0x219011508c6449c14c2b036138e6ea0000000,0x2a93857461097e21a0d7c118a733a319967b3e45af99eae5fb42292546b89e7044fb8e0a8f50309a6b272bda312959b55ef1995315cf09078d8a412209502a2e351e430840d968502b00008100a06038a130ce28125100a1308e38925000a131c8084a231004f00c180500a0140411c0007),
(0x215818508e0449c14c2b03611eea7a0000000,0x22a5d95084fe41d84167800a9d55aae6131cfe8e8b4e2fda1038a2353ce37a45a4ea058b4d64f694acdee927383d032c090dcac6a3c8605e1b181206a2b00008080604028180e128a06129cc488a500061148a43c1e0306104885141e7306111e45045e430c5240e1945401804d8141b08c76c080005),
(0x21a011508c6449c14c2b036138e5ea0000000,0x9cce8c73d9f22d7ccf4eafda08d713ce089f71bd20a8f50309a6b27b46252b36abde332a73c246c5216904a815351e430840d968000202018100a06038c5384408125118c5380618925010a0348228914718a134802811471800d810180780a008081140300404300000b),
(0x254010708c6449c14c2b036138abf80000000,0x4e6746332cf67d3f00a2d5abe67c911a9e71c162d275034e2eb272bd944b36abdd8ae784cac58361b950f02e350bd0830240a0560203028180e28ce408206944428ce03122294020806489c4b316462a48081317196080a638d4494440033050040a00c0004),
(0x216818508e0449c14c2b03611ee97a0000000,0x9d55cc2639fa2d9e9d6840d3ce271bd20b27502c564e57b4a5aa9262cac6c8116950d4790c0bc6048150000404050301c25180e51062693c8080f22896679061803239451790c3804391431790c30cb010632700828c52305b071c87a1674c8028b1a9102c2992a58a0002c08c0c1b08c76c080006),
(0x225011508c6449c14c2b036138daea0000000,0x1399d18ccb3d9f4fd38ad5f2b97ed08a4951ae28238de9058b49d1ec269ca142b27b46166d57bc6654c573c241e521b9a02a2e3c861081b18120502b01018100a0603861310e588a50006131c8084a251000ec0a7306014028290140e11c0009),
(0x219818508e0449c14c2b03611ee67a0000000,0x4e8c263a2a717ed081c524a8d713ce4c9f7a41540b1593da52f74939e560f4084882542b1a8f2180d9686a0002028180e104e51822693c81046591c1123cc1041239471790c1046791411790c288d2081c788c82041230d7061ca2041228d7061cc08092388cf6146814c35382d2464104e51823233c8788e34342e0464002b0bc0f0406c231d80006),
(0x226011508c6449c14c2b036138d9ea0000000,0x2733a31cf67d3f45af99f244eab97ed08a2353ce28238de9058b23d852850b9566d57bc6654e784c681e36290dcd015171e45e840d8c0902b000080c0806038c3384808165112202190c3a86b9080348a261e21188038e41894cb1000e0101801001078920080007),
(0x2a1010708c6449c14c2b0361385ef80000000,0x1399d18e7b3e9fa2d38ad462b91ae279c11c6f482c9d84d38345e50a172bd966f78ca8dce0f16048d0820a8b8f218179603630240ac000202018100a20cc510607944020cc1396229400080d218987510a0035030281e009120a6990800e004000a),
(0x232011508c6449c14c2b036138cdea0000000,0x9cce8c73d9f4fd16be4eafda08d713ce092671bd20b2747a8184a1593d966d57bc6654e784c6a560f1b148a8680a9e430840d8c0902b00008080604038c338440816512062399b12380f90c09448251d8518a134802811471862390c0796510800d8141e028010b4450080007),
(0x238011508c6449c14c2b036138c7ea0000000,0x2733a31cf67c8b56af99f24572fda11492a35e7044fb8e0b1647a8184a17b2cdaaf78cca9cf098d0d8a4412a1a02a2e3c8605e840d968560001018180e304e3102059448080c75448b1324080458986a21e4080e4309659446080c4389859446003605060450140004),
(0x245011508c6449c14c2b036138baea0000000,0x9cce8c73d9f4fd169c5f33d5cbf6823608e37a4162d2747b09a72859395ed1894a89671962c241e3629048f015171a830840d8c0902815800040604028180e6216f5248e8824003801a35820601401029304050040a11c000c),
(0x246011508c6449c14c2b036138b9ea0000000,0x1399d18e7b3e9fa2d5acf922755cd08a2353cf38238de9058b49d1ec269ac9caf68c4a544b36ac658ae78483c6c521b9e02a6a17a103630240a0560001018100a06038a33848081a5110a3380c18925010809444361d0628c1940436152439885a9f203a244800ec141805004078010280007),
(0x10238010708c6449c14c2b036138c7f80000000,0x269c158d204b7b132057c030b319967a0145ab57ccf46b89e7044fb8de9055030a0ca172bd966d57bca98ae784cac5836209a05c6a3c8bcb084181ecfe80010100c0a884065a8523a18080893096561c6080458986a21e480ca9391cf69a4080c4389859446080e4309659446013006c1429005a41dc1206),
(0x245818508e0449c14c2b03611eba7a0000000,0x1350eca8247f58d100bdc0054eaae639fd1d169c67afda10392a353ce279b8de91658b4e50b272bd944f749316560f40cb024372b1a8f2181786c60481a8ac0404050301c259258b7280d79a07a16d026223b24080f228966790628cc2205c79400290d0386515006013305c1b0406c23c080006),
(0x249011508c6449c14c2b036138b6ea0000000,0x4e674639ecf9169c67ab97ed046b89e7044fbd20a8f6134dcaf68c4a544b36ab9e132b0794824413c0545c6a0c0bd081b2d0ac000202020180e284e320a069440284e230e249400003302060140100a0a41e41cc101403004000c),
(0x10258010708c6449c14c2b036138a7f80000000,0x9a784365012fa505a16000c36b0639e80516ad5f33d1ae279c113ee37a41540c269c1964e57b46252a259b55eec573c26562c1b104a878171a8f22f2c210605a3d9d0ece8748080806288f2005a688c8941a7715667a864002452c491c58941a579d4472c6400265a8491c582882389c8d30240809211591598e080a63894494460824c8a08b30940804489c6b3164911867a4030ae001360b060290040a3e7051dc0308)]

private def rows18_41 : Rows := [
(0x10270010708c6449c14c2b0361388ff80000000,0x55cc6659e80516ad5f33d1ae279c11c6f482c5a4ea06134e0ca172bd944b36ab9e131a958b06c54341e05c6a3c8bd08303d938a0e801018140c0707c4a2b91c646bc2b34604002452c492c58080d210d51614e90ce57b42e2460188e4081e6944a1882589c8d30240806489cab30a4888727b40809dc0824c8a08b30940824a8a0ac3096814ce38d2d512400370b029981dc470040206),
(0x246818508e0449c14c2b03611eb97a0000000,0x13aab98e7f4745af99f244eb42069e713cdc6f482c9d62c269ca1caf6513dd24e7958d9022d3c158d4790c0bc604815000080805038603904189a4f28803c822899632a4962dca0b5e681e859d3200a2c69e85b5923ba204861148a43c1e030203c8a2599e418a308a06038e4924952ccc405ae8000bc2703c101206c23c080007),
(0x254011508c6449c14c2b036138abea0000000,0x9cce8c73d9f50116be67c915cbf684524a8d4f38de9058b49d1ec269ac9caf68c4a544b38cb16120f1b1486e543c0545c6a0c2103630240a0560001028180e184a6382049444184a039a2494040806489c4b31644a1ee5b04a6924080a638d449444003805060c101401028030080008),
(0x102b0010708c6449c14c2b0361384ff80000000,0x2ae659ecf8028b56af99e8d713ce08e37a41540c283285caf659b55ef199528dcf09160d8a868410b8f22f2c210605a27141f4020302a210196a1486860623142071e51202092e28230e25020148a389d062207215691b4cf9000c01705005a40500e3000007),
(0x258011508c6449c14c2b036138a7ea0000000,0x2733a31cf67c8b56af99f24572fda11492a36089f7a4591ea069ac9caf68c4a544b36ab16131a958d8a4412a1e02a2e350605e840d968502b00008180e284e3102069448284e030e2494040804489c6b3164080a63894494460036040600a114c1014030040008),
(0x254818508e0449c14c2b03611eab7a0000000,0x13aab98517245fb42072546a79c6f482c9d40b15939652a259a486c811b9e0ac79970605e1b2d0a8000202018100a0709420194e289a4f2020115e334492386100a27248c5782019cc47ca222a043052c2ac6a92203850b2b06a786101cc28c9e52061290e081a5110e013ca194504194962dd2236064000ac281b01),
(0x270011508c6449c14c2b0361388fea0000000,0x4e674639ecfa7e8b56b3e48ae5fb424a8d713cdc6f482c9d1ea050ac9ed18512cdaac584c6a560f1b148a8780a8b8d41817a103630240ac000202018180e184e5102069448184e0316249404080b2388d1510600370366018050450140111c0008),
(0x50703c4081e44e417028c319e03b380000000,0x14fabd60c73f00a2dc0f189a7980d160b4a4ec269c19caf683a454508490b102c61b9e086392c2108c5a38180180e010204a2b20ca6082279404080878144d30e420cc239581944020ce23156194403985219111480a4a167609a67aa40805219110518a0804541c6d21a4002d08260756f40004),
(0x50d03c4081e44e417028c319e03b320000000,0xabd60c75b45b81e31370bca4a9e603451cc16945984d383395ed0748a8a10928483cee78170e488581d118b460390d4180e00018812986089e501060248462a201388128ce680a510081280e680e51102029c8369a501062310e0616480862390c05964808e6148244452029021b0e652560912859d82699ea906014824441462800b82c75bf00003),
(0x286011508c6449c14c2b03613879ea0000000,0x9cce8c73d9fa2d7ccf4eab97ed08a2353ce28238de90547b09a728593da312959b55ef199528dcf09078d8a43741054d4790c1603630240ac000403020180e28cc1202079444882445306b2990080d218987510a0038030601400492010c00280008),
(0x122a8010708c6449c14c2b03613857f80000000,0x55cc6659e8068c8b56af99e8d713ce089f7a41584d38345d42b259bde32c5160d882826c054f22f2c0c0b47b7ec38c50149c2c04060402838250f8ace51c0444c9a03081009913c86b32210110b3484a62210190a2484b620591dc930c8a6a0919d8f2adae22091958e3a9af30202196c1a852882014464931053020218e38c9822800d42b051dc2d0a4bb6902007),
(0x2a1011508c6449c14c2b0361385eea0000000,0x9cce8c73d9fd01169c572fda0e279c124ce37a4164e8f6128566d58cca946c5079482468410545c790c0bc3630240ac000202018100a184c239624940018892081e689ca0030026fd12028020a5070040008),
(0x218303c4081e44e417028c319e03b380000000,0xabd60c73eaf00516ad78c4d1ad1932c182d26134e0ce57b41e52a251b16122c3bc286e82170e072442c0e8e10e0203004080e0ac83115913c80b30a1040e3749a62128589e75198d902010ce6516482000b81098a495fb72fe6c80007),
(0x2b0011508c6449c14c2b0361384fea0000000,0x4e674639ecfd16be67c915cbf684951ae282499c6f482c9d1ea083285cb1859b55ef195183c6c522a1a10415171e430580d8c09000010100c0806038613144081e5122200c98a1206658c00c482549851820112262b0e3906131440848f12000d41404060141140005),
(0x21a103c4081e44e417028c319e03b1a0000000,0x2af5831cf516ad78c4d5ce1794951a9e603464cb060b4984d383241ed078c24610a38483c6cb51ba085c38218e488581d0d4080c00018100a0e0ac62218e08a1812861214c281e5100c53904078e4808a00c0436c9c72061208a089e503128589e75198d90a00c0e3749a62000d01efebf07503),
(0x2c1011508c6449c14c2b0361383eea0000000,0x4e674639ecfd169c56b3d5cbf68451c4f382499c6f482c5a4e8f83395ed1894a8966d58ca8e120f29048f0820a8b8d4181786c604815800080618887285e6944000330160e8f6781441c0a0040008),
(0x14268010708c6449c14c2b03613897f80000000,0x12ea2c74904a6ee8226a0518dccc73d9f00516ad5f33d1af34fb8e0ac269c1a2ea172a8966e784c685841341e18e2e3c8bcb0eb181ecc4938580808060503881009713486c388238c2079a5128e41446092de508833c0055a5e1302022c4361e2628e3240055a5e1320928d6d33dca38a3388c468650002021ca359a3210208b0e4449425820144a492d0338208ae48230e250a331d301340e920519a493a88d7004b438266941e03),
(0x2c4011508c6449c14c2b0361383bea0000000,0x2733a31cf67e8b5f33e48ae5fb424a8d4f3ce08e37a4151ec269ca164e58c4a544b36ac6547091b1486e78410545c6a0c1603630240ac000203020612988081e5110800c4435c987282019e2412cc590202988351e511000d0129006092304014140007),
(0x2c2818508e0449c14c2b03611e3d7a0000000,0x4eaad5731cfa7e8b5f4913abf81b89e72671bd20b2758ca164f6512cdee9251b9c6c81169e0d4790c16060481500008060503840190e189a4f2881348e2616001861148c43c1e02840194e189a4f204019ca47c8313205199ae22831924958550399ed61e219dcd0203191e85b1a903a279061148a43c1e030401924189caf3061148853c1e0324952ccc405ae8000b43408c0f0408c0005),
(0x2d0011508c6449c14c2b0361382fea0000000,0x2733a31cf67e8b5f33e48ae5fb4228e279c11c6f482c5a4e8f50419caf68c4a544b38ca8e123629150f0820a8b8d4182c06c6048140ac040403020140e184a6102079448184a039a249404188078948d3064003603010f4050453040a0040008),
(0x612103c4081e44e417028c319e03b1a0000000,0x28d5ed6539f4fd171370bca4a8d6034560c169309a7064824610928483c6c6640ad42a2e2c0e88c35020301c08050a03e22184862822794042803010db271c81047101247514c0807230a0751482046538a12044c30807205119146002c066f098ad00004),
(0x650303c4081e44e417028c319e03b380000000,0x28d5ca73e00a2e268d6034560c169309a70672c1d44d5842498a2c3ba05af0a1b8e086581d118080c07008100a080454186e21e43080728d119048002802a49bd0e846228890049808),
(0x315818508e0449c14c2b03611eea6a0000000,0xab560c2634e2f99ebf6840d3cf371bd20b1647ac584d38bac9ecb36abdd24c573be4a856351e4302f4206c605a240d0c4cd7782000040503061116470448f3061016471448f304009cc47a2432a05199ae0a89288613144081e32206121646144e080a3092260484780a1192260484780203c862599e42820224e263d661a4f38a2d0390b1a05199ae228298a4f3822b1310d0a40209680bccc48c5240e1945401840191e72a0c19000c8402908c7603),
(0x1022a011508c6449c14c2b036138d5ea0000000,0x6332cf516ad5f33d3aae5fb411b044fb8de90547b09a70650ac9caf659b55ef1962b9e132b078d8a42d209a02a2e351e4302f2c21036302d1ecfe800000808060402a0329dcd0bcc990a13480281d4321000914b1c4496123115ed0402872202196c128e8918b4a8888442f01cd78d029161149cd43ca98c04a18203488251d85188230e270bca090a1300e351250108200e270bca69080089723446c388038a41894cb1800ec3aca67da10480105)]

private def rows18_42 : Rows := [
(0x1024a011508c6449c14c2b036138b5ea0000000,0x1512cea8460367c9822c801ac54c3b2a19087d63440b2006a86332cf516be67a755cd046b89e7044fb8de90547b09a70659395ed18512cdaaf762b9e132b078d8a42d209e02a2e3c8605e580d8c0b47b3a1d8000202018100c484065a8501a184002452c711258818256286e3a648900762c4f2a2462961402468452288e3201a694429008b3050a8898184d200a074948904ca2012b80d8023909b28010519f00c4706),
(0x1028a011508c6449c14c2b03613875ea0000000,0x15831cf516ad5f33d3abf46b8a089f71bd20a8f69ac9ed1894acdef199528d8a0f1b1485a41410545c6a3c8605e584206c605a3a1d96afa00008080604028180e80ced3152e7864284d200a0750c84002452c71125848c47734100a1e8808c2990a58a4914c2538ed0422914c35388d0c60288c3201c79442280c1209479446890025a0cf2b2481c617a4ab336400390b0600102909010c006),
(0x102a2011508c6449c14c2b0361385dea0000000,0x269c0d15a04b72a0ac5840325319967a8b56af99e9d572fda08d713ce08e37a4164e8f83285caf659bde332a51b9e1236290b4d0820a8b8d4790c0bcb0840d8c0b44e283e8000202018100a941a7715667a86880865b04a1a24188f2201b1794c3041228d90510e9414171563634c945c67894463463003220951614618887301e59442188c5201c794429008b8a02a389890567524052320284c038d44940401380c005090380004),
(0x345818508e0449c14c2b03611eba3a0000000,0x156ac184c73e4e2f99ebf6840e289e713cdc6f482c5962c269ac9caf648ace32923ba04f06a3c8605e580d8c0b47b1a138fecd77830000202018100a1840491c5133ca10027311e890ca28c52305b071c82041230d7061ca184a4102078c8c18482814f2044c1848639602944020c268941211e0204668941211e0100ef30649410693ce08ac4c434293ce28b40e42c6901e2620261ad2909c67a0602b52901867a02222d2290d0386515006003510c187606c230040006),
(0x102c2011508c6449c14c2b0361383dea0000000,0x55ccb3d45af99e9d572fda0e279c11c6f482c5a4e8f6134dcaf68c4a544b36aa8d8a0f1b1485a78410545c790c0bcb01b181689c50743e5d20202018100a06039210196a140e8624329dcd03cd1824329dcd23c31824329dcd03c3182451b8268a9a48062291b133c0e90800c8435c5872a43115ed0403170622988071e51086229c8069a5108a11820612887906201e240bcc5924022cc142a22624022e280a8e2620131d892ac6a9000e43c140280303),
(0x102c8011508c6449c14c2b03613837ea0000000,0xac18e7c8b56af99eae5fb424a8d713ce089f71bd20a8f6134d64f68c4a544b37ba8dcf09078d8a4413c2085c6a3c8605e584206c605a1a0d56c00010100c0848c4773410321e62d414020492620809138992598a080911897261ca080a62094794468808142c4a2c981009238e26404a80ce67a4ae0b64003808a41a1424181bcc106),
(0x102e0011508c6449c14c2b0361381fea0000000,0x15831cfa7e8b5f33d5cbf68495c4f38238de9058b49d1f0650b95eca259b55eea373c241e36291a0f015171a8f21817961081b1816890341a800080862d414020492628802452c6814981009238e26404a08047890ab30e4814ce38d4d4864284c038d449404003506685096703b2480006),
(0x394818508e0449c14c2b03611e6b6a0000000,0x55ab06131cfe8c8b5f33d7ed081c513ce279b8de9058b23d62c28bac9caf659b5546c507948a8822b1a8302f2c06c605a3d8d0c4cd040100c0a0603a05199ae0a8928861314e2812320020188c579e5120a300646240e2882019cc57925110a300646140e488a308a06048f12020248655c5873020148653c5e430e203c819250519e238d0d0b80991e00ac478a183906101cc57c05120e2911e34012d08c524001945421800d43f0708c1b03),
(0x3b0818508e0449c14c2b03611e4f4a0000000,0x14fab14cc34045af99f245fb42071446b89e72671bd20b1647ac62ea1592cdaaf751b15ce0f33150ac790c0bcb01b1816890620402800020201841019e3248a78820119e3248a7882011cc37965120613104081e5128a4348e08214110623142071e5120203106261e512840099e3248a78840095e33489138a43a0c09292110403906141a4f2800cc2c1b08c0003),
(0x10662011508c6449c14c2b0361389dea0000000,0x4bd32a18c17ccab009a105a157319967d4645ab57ccf4eafda08d713ce08e37a4162c8f6134dcaf651355eee784c681e36291a0f10b75060b0840d968c0dd2737dd09302018100a060384a2b20c0291c2f29a21880491c2f29a23041228d90510e284d000d32508e1880491caf3062304b010d52480e90c4773490345e90c47734900c5e284d010d52480e1880491c2f31621888579c0d0c649008b3062a40d83160190d20538e80645624e61ad4080d218987510a814c3538ed0c92304b010d4f480e824c57b82d53063147010649700e9008142c6a2c58200e118966944a188879442d281e9008b3050a88982081108e4f414e9008142c4a2c58013919b3c0202),
(0x122a8011508c6449c14c2b03613857ea0000000,0x1530eca86421f58d102ca090d55ee6639ed1916be67ab97ed08a235c5044fbd20a8f6134d42b27b2cdef196283c6c5220a09b02e3c8605e580d8c0b4fd870d2029300008100a0e0ace51c0414c9a03081009913c86b3020112461b0a78820112462b0e38a03395ed338324a033b4c5939e14a0591dc908cca69800914b1a0c98a091958e3a9af30202196c1a85288203148251e511a2022cc142a426004d432cf2ec1303),
(0x251013408d844e417028c31926aecb0000000,0x1399d18e7d3f4e381e30270bca071492a3580d1932c182d293a3d4090593d944b36ac658b098d4ac6c5209150f038218e488841d1186200010100c080503861388c0896502062248253458038e00c0436c9e53000dc0f0811001b34526c00007),
(0x270013408d844e417028c319268fcb0000000,0x1399d18ccb3d9f50002e078c0a272446b01a32658305a52747a8120a28c8d8a4662a1a0f038218e5083a18808080604028180e0806638a0594480804489caf30e40806731232808a0806790a058988002d04c241c44c0004),
(0x545818508e0449c14c2b036114ff3a0000000,0x151ab95cc33e56af99f025fb4228af713ce08e37a4162cb1942c9cb297bc6524c5959dd02152b1a9d41817a106048120cc040604028502b28cd0385d19088939a540a2683d492d81402078a9e935c340a078a9e931644022683d4204d038d91900a20c20894d2140e20462894d2040e28872301aa71c8200323096a61ca184a4102078c8c28c52305b071c82041230d7061ca184e2291e69440184e0291e69444290c2185479400290c0185479404100f2311ea404a93ce08ac4c434293ce28b40e42c6928c28380d430a928c08304b4388100d23854f4106080f218966790a10072290ea784c10072214ea784c00311a1db062f80004),
(0x2a8013408d844e417028c3192657cb0000000,0x2733a31cf67e01703c60513922355f264fc591ec24828566d57bc6654a373c246c52331a10438219e472441d0c4560202020180e080c320a07944a080c238e25940808087309e59446002e036100144c0004),
(0x14268011508c6449c14c2b03613897ea0000000,0x55cc6659ea2d5abe67ab97ed08a235e70471c151f0650ac944e784c681e3629104d0c70a8b8f21817961d61b1816868bd4980004080503081009713486c38e3148a17c1a4320530d4e3b432482022c4361e262a092996a1b1cd08a1348028114719233b4c55b9e0808009cc38a5622a0928d6d33dca388238c2079a5128a3388c169250002021ca359a3212200914b3a05262200914b120f262200914c120f258801446192d053880144a192d0338a118206128879000c449a567c0503),
(0x2c4013408d844e417028c319263bcb0000000,0x1399d18e7d3fa0005c0f18144e488d4f2c1a51647b09a690512ce3236330dcf0821c1a872441d0c4040403020180e080662920794440806439a2594040808728de6944408066292123c440806539a3224045a18f5248d88a400290644c0002),
(0x2d0013408d844e417028c319262fcb0000000,0x9cce8c73d9fd0002e078c0a272446b01a32658305a52747a8120a28ca8ca4662a1e10438218e4883a18808080604028180e0806628a079448080468948e38e4080478948d30e40806539a321408002c04c26cd44c0004),
(0x2e0013408d844e417028c319261fcb0000000,0x1399d18e7b3fa0005c0f18144e488d603464cb060b4a4e8f48285451929198d078410e08639220e8622b010100c0805030201988281e51282019882848f1282011e242bcc39020190e68c85028622182061e512800ac17096100003),
(0x525830708e0449c14c2b036114f8d80000000,0xa9876543210fac6881668092aa356ac5c8ae61a0a715abe67c093abf682795ee37a41562c269ca120e57b2cdab2a62c24242d0a958f21817a1036302d1ec6a64403e80002020942013184e61022593c828872011aa71cc080474bcab1a24080893898f59864840762c51321e78022620f21ad2409206a9e50ba4100b219107504c0136081fc1bc282304),
(0x545830708e0449c14c2b036114f8b80000000,0x2a356ac5c8ae619f2715abe67c093abf682795ee37a41584d359395ec916abdd8ae7848b0ee1216854706a0c0bd081b181ec4835323e800020201810250804ca21c8046a9c7302011d2f32c689020224e263d6618400bc834492638622a4e073da608400bcc34c904392101d8b144a879004898a099eb90403486441d412800e0247f2981bc282305),
(0x102c1013408d844e417028c319263ecb0000000,0xac18e7e9c703c604e17940e288d57b01a2b060b4a4e8f6134d20b251355eea362b9e12362919824821c10cd43922161083a23168f6341a800080604038e1040a37c9a430e1040836c9e530e1040436c9e53083144e1649662862244e1649662a0009dcd1a4d27883144c15c9872862215713280c9020291b233c4e386209e2402cc59062218a161e51006209a25028e490c03c882815211800d83708071840040005),
(0x102c8013408d844e417028c3192637cb0000000,0xab98ccb3d9f805c0f18144e488d57b01a29f58305a48f6134d20f6512cd47091b148cc413c2087043350e488841d0c44e2a7cc2c04080607c442b08247734501c5e080f010db2794c080a46c4cf13a4082457b471141c080b1189b271c80806481c4f29a4080478906f3164080468946e3924080478946d3124908855a06a3b2290cc75244b2b2000340bc21af43c0144c0006),
(0x14243013408d844e417028c31926bccb0000000,0x2ae6332d0003464e382048d57b01a2b060b4a2c8f6134d20b27b355cf098d0d8a466091e18e38219a8f23922161d63a23168f64e7824c04040403083115713480c3a0101dcd348697a0101d2d3486e78c104043749253862215713480c3a0009d2d32c6e7800d018010e81c111af05)]

private def rows18_43 : Rows := [
(0x2310507081e449c14c2b0361e0cef80000000,0x4eaae659f4feb68b4e2f99e8c5fb424a8d713ce4cb071bd24ea06134e0ca17b41daaf7844a9cf2b078b024543410c302f4206c607b301ca6635743e65800010100c0c0705a22185aa320ee90411c8a451e2030c1048432458538a33484081dc408623482071e2520201164341cca20a419a470bc4080a419e460bc4081696220f0354491cd90d0a2c60912400910b1a4aa60a33482071e02202011a43414ea22400910b124aa6000f438b918803c2c0504c0804006034000b),
(0x2340507081e449c14c2b0361e0cbf80000000,0x4eaae659f4feb60145af99f244f2c1c6f48b309a70650b561109958b06c372a1a0862f420c0f67215008080604028181630ce02922294020807211227518a30c2489c5028246a5c883c4b516473525509e382245224b081316898002b06be0b1412c2b0477004022e0000a),
(0x515838508e0449c14c2b0361147a6a0000000,0x2a356ac15cc33e9fa715abe5fb4206af71411c6f482a3d84d372bd9aaf751b15ce811b8e0d41817960363024090ec8045000080e0302818250804c6129cc488a500061216460444780a230c8071e4a08e01052f22c6891440196c140a890a21c8c06a9c720800c8c25a9872800d01c1bc28231d80005),
(0x2540507081e449c14c2b0361e0abf80000000,0x9d55cc665a100516be67c913ce37a45a4ea069c19ed075135610c5848b06c372a1e0862f18180e42a010100c08050301c1628ce03122294020807211227514c08092194d1608e0804690d053a8828c2289c8d30240807220a2651ca0807230a27514838cb011232680c910c763c4b2a6039470011af888c0824c520913096002c0bbe30c1dec30040206),
(0x2610507081e449c14c2b0361e09ef80000000,0x9d18e7d5b45a7118bf68235c4f35838de9166134e0ca172bda0ea26ac218a0f16048d078218605e840d8c0c072998d5d000010100c080503222185ca3a08d906221627034c19081048433458538623c82069a25202011a43414ea202011643418ea20c5192470bc4080a419e460bc4082043996f1b0b190a3308e47065000c51c04493dc03948924206b1c25800c8300101b0c18804c2c0007),
(0x545838508e0449c14c2b0361147a3a0000000,0xab562e45730cfd38ad5f33e04bf6840d3caf7138de90558b09a6e57b245aaf751b15ce77408482a382b0605e580d8c0b47b12190ec8a000101c08184868941211e028872011aa71cc380414bccb1a247a4e28b40e42c67a4e08ac4c4342100d23854f410640122628e67ae4003407c181bc282304),
(0x2c10507081e449c14c2b0361e03ef80000000,0x13aab98e848b4e2f99e8c46b89e7265838de9276134e0ce57b41e52a26ac2146c5078b06c124110c30580d8c0c07e998d4000202018100a1105862285b13280e90c5192470bc4080c4196470bc4080a408e46142203a495b5883ba0050817c4c258d8728a309246142203883116460c220388309646142203948924206b1c25800cc28080180160403012a6c319e188020b),
(0x2c40507081e449c14c2b0361e03bf80000000,0x2755731d08028b5f33e488d4f389c6f48b49d84d3834a1caa26abde10a3738b06c373c208862f18180fd331500810190e05a200910b1bcaa60201c8e28994428c41964703c2280201924289caa314892c204c5a26000b016c400505b22a605),
(0x182300505081e449c14c2b0361e0cffa0000000,0x4f28da916ae5fb4228b071bd22ca0844246c541710c301b3f200000404028321c0f88856160805129872510e1803121852514e1003121872514e0804490d472c4c1841121852514e1040339232518a080433123251ca0804339232518a1003129872510e184863821191441841121850514e00210bb99b602),
(0x182700505081e449c14c2b0361e08ffa0000000,0x27da8cb3eb022d5cbf68235c4b071bd140d350bd944d57bb15cf2b078d8a8683c294301b440d09c8a00020140c0c8702c2b08062315478c88204d010d87480a184e410246844a290c7101e38482290e6101e3848210061315478c8810061395468c88104033123251ca002c086fad96edba2f6d0bccbf08),
(0x182d00505081e449c14c2b0361e02ffa0000000,0x13ed4659f58116ae5fb411ae25838de91650309a6e57b4a544d551b141e362a1e104a50c06ce434271d8000806038321c0b0ac20188c551e3220813404361d2028612904091e11304100ce48c94530a431c4078e120840184e551a322220506425958818c43944078e120800b421beb7af7bd8bdb40bf07),
(0x60b0507081e449c14c2b0361e0f4f80000000,0xabd60c6659f805169c5f33d1ae24fb8de9166134e0ce57b41daaf784315ce2c1b0b45e302d180e47e44265544e7c820140c0707ca4308e38865000c43942078e1211000912b13caa620431d911acb27a2f330e472d05820f330e472d2588a230ce470651020f230a65b92788209314822cc2482092d48230e2482019642498ea20201c88551d22320f330e472e45882092d49230e3402011643418ea20201c8a451d223000b8430cb846203),
(0x60d0507081e449c14c2b0361e0f2f80000000,0x157319967c8b4e2f918bf68495c4f34fb8de8c269c19caf66abde10c57383c6c121b8605e580d8c0b460391f910aa270d4000404028180e3103228d90880e290c138e22940028cc2391c1940028ce2311a19400204c0395839444204e03156394448bc8c2996e41e0310310164f608e90c454b430229c8bccc391cb416083c8c2996e49e283ccc391cb49621007229147484c810c763c6b2ca200310e00),
(0x21a40507081e449c14c2b0361e0ff580000000,0x14fac14cc74200a2d7ccf923cdc7166134e0c9083bdd8b1a16199f243178c1fb1f271d0a00204028180e0e094502b080c4395838c840807211628510e62e29081e88114080669104c39620824b311115158080c4389858c86080c4289878c8608086289878c860805219111514c0805220d07514c810c763c6b2c640804588d063a889204a381ab714200290d30ad36adc02df0d06),
(0x22a40507081e449c14c2b0361e05bf80000000,0x2af5831cfc028b5f33d1a9e79b8de91693b4e0cf67bc2146c5848b06c3734208862f18168f6fd8f9c8fc4e743e6380202020140c0e094502b290e6101e38242080649184c29e28840452cd21a18290c7081e3830408086289878a060822b3115240d80807238a26510a810c763c6b2c640806490a27328a5224b08131689800320a30ad30b4b7c340106),
(0x2b0015408c6449c14c2b0361384fab0000000,0x9cce8c73d9f8055abe67c4e488d714124ce37a4164e8f502863091518d8a4772a2085c6a17960365a24008080604028180e0806530a07944808044898ac38e49218a7a4cd7116002c0381b5c0600004),
(0x225898308e0449c14c2b03611eda7c0000000,0x13aab184c75c4e231a1254f389e70471bd20b2758b09a6a159395ecb36aa481e81090dcd06a3c96036301e129b9321aad4000202018100a060384a283802f2091259461844791011794c1844491c112bcc188869142e3820080ef289724106908657340933e03802f2897241065a1920bd474c400035081fc032f9c10230f4530e004000a),
(0x245898308e0449c14c2b03611eba7c0000000,0x2755631d71169c46279e70471bd20b2758b09a6b2512cdee9273cac1e81091e0d4792c0c0784a990d56a0001018100c070946111e44045e6286111247044cf28e00bca25c90418832c82081e223062216460b8e080e00bcc25c90418203bcc25c9041a42199ae024af81e101d881447259686482f51d310000b0287f048be704084530e0040009),
(0x264898c08e044e417028c3191e9b730000000,0x27556b918402e078c0a488d4f239a4b16134d42b27b2896692738d9f237341e0d4792c0e88c216e0a8040403020140c070a020148a43c1e33020148c43c1e3286008a272a0c4782019cc47ca222820111e32c4d23a05338205352492062912a0302e90e313c8094505086221d92020265800b0249901),
(0x2c4898308e0449c14c2b03611e3b7c0000000,0x13aab184c60145c913ce279c11c6f482ac584d35928966a3738b102373c1a8f2301e129b82a01010100a0603838190804490cf133ca8802442c6a2bd818452010f1798a18407291f2144c08067291f2144c0806490a272bcc784076207214561840438a322bcc28866385d280080804470cf133ca00290a265152f8c304),
(0x102a1015408c6449c14c2b0361385eab0000000,0x4509922bb04cbb90d0b20070b034cea8472167cd102c801a2c5091a2b384ef290d0b20064b034eca86521f58d102c8018ad60c73f4e2b57ccf572fda114713ce08e37a4164e8f6134d64f648bdd46e71b148ee12342082a2e350605e584206c605a240d06a0404028180e18492014d0888e188f2205b1794c080d228d90510e2802730a0990c838c52281f06902208263822890ca30412209516146188b2305b171c8204123097161c6188258980e392428c2281c8d30242041210d7161cc080668144a21e4888666b8880be4204121897161cc28c0281c8d30649218b7288d79920433111cd8e448b91500a050013fc000a),
(0x325898308e0449c14c2b03611eda580000000,0x156ac184c69c463411ae279c55c6f482ac584d350ac9ecb36ab9e562c333e46e56351e4b47b1e3707a3e020280002040302025080e818966790a188859180e3860188859182e38201040341c92315e28a4d30d10485c188a7311a1940020cc728a2194001002341c92315e310b218611508e204c038d8594443149008a4e50060804341c92315e188b0081a671c80804538d0693c8100a81864f498e1002441c7233ca002d1000),
(0x345898308e0449c14c2b03611eba380000000,0x156ac184c69c67a31a12546bce091571bd20ab169ac944b36abddcf2b161dd6ae8090dcd4790d8c0f63c6e0f47c04060000408050884a28080e818966790a188869140e3860188869142e3820709b0424662be41040341c92299e1002341c92299e20ca730a219400290d218611508e080c43898592063149008a4e50060804341c92299e188b0081a671c81002441c722bcc0804638d0593c800310e00),
(0x122a80507081e449c14c2b0361e057f80000000,0x17331cf8028b5f33dc4f3583d185067b41def0851c246d0a209a104d8218bcb08418169fa723f335f2020202041044644494530208b148224c25820119041b0e58841044a454903322100988248cb5020144a45310330208898440d4b322100968248cc5020111111b0aa30201446444947302088a4440d4b30201124389cca28a3399301380d90208b148248c258009c387740cbbc340105)]

private def rows18_44 : Rows := [
(0x10623015408c6449c14c2b036138dcab0000000,0x157b998e7c014e2f99e8d71411c6f482c591ed372bd922b362b9e131a1b148ee6885ba830584206cb47b303749cce743e9fe0202030a1040834c94239200914b2a050608330a4703ca188623124703ca188202c0c34c9423a4311dcd2403178a104043549263862215e73341192287b88c6984b9201015893c86b50a3124e0741a609200920b2bc4a6020224e364166292009d8b2bc4a802018a05224d238823440393d0138202c8e251126182029e42819232000bc48b91500a0080105),
(0x3c4898308e0449c14c2b03611e3b380000000,0x156ac5c8c26300a2d9f2446a79c4f38ab8de90558b4d64b3518d96ae81ba08d479181ec783d1f188080c010281c22128a020194e28a08f3081044435c9872820112433c4cf29c26c109198af904100d07248a67881044e36496628c524002939411820111c33c4cf282010d07248a67841011071c8af3020118e34164f2000ac2c997050503),
(0x664898c08e044e417028c319169b730000000,0xab560c26300b81e30246abda3044734962a172bd94492738d9f2373c0e0ac581d118b432990cdbac702008140c070884a100c8a06008a272a0c47820191e72c8c2882019cc579232102029cc468e5010a0304e271209186101cc47ca2228a03046271e092020218e383cb11020188e479a51286100a272c8c478c590a004914e0882195923a80b302019cc57922e10e313c80945050800b8389901),
(0x182300507081e449c14c2b0361e0cff80000000,0x5131cf8028b5f33dc4f371bd22ca050c22122c1b150d0430c160365a4c939000202028180e0805128d07510c1041121872514e0804588c923a8c0804620e27928a1841121852514e0804488e472a8c080475448b28d0080465448c28d030c8710211914210464882472a8c0806488a472a8c00210bb99b6b96e4b8ee206),
(0x182700507081e449c14c2b0361e08ff80000000,0xc6659f00516be67b89e6b071bd22ca069a85caf651355eec573cac58362a1a0f0a517960605a3da209c8a7cba5dc0202020140c0805128d12510e290c7101e382421041120d12514e08043291478a0c290674982f102008043395468a0828cd2005c78088290cf0820748c408043399458a0808062311478c8a080474446b22a4290e69400908de002e0c6edbabd6f46f8bd1df0b08),
(0x122a8015408c6449c14c2b03613857ab0000000,0x1530cea8462167cd102ce0924d4c3b2a19087d63440b38243357319967c01a32b57ccf89a35c4f34fbd20a8f6134d42b27b245aaa362c246c523b904d0826c0b8f22f2c0c0b47b7ec384ec6498080c0a06038382b3947010132690208044918ac38e280ce57b42e049280ca77342f049281647724030a9a080865b06a14a2080449186c3962080856184a1c64909e4720663b62909c67a0642b62310511824c4142080865b04a1ca202350c2ec010600004),
(0xa94898c08e044e417028c3191e6b730000000,0x2ac6131d0402e078c091a9e68b4a4eb159395ecb3490d8812c2a208ac6a3cbacb47b3ea61522455ad5d402050382019cc579251102020e06144f22820188c579e5120202c64d33c7071e219d8b0a41241c5019b1128288205099b12281271c5019b01282988c5240609454208c5240409394308e21bc80925050861014e28c8cf2020834c54c5e471e238d2b0b012406221d92020265800a03f0701),
(0x182d00507081e449c14c2b0361e02ff80000000,0x172319967c0145af99eb071bd22ca06134dcaf694a89aaa3628b06c543c2094a2f2c0c0b472271d9d0e97700808080603820144c34494428c43944078e09082010ce65162820a431c4178e12006229c2069a51202010ce551a282020188c451e3228201448344946282010cc551e2820a43982078e1210a33480171e0220c43bc2081523104100ce48c945302010ca451e28302018a51220c550c429e500242378c43942078e121000ac46f7bd8f4c2da72f6d007),
(0x207015508c6449c14c2b036138f8aa0000000,0x13a32cf67c674e2b57ccf4eafda09e713ce08e37a4162d276134e0ce57b462529159bddcf098d03c6c12168dc5c6a17a1036302d140000202018100a0603a400914b120e962400996a120a96000dc0ae90b40101814be4b508004c401e254000d),
(0x182e00507081e449c14c2b0361e01ff80000000,0x319967c0145af99e8d713cd60e37a45984d394285caf6513dd46e7160d8d0784129430584206cb47b27191dc0202028180e0822a62c4919108840452c521a188840442c521a9828cd2005c780880804520d07544c0804620d07544a0804720d06544a0804430e27928a0804339632510c08044544ab30d010460395468c88314649404f038e8802442c4f1a9808043315478c88002c0e1dc936f83b04),
(0x209015508c6449c14c2b036138f6aa0000000,0x9a9467b3e33a2d38ae684524a8d713cd3ee347b4e0d2859395ec916abde54c573c241e36091042a6a0c21036351f808080805030813446261e4028a110e27040c490a119cc294600208219cc1945e028a2198e1945c020a219cc1945a02081018e294583288101cc29456328a1018e2945432082018e1945032800b8280001),
(0x20b015508c6449c14c2b036138f4aa0000000,0x4e8cb3b9ecf938ad5f33d3aae5fb41c4f3824993ee37a4162c8f6134e0cb272bda312948acdef2a73c26340f290485a41171a85e840d8c0b43f000080808050314862dd103526924952dd003c2c6a400acc44a14362400914b1a0e962400996a1a0a960203484361d442800e4182d0a401052f92d40a0800601310078000d),
(0x21a4898308e0449c14c2b03611eff580000000,0x2ad58b914cc60145b3e488d79c122ae37a49d62c2482c9662c1b3e4ac6a1847c78dc1eb78a0ef0102018100e094560e7840762c7214500804538d0693c87802762c6914501040730d1279480806638a2823ca200c1395838a8408047311057b0608047311057c86310b21821150820804470cf12bcc1040341c92315e002a0bc1c9945595c44c306),
(0x22a4898308e0449c14c2b03611e5b7c0000000,0x55ab06131d78028b67a79e6e37a2c584a1592cd462c409a1045635160605a3dc3a3e3c38b707ade96008100a06038382b780276206914568802b311ea40d808067311057c4418452010f1794c0804470cf12bcc080c4389858a06080c4395838a04784078a0521b160822b311f240d808062311e7944a784076207214561840438a3233ca002b0c30b11c1cc304),
(0x216015508c6449c14c2b036138e9aa0000000,0x4e8cb3b9ecfa7e8b56af99e9d5fb413ce279c11c6f48b49d40c269b95ed1894a4566d57bca9cf1a078d85a372a0b8d42f4206c604815000040403020140e5a59043c2d5124003701ba4010181e052f92d4260b710254000c),
(0x4225898308e0449414c2b03611eda7c0000000,0xaad58be614e2f9e28c68279c50471bd20ab16134d42b259b565492078b1021234158d4eb18168f6213eb707a0001010140e78407620511a5610066385c593c810067315e49382184e61022593c8714466c00a1a64708659340933e0602414bcc82396780276206914960806438a4b33ca080ef2896e4106184e0311057c4420c22918f0044a602414a0cf2396884eb311ec40e4100b2185cf498e002c0f70b121d87f04),
(0x4245898308e0449414c2b03611eba7c0000000,0x2ad58b917cc33f4e2f99ef1463413d0471bd24eb16134d64f694a89aa92078b102123c158f2580d8c0f621251c5b83d7d8000808050304019cc57924e08203bca25c9041a05199b22285171c2199b2024af8062202053b832318092dc90a08678203bca25b9041861380a4419f111809052833c8e5820218e26164b1a213910b1b0af90a200e460c0e470403486173d253800c03712708762987f0200107),
(0x21a015508c6449c14c2b036138e5aa0000000,0x13a32cee7b3e45ab57ccf4eab97ed0713ce089f71c1540c269b95ed1848acdaaf795315cf098d03ca42d209505c6a0c0bd081b18168540001018100e89802620ae3aa4080d210d87510a280418986a21e45a59043c2d5124621404c8c48b960035050a401029100982dc400311c000a),
(0x4264898c08e044c417028c3191e9b730000000,0x556ad58b917cc26300b81e302922353cc068bcd1cd2612c924e71b9e21656351e65c5823168643c6e0900802030384a2b0806420191e72c8c28820111e3344b23820114e371a4f202029cc26924e186008a272a0c478e32444093d65082013c837464538e313c8094505086221d92020265800b4249901),
(0x8207898c08e044e417028c3191ef8730000000,0x1583098c029c703c53cd14734a4eb161395ecb36ab9e56817c8b46e6a2c0e88c5a1937264dd6f1416ac7750080808050301c22080644a28310b108e12500e290d108e12500e38c4f201125942080859184e38e028024740ea134c080869144e38e0080864946e38a00824d315f048dc080a7311a3940420cc2395819440314901822e51c22802638a087106290c308227940438c52215f1400c08052291f048cc08052311f048ca3886f201125942188923818f598208052215f048cc080869146e38a0788725a00909d800311500),
(0x21a40707081e449c14c2b0361e0f8580000000,0x29f58b914cc60145a717ccf9227960e37a30a0cf66abdd24c5848b1aef9090de1643178c1fa7299941d32d01020140c0e0ac201208551d2330201124349caa30201486444525320431d8f1acb1902011623418ea20201488341947282011d281ac8a9000b01cc2b4dc02df0db540107),
(0xa28c898308e0449c14c2b03611e737c0000000,0x61318040a8b67a79e6c269b95ecb34903d02f941360d458181edfa4a6e375bd0101038e00bcc25a5041880095913a84b30203bca25c90418c5240228c94018c42c460849420881300e3616321020310e26162818c42c4408314308e008d0f224ab1062291d03c80d3020215913c84b3081015913c84b302091d882bc715820218e560e32106229cc46865000c5240028b94119e85b1a90382790007c44fd430c4a51c105),
(0x205015c08c6449c14c2b036138faa30000000,0x9a9467b3e33a715b135734229254f3891ce37a23da706942c9caf648b55ef2a62b9e1236090dc2a6a0c2103635280080c0805030813444361e402862248017990728a101cc394602208311cc1945e028a1018e3945422083118e1945002800b8198b629896200005),
(0x207015c08c6449c14c2b036138f8a30000000,0x4e8cb3b9ecf8029c56afa269e713ce088e71bd20b2747b09a706942c9caf68c24566d57bca98ae784c686c40168dc5c6a0c210605001018100a0603a28619e450dcb9062215123b80f320952dd203c2c68202c88251e06198952dd203c304169531b203c3041495b1b203830402029a12130675000d420010500ebc80a1740311c0009)]

private def rows18_45 : Rows := [
(0x215015c08c6449c14c2b036138eaa30000000,0x13a32cf67c674e2b57ccf89ab97ed08a2353ce279c111ce37a4151ea083395ed2948acdaaf795315cf1a958d88052090dca815171a8302f4206c603500008080604028180e8a1cd6286b79a4080b2209478186284d2209478806080a68484c19d418885448ee03cc90864720e9035e9002482cc912989002452ce91418908646a0c9039e003d090045dbc80311c0006),
(0x813407070816449c14c2b0361e0f8c80000000,0x29f5630cfeb60145a717ccf92279c5045838de88f6134d20e57b355ef08628b0a412858e0862f181ec7a881a808080a06040321c09858822982079e481820218a261e481820545091b242582011d041acc5908229c2079a481820111281acaa9000c0180001),
(0x234015308d844e417028c31926cbac0000000,0x4e8cb3d9f004ce8b703c605244f30160d28b28184d350c6122b36abddcf098d0b0a4372a1a070431ca10745a15008080604028180e080c7444ad13a40806589c4d21a4080658984e21e4080648984829e40809218907798a080f2309a4794608092189e641ca080d2389c44146002f08004fe44c0004),
(0x255015c08c6449c14c2b036138aaa30000000,0x13b9ecf95abe67c4d5cbf8a4951ae279c11c6f482c9d1ec269c1964e58c4a522a26abdd8ae784cac6c40291dc24372a1e02a2e351e4302f2c21036302d1ed496397033500922a8358b2a1c190a100e123444a39286388f508cb912863cce5888a9128729ed32d8290a3105b23440e3862215f2334083862299b202027712873ccc6904a9000dc280142004bc80a1741411c0009),
(0x270015c08c6449c14c2b0361388fa30000000,0x274659ecf8020533ab57ccf89c911ae279c124c8f5034d42b27b24544d573c2480522a1a0f02e3516108302d0a8040604028180e0823282c4c19d40804589c9030e418885448ee03cc002e036605d0041411c0006),
(0x25a015508c6449c14c2b036138a5aa0000000,0x13b9e4f6828b56af99e9d572fda0e279c124ce37a4162ca06134dcaf68c4a544b36ab9e131a9583ca47716904a8780a8b8d4790c0bcb0840d8c0b47b5258e5c0cd40645218e5c4cd48244a18e5bccd51244a18f5388d59a4735e388925822462126591c053e44a18a7accd712438242206262ac628242306243a8618645312003a4400350a00406038040780006),
(0x207016508c6449c14c2b036138f89a0000000,0x13a32cfa7e6745a715acf4eab97ed04f389e70471bd20b276141a2f2848395ed2948acdaaf773c26352b078d8242d1b8545c6a0c0bd08302d140000202018100a06038e3215f10b41090a03488251d011a400992a2204b6241030e44c14258813c8c08156310c0089522206c2800ec1801028200100005),
(0x215016508c6449c14c2b036138ea9a0000000,0x4e8cb3b9f4fd38be67ab97ed08a2353cf38238de9058b49d40c269a4164e57b4a522b36abdd8ae784c6a560f1b0486e540a8b8302f4206c60481a800040403020180e88ced3160e7864184a489c1011a45a58883c0d51246214e5a4cf8824184e5912223400280d2389444046003b0602801078130080006),
(0x219016508c6449c14c2b036138e69a0000000,0x274659dcf938ad67ab97ed08a235c4f39327dc6f482c5940c269c5d20b272bda529159bde54c573c26340f1b19824412a0545c1817a1036302d0d4000202018100a06038a231d111b40e90813c8c25960018e11c8c22460029696220f0354491885396933e20908100d723404c38a0348e2511011800f01c140041e04c0005),
(0x10a83017008c6449c14c2b0361387c8f0000000,0x2ae6332cf402054e2b59ee279c122a8f6141920b272bd922b373c24a4663ba09f42e3c960607b251c5b83e5ec2e200203028180e110ac6221a45038e1886221cc5786510062934c5845e170e21c0a07a5a40820324625418538202c8e2341441862216513b80f30c5244029390118208496913067502054a0931cac5800c029b70500103),
(0x2250983081e449c14c2b0361e0da7c0000000,0x2755731cfeb88b4e33d18d04f389e6b071bd24ec269c1a50a172bda0ed5844a9240f40848d0151716036303d8f0943585000040404028180e20cc128a279400080e428d66920480865534c9249c188a6381c48482808a34b48a349c5a249081ac79d4080f230965410600320701b0f01114c39160040008),
(0x2450983081e449c14c2b0361e0ba7c0000000,0x4eaae63a0571169c67a324a9e57bcd60e37a49d84d3834a1caf683ca5449207a0424780a8b8b01b380f094dc990d61400010100c080503883284c289e5000832c82081e22306220605038f23020390a259a4818203c8c2595041a021994e2a48d91c9829ec121a692495358813e00586220606038f22820390a359a481168924206b1e750203c8a2599041862298e0712120800c435c1038044530e0040007),
(0x264098c081e44e417028c319e09b730000000,0x2746332cf67f5c00ab5c0f14f23960d26134e0d1750bd944921b0dcd078170e0b03a23084e22a010100c0a0603820214e381a511020198e4748b11081014e3848d11081018e3848b110a1040446c9c730a431c2078e501020834c58c94472062912f0302e9168924626b1e75000a02713b200003),
(0x1e00701c809c045c41e021c2383eff370000000,0x79a86543021f93845137808c5e629950c483e8d1144de0219ab55cc665af004068e6930a0d175935122b36aa488077351e48c5a3d930c41e03030382b104046bcd21ba028c8764412099620ca6381828ac220ca7301628b020804430de7848a10406810723bca290665c41209d892907619a55ba20804520e0793cc1040438e12794c20ca65c41209d892147619a35ba20804490e07794c0804438e11794c28ce4105668c8028cc4105878c809290c6acd071d29214c6accf71d202201200),
(0x1e20301c809c045c41e021c2383efc370000000,0x28d5aae61af00538e279c122a8e69415a6b261b5230b3492d08077408b4d4832c168774b01020201148381e4f30201188371e4f284103ca36c9c7202013ca36b1c7204101a041c8ef28207892d1c0887041010e3849e530208092d2bc8a706209245045e7308311a4503027882010ca479e50302013ca36c9c720208092d2bc927020110e3849e530207892d1c09270a3218e08c982080088403001),
(0x1e20701c809c045c41e021c2383ef8370000000,0x6131cf80203a32711cc169309a7068bac986d448acdaaf7492d18ae7202046ec76c1a8f2442c1b108462d1b8f6935b01020110a379e09304103ce374926202013dc9220706820141c9228af684101a041c8ef2841041c9248af684103dc9248706883298e060a2b088329cc058a2c08201124381de5308329971048276000ac2c3001),
(0x2c40983081e449c14c2b0361e03b7c0000000,0x2755732cfeb80145ab59e9e57bcd60e37a49d84d3834a1caf65142146811b9e104151c16036701e128551001018100a060383819080711111251ca2041130d7261ca2041110d7261ca0807238a26510a925aa7a04c81d628866385d280080806490a272a8c5a24a0813169d8002e08b1001416c8454c37080008),
(0x21a40983081e449c14c2b0361e0ff580000000,0x452ca393188657d284ec80934fabd60a6639fd04028b56b3e488d8ab8e4ec28345d20f67bc22122e183f478dc311420310010100c08050303822140ac81300e261632198a8a42b722120020310a261e32182019a44130e58820218a261e321a421954d320307020130644454530c42b0607c607082092cc4445456020148644454531808adc90a086502010ce551a482020310e560e321020310e26163218201c8458a14438a230ce171212024511dcd23c304248128e06adc50804ac491530b116adc0654c3c480109),
(0x228c0983081e449c14c2b0361e0737c0000000,0x55eb06332cfc020545ab59e9e57b09a7068bb95ed296abde10a3848b10241410b8b0302d1edfa4a6e188ec0203020140c0e088502b8840452cd22a1828c44740f2034c20405644f212cc18a0d31532511c188869140e3860188c5381c482420822b311125158204c038d858c84310b1101ec81c2188854980e09e0080522147151cc080522907151cc080523107151ca08085644f212cc31490009ee89c608086389858c860808690a2761460824a5a05119d8080f2309654106002f133111502),
(0x22a40983081e449c14c2b0361e05b7c0000000,0x550b26e0c835e5e021322822d60c6659f80516ad67a79e6b071bd24ec269c1a2ea183b5610a3848b10237342085c382c0c0b47b1e1c4c45085008080a110a081044a35c98732210114b3486862021954d3249270202306259a2728a230ce07120908201c44444947310008d8a3b8ab8a021954d224d27020130644454730201c444931453020188c451e512a0228d2d228d27168928204c5a76004b434c2311c06571130c0107),
(0x18c0720b880f0043811f07c701c0ffff0000000,0x1530eca82065f568882d0068cd44ae650080c0e110bb05c6f47b3de32e7753ece05e389b8101911008142b104047a8d21c160804a30de559c8104043955258cc080437a8c8241620d4b4a02e101a18081395465b4418081315475b840804620e07928a18880315475c8218880395465c8220ca66c41209dc1802439551588c011b0c00),
(0x1870720b880f0043811cc7c7f9f0e0e00000000,0xa7996c0010181c234756a7dc6f472bda32e7293a070ea2e1c10c5e389f4dcce02039000a60a1ac827860204e54192d1060204c541d2e10201188381e482841020a37c9272062200c541d320862200e5419320883299b1048277000941ea4a041040078240101),
(0x41250983081e449414c2b0361e0ff580000000,0x454bb2a1900fd63440ab204a9152eca86403f58d1027e810e40a3c9b29057d282d0ab884c302cf2a86415f58d102a82122d4c3b2a19087d63440b48048d4faad5ca65f56af99ef1462b9a08d71455c6f46141a2e9072c1e31089524a562c1b19902151c061d6302d1ecfb101a940080604028442828c029183021dc288c3385c48480890c763c6b0c24188c5385c484801880e21550904c28870091b271cc28c0291890385c9040452cb11a1870865534c80424204c038d8594443849200a2858ca3841220d11588c40022628ee2ae40805230d075148100a6385c49206100a730d049382053110312897080004),
(0x41450983081e449414c2b0361e0ff380000000,0x40a3c9b29057d282d0aa884c3028f26ca415f4a4342902112d4c3b2a19087d63440b50044d4fab94cbead5f33de28c573424a8d7145560e37a30a0d1772bda0f2948c21252b1620614151c161d61b181ec9471310d4a00403028442828c029183021dc288c3385c4848018880818ee0c8a188c5385c4848093da7815045ba21880e21550904c28870091b271cc40022628ee32e420ca730a2194002041238d91598a80c45534d123a4080c43898592063849200a2858cc9448783c2d5b0a40026530ee12e43841220d11588a0805219107518a100c728d049382100c5385c49206033113311c25f7121180006)]

private def rows18_46 : Rows := [
(0x4164098c081e44c417028c319e0ff130000000,0x22a5d950c807eb086856102518167954320afac21a153109169f552997e7e0156b81e32460345e68e6949d84d38324122d58424a132b331dd022e2c3ac8c5a3d8c86a5052008140c110a2000954d224d17020314e3712121020138855424332010154d248d17020218e38165110a1040e4749a230e3248458a1603081014e3848d110a231c204124e1862215923a00b3008b02b1301),
(0x42250983081e449414c2b0361e0da7c0000000,0x1847936520afa521a14810516af582f98e7a8b4e2b57ccf78a31a09e57b8960e37a49d84d3832860ed5844aa120f408486e680a8b886182c3ac36303d884fadc000080806050388308a463c0112862290c081e4e088119ca08ae461062314e17121201c21954d3241281809052a3208e588100d923c44b3020218a261e4b1a24330e182de390e1244039216232021954d224d2724101d483446c5840184c551e4e20a200e460c0e47062011c53c03230a203883941213004d0430fc50c40040005),
(0x42450983081e449414c2b0361e0ba7c0000000,0x30cf2a86415f58d102a620b08c33caa19057d63440aa0824b57ac17cc73d4e2b57ccf78a315cd04f2bdc4b071bd24ec269c19caf683ca544d58424a120f1620424370a8b87058758c0b47b10928e2dc88428000202018140e80c45534d123a46024b7242821943849100e48588a9448783c2d5b0a080e42896692061006131547938890407620712a962880391830391c1880e21550904c3080e20e50484a02390a5f714312aa4500006),
(0x4264098c081e44c417028c319e09b730000000,0x611e4d9482be95a0455441451847936520afa568115710496af582f98e7e0156b81e32446abd80d179ac1a4c28345d43075135610921b0dcd02e1c10c72581d118f6326e2d808020302818280808638e059444080c538dc484840808538e069444080a7309a4938660a4b724682194290c7081e394042040638e122c44080433154793882840e209b281cc0804e2155090cc3144e2025048c2022e0bc4c0002),
(0x315015508c6449c14c2b036138eaaa0000000,0x18a76543290fac68816440a84cb3da019d38ad5f33d5cbf68279c50471bd20b1650309a6e57b46122b37bca9cf098d3a024540a8b8d4790c0bcb01b1816890346f2016d0000008080604028180e88ce57b4ce0ca028c2281ccd0464284c038d4494442846730a1288084802452c68141862d4140224849280ca77340f0a6280ca77348f0a6262961402068a6428cc2385c4944091002620ef1ad29008b4a02a3898013a0c0600600c0104),
(0x2130994081e44e417028c319e0ec6b0000000,0x13aab98e7f5c00a715ae078a35a32658305a51647a81caf683c21252b1b1485a5417110747b380c87e0202018140e8886752cc82b242841010db271cc2841020db271cc1889200587598a188865c81109d8080659184e3920080669144e39200820d3155248dc080623154794085a182791478a6400290a0049ac540004),
(0x2250994081e44e417028c319e0da6b0000000,0x13a31cfd38e078ab9c2f292a353cd158305a51647b4e0ca172bda0ed59524a123629048d038220e88c7b108c86a00010100c0805038612924604450386129a4404602388238ca159a48008238c2059a482a000954d324727168609e451d319000bc19c426863c59c30040007),
(0x354015508c6449c14c2b036138abaa0000000,0x9a876543210fac6881644092a6a19d508c42cf9a20591021a32cf6826745ab57ccf922b97ed04f3ce08e37a4162ca06134d64e57b46144b36ab16131a74150f015171a8f21817961081b18168f6346f0a96cc700008080604028180e88ce57b40e0ca088ca77340f0ca028c2281c0d24649002b3122850d82840730e5088882846730a298008900265a86814589002452c681458080a638d449444909e4720663b52909c67a0642b52023c0b0602900497b189506),
(0x2310994081e44e417028c319e0ce6b0000000,0x13aab98ccb3f4e381e2ae70bca4a8d68ac182d293a81a6a172bda0ed5844a9243629048a8680a8b8883a231ec42321a800040403020140e184c2282279408184a291811240e1047201227518a188865c81109d8080669144e392080025534c91c9c5a182791478a6400310718dc67149a70c0006),
(0x81e00983081e449c14c2b0361e0ff1c0000000,0x29f57ac14cc73d0081516ad67c91c4f369c1921186ac65ce2c3b8ba3a302d370c4bc01018140c0b088502b8086553489345c10460399458c8880c4553492345c0822a62c48191208043315478a081888508207944c08044544ab30e4080913097261c608062395468c8820c229141089cc920cc381cb794200260b6a1a9676c70edc7b440108),
(0x2450994081e44e417028c319e0ba6b0000000,0x9d55cc73fae271c0f170bca4a8d4f2c182d293a3e0ce57b41e52a2494246c52090dcf015171107470108c9b9321a800040403020140e184a4302279404184a6392120444208e308166920a2086764808099680026538a91b646216f5248e88a45a18f5248d88a4208e32856692002802638a1270c80030097189ac5c8718f16b800008),
(0x82e00983081e449c14c2b0361e01f7c0000000,0x55eb0639e8040a8b56b3dc4f38345e50a172bd944f751b9c5881342082a431816894713142a5802030382c1c15866210110b1486a60a230ce07120908622142081e51302011623348ea2020144a3449472020148e389944282010ce58c94430208a98b148644000a421a9676d171c3b05),
(0x2510994081e44e417028c319e0ae6b0000000,0x4eaae639fd7138e078ab9e52546c9960c16949d1ea069b95ed0794a89243629048f015171107470108c9b9321a80808060403861288c089e5022000994e2a46d91885a9e913a249062390a159a510000b4131745dc6716cd2500007),
(0x2640994081e44e417028c319e09b6b0000000,0x13aab98e820156b81e28d4f2c22c8f69a85caf6512486c52408dcd0781c0e842716e0a8040403020180e080643162794041841129152808e0807129152808e18406392122c441841011632510c0807011632510c6216f5248e88a4080702154e888c0807111208514e5a182791474c640806539212344400250bd9ae002),
(0x2c10994081e44e417028c319e03e6b0000000,0x4eaae639ecfd38e078ab9c2f292a364cb060b4a4e8f69b95ed0794a8a10a3292042478410545c431d1c042321a808080604028180e0e06461288c089e50206120245140f13062218a161e5100a008dd03c84d3020196461388781686113211e2a78a0098e374a022020194c293a072000c4231621db345c63716da252e0004000b),
(0x182700983081e449c14c2b0361e08f7c0000000,0xc73f0081516ad67b89e6a06134d42e57b289eee784a05f2683c2d85c432c0c0b47b251c5b8bc74b20040688407620521a96080475448b28d0188a7311a1940008092389915986188a4740f2034c0822a5a05219d80026066a001b659971d1406),
(0x21a40b83081e449c14c2b0361e07c580000000,0x29f58b914cc73f00a2d38ad67c911aaf79ac1c6f493b09a7067b355ef09160d9f212410b8b03038b70550b01020140c0e0ac20148644454531800c509238cb50201306444545302010ce551a482020389282286b9000b014c2455ab700b730c0107),
(0x21a10994081e44e417028c319e0ff4a0000000,0x625691c98c032acf82764052198572a46300d1fac09d441a0e61689c5901e94ae02785045a7d5eb05331cfd16ad78c4d5ce1794951aaf68c9960c18b23da728483da31088483d6a2e1c118f71f194c89cde1ac0524a400008080604030201c11094502b188c4395818c8020cc2381858c82080c5391c38484188c4381858c82080c5389c48486829c1644036a6480403728b13364284c0209c78486280c1209c78486080c5209c7848618886281878c8220cc2395818c80284c0391c3848490025534c8241c90025534c8141c7020d624282994184c22822794089086452cc82c589086452cc8045860a2b72468219488c416289032e4188310124c514c208239180c29e2208c3381858c829104b29e2f60509104762c2f0450208c3395818c809216d21d45489e28023740f2134c280c1389c484869140d21e0f70d0914077346f14109216d23d25530e033821c631645dbf7131518dc5b60010a),
(0x41250b83081e449414c2b0361e07c580000000,0x54c3b2a19087d63440b5884c34faa94cbe634e2b59e8c4eab9a12546abdc4b071bd184d383241cb076ac22549284cac6c66408b42a2e0c16036302d084fa35000081c06050402619188a7301a49382600324248e32d40804819649510e890cc3860b78e440022624ee2ad4384082093258ca08043395469208100a6385c49206100a3385c69208080e24a08a1ae401350ac3f1402),
(0x22a10994081e44e417028c319e05e6b0000000,0x53ac8c1321bd60e88510a08b5831cfd38ad78ab9c2f292a35a2b060b4a2c8f69c1942f683b56109251c246c5240848d082170e0883a23168f621191386ab55b008080820cc2395818c80284c0391c3848480025534c91c9c280c1389c482468886452cc80c9820cc2381858c82208c3381858a02188310124c514c08062315479408208239180c29e2208c3395818c808888342c2a349828023740f2134c5a1827c9478a4801310e45dbfc61c4c55c570c0108),
(0x41450b83081e449414c2b0361e07c380000000,0x53eab582998d38ad5f33d3aae684951aaf712c1c6c269c19caf683a45aa92958b06c120a8b870182c06c605a3d88494711a800040e030286229cc06924e0820310e261648196149d910110a9100089893b8cb50e1020824c9633100099493b84b602010ce6516482040314e171248184030ce1716482020389282286b9000c4297dc52aa03),
(0x41640b8c081e44c417028c319e073130000000,0x4d43b2a1900fd610d0b58844b4faadc8a66300ab5c0f1922795ec068bcd1d276134e0ce583a46112b3ba046e2e1c1607446190f0a00607008141009864a1040e4749a2302029cc26924e1862310e5606480102199493b8ab60e3248458a160302010cc551e4e20a1038826ca0730a231c204124e182013885542433004ac271301),
(0x41250994081e44c417028c319e0ff4a0000000,0x54c3b2a19087d63440b7004a3530eca86421f58d102da011954c3b2a19087d63440b6004274faa94cbf3d45ab5c11357385e4af68bcd831647b4e0d2848462112a49426566640b5c2a2e218e5d63a2d1ec6a645200004040503044282803038dd2688c2840e38a1268cc080c5391c384840804e1965051cc2840e209b281cc0804e19650510c9314340a048b96700a14b44a3220080701164e51cc70025534c81424910eb30d0c7822390b23051178063907210228584a290e6101e3920208043315479388390d2282287844910e27ac2c2c50100a7305049386100a6391c39202100a430507938603311471a73c55c404),
(0x42130994081e446417028c319e0ec6b0000000,0xc33caa19057d602989f882a357ac17cca014e2b5c08d68ac182d28b23d40c27abda0ed57bc2125091b1485a54170e088581d118f67d04008080a06088a331c208925010201c08553a4230201c0855392232231194c3c0ab9020290c371e50102023865941223004ac189a7206303)]

private def rows18_47 : Rows := [
(0x42250994081e44c417028c319e0da6b0000000,0x155ab97cc73f4e2b5c0ae70bca4aaf60345e6b060b491ed383285cb076abde112a494246c121b8545c38218e488462d1ec643c6e2d4080001020140e184a491811140e70025534c914a020cc2385859440890eb30d0c7864390d128512780639242899035bc20804590dc7328808043714f0248c2804e18650490c0035097131970ec004),
(0x42310994081e446417028c319e0ce6b0000000,0x2af582f99538e0573864a8d68ac182d247b09a6f583285cb076ac22549273c24a4122a1a02a2e1c10cb0eb1d118f65e3e8200002020281822184a291811240e70025534c924a088c46530f00ae488c41628f032e490a2762024329608083714f0148c2808e18650488c003207c631ac65c37206306),
(0x42450994081e44c417028c319e0ba6b0000000,0x55eb05f32a715aae70bca4a8d4f2bd80d179ac182d247b4e0ce57b41e52a26ac2125091b14824370a8b88639220e8b47b190f1b8b5020000408050301c2818480914f0144c80405534d11ba460a4b724682194390b1305127806890e37ac2c2a2439242895035bc20804590dc732882802e189b281cc0804593870228c3004e18650490a00370ac5f192510604),
(0x42510994081e446417028c319e0ae6b0000000,0x1867954320afac05a15610548619e550c82beb01685604113abd60be654e2b5c0ae70bca4a8d68ac182d247a8184d37ac19cb0794a89ab08494246c522a1e02a2e21910b03a231ec645e38ae8100001010140c070a0201c08553a4232010154d3446e918492dc9120667a231058a3c0ab90e21c481921602a4289d88090aa5820290c371e5010c023861941222808d8231772318c6b1918dc607),
(0x41130b94081e446417028c319e06b680000000,0x2cf0a86535f580a62d62128d3eab582997e7e0145ab5c08d932c182d250419caf683ca5aaf784249ce2c1b0dc5c38220e88c5a38178fa8a020201c0205040261928cc70822494042840e3921268cc188c439581944088c46530f02ae40804339146920a3889219511480c080722914e808c08085389c6920608082315079386012f092680002),
(0x41310b94081e446417028c319e06b4a0000000,0x2b0532fa2d5ae0573864a8d932c182d2503d60c9072c1e109273c241e66408dc5c3821910b03a23168faba45010100e0000814100986462310e16165102231194c3c02b92231058a3c0cb90e21c8808a1612880298e270e4808201c8c453a022880288c141e4e1800c01dc826b1a18c0005),
(0x41510b94081e446417028c319e06b2a0000000,0x419e150caa7eb014c5ac4213a7d54a66345ab5c0ae70bca4a8d4f3464cb060b4940d37ac19cb0794a46109273c26560f1b1dc6e2e1c10c88581d118b4322f1c47e04040380002050402619208c338185920288c41628f02ae43887220228584c410cc389cb7812200c5389c39202080722914e808c200c22850793860138077209ac686304),
(0x11c1813081e449c14c2b0361e0ffe30000000,0x27465a00040b2446abdc4f347c19ed0794b5654c595900a42e244c49532152680c0a060585002314e018a249402815a7709e68a4628c4774012099a188a7301a4838228c46386127008188a774012099a188a6386127008280f020a26484673608189f2495400220972b1b0200672401af40308),
(0x1251813081e449c14c2b0361e0ffda0000000,0x13a32d0116ad57235c4f35838de90648395ecd584316120f1b1982a2e421ec7648988f094895e4d06abf020181c2830ce128a249400815a7709e6920630ce428a21940073505509e34ca0204065c85119d8188a6201c78482188a6385c48340188a6391c183401881231430510e6a1ca7c84b8152184d000a27490a80da7709268a8a2886638212704800290d729187240801803011160080e0a),
(0x1341813081e449c14c2b0361e0ffcb0000000,0x9d55ccb4000ab6488d79ac1c6f447c1920e56ac218b09291982a38421ec77311e225782a5f2680806050384a28815a7709e6920630ce128a24940073505509e34ca00807211227518a6a1ca7c84b8152180d020a27484a80da7709268a8a2886638612700800280872918412f82c6c2b05c9c6cb80080e0c),
(0x21c1913081e449c14c2b0361e0e3ec0000000,0x2746332d00020545ab6489e57b89e68f50419caf683b558ae716149d0f9209505c489892a642a01018100a06038c53806289250086229cc06920e0820218a261e481862298e4706120020248e2615061820248c259507182092988144645800a01f1baf9180040305),
(0x2251913081e449c14c2b0361e0daec0000000,0x13a31d01169c462b93caf713cdc6f447a85ecd5844a98b0907949d0f9090dcd015172107648988f095321ac28000202018100a06038c3384a2892500062298e17120d006229cc16920e0020218a361e48108101d0b3444c9020248a25990718a2199b0048277062298e0712120862298e47060d006229cc46860e0020248c259507196854981691310000bc30010091603),
(0x2341913081e449c14c2b0361e0cbec0000000,0x13a31d00028b56c913caf713cdc6f447a8142f66ac218b0916149d0f91b950d02e420ec91311e12a642a85008080604028180e30ce028a249402188a7301a4838208064399122c440808742cd11324288666c01209dc188a6391c184805a152601a44c42002d07c6d04b0801008b806),
(0x160231914081e44e417028c319e0ffeb0000000,0x9e659ed0ab80156a3582d247c1e10c5738d8a4151c1190c7d391397a3986c3a24022841020cf2688c2802720a0b69860806530a0e91c82802620a0c71c63041010cb2710e284e2802462346080e5209a6848618886285878c80284c2802472386080c5209c78486280266c04919dc080669144e21e0080a6389c48486001e0d251b3b7074afefd45f1c08),
(0x162211914081e44e417028c319e0deeb0000000,0x4f28cf6b89c57385e48d58305a48f83285ab0862b9e123629048d03875918f631431f49c3501018180e1047101247514c1848638230908a080a638a1270c82840638a1270c8080a6389c48486080669144e21e0080b010da7710c080a6389c48346080b010dc7690c2802720a126986080a7309a483863003010cb2710e188863858594402803020cf2688c2802638a1270c800250fc707402),
(0x1602c1813081e449c14c2b0361e0ffff0000000,0x18ccb3dae0040a1156abe0d07844658b091710cfabc402f45f0f88446240c0102020219711486760810197114867608101d9114866582021d9114866582021cc558e2c108009ca28b5661820218e560e2b1080098a28b987188138e20918ab1020390a359a32102021971120676080099711206760403c4618190520007435ca460fa3eda6724fd4311609),
(0x162231914081e44e417028c319e0dceb0000000,0x13ccb5c00e0538ad46b05a48f83c218ae71b148d0d80a8e14c46431f49cbd86c38040a2841020cf2688c2802720a0b6986080b010dc7490c2840720a1269862802620a0c71c63041010cb2710e284c2802472386080c5209c78486284e2802462346080e5209a68486080669144e21e0001f0b251b31d2fd45f1c06),
(0x1612c1813081e449c14c2b0361e0ffd30000000,0xc665ae0040aad46c1a0ed58cb15cf0933319ae1521a550c7d5e2f6550a87c440408080865c45219d828c47434d203a0204065c45219d8188a7434d203a0188a6201c7820208086395838ac408087315638b042002728a2d59860805221871514e204076445219960808764449199620027644491996001e0c3ecfa6b1a6724fd4311608),
(0x181e01813081e449c14c2b0361e0ff1f0000000,0x172319967a0102abdc4f383241aa92629dc5c84759edfabc783187c0c815a7709067a4628c4774012099a10460291478c8c10061395468b4808062395468c88080913097261c61002339630510c08062291478c8c0808718966944a08044544ab30e4814c79204d1b9e188a6391c18340188a7311a1838000190d461a87299db1dc7b46950eda70a),
(0x1622c1913081e449c14c2b0361e0d3ec0000000,0x63328040a8b56a795f0683b55eec573c24a4e87c9a1b01521a114c864baf17b1985c3e20020302020230e64496288622988071e090881030e64496588a311d2d3480e808101d0b3484c8881030e6449628820218e560e2b102021cc558e2c1081018a28c987188009ca28b5661880098a28b9871820148861c54538202190c3c84b882021d0b3484c882021a428958718008c3cfb3e90c459ac05),
(0x182e01913081e449c14c2b0361e01fec0000000,0x18e7a0102a2d5ae279c1942a26abdd46e7293a0d0785b0b886843d920e04a5e0080c080822a62049191688404620521a9608044544ab30d0080913898a4186080913096a41c61040339632510c080913097241c6080913899241860822a62052191610061395468b48001f0a6a11871c3b04),
(0x554831c09c045641b024c29816e3a30000000,0x55ab1722b9868001703c6049e57c113ec1692c564c348ad06e41968e0d4831c910d83a23078a0765b0100c080107c44250804c201948289e4f302019c8289a4f282021c6269a4f28800bce2725a618800bcc26a1c71861008e57c8913020188e579a5120625c9e8290ec48800bca26a5c719024918a199eb90a101cc28ca032000b42e4c01),
(0xe013831c09c045641b024c2983ee3e30000000,0x2e3733098c020508a7980d147ac986d46abdd8ae720148f244364788c6e8fb31bce4743e5360604028180e288665c40a09d82002f289a871c60805229870790e2002f309a871c60808f289b271c62002f389c86986188a7305648c80188a6385848c80314e018a049442188a6381848ac2188a7301648b02188a65c41209d818892315f1400e10064315077c4208087189a693ca3140481c521c42189f24a00c09160026110064c02),
(0x12ce00709c045c41e021c2383effd30000000,0x13aab184c60146a3982d26134e0d284830da8b35a0d8d444364bc8c5a984d0544e04094042820ca65c01209d8310e128e22940062d03496447aa02906764012099628c876401209961040f38dd269880804f38dd26988290665c01209d828c865c01209d80804f28db271c80804620dc793ca0804720da693ca1040f28db271c85a18a7c8ad80d220023399f0144a00210fc7b1d02)]

private def rows18_48 : Rows := [
(0x32ce00709c045c41e021c2383ed3d30000000,0x55ab06131d78021146a3982d282b09a70650ac966d57bb15ce66351e4886c97918b46e98132681e03028080020ca65c01209d81040f38dd269880804f38dd2698820ca6385828480290665c01209d85960920d4c91d00804620dc793ca20023399f0144a080446bcd11ba41040f28db271c820ca638981848028c865c01209d8594709208a3b120804720da693ca00270e3ab1ec740104),
(0x22ce10709c045c41e021c2383ed3f80000000,0x9d558c73e00a2e488d4f27da5056134e50a15930da92a5a39c58366b904d06a3c9125e46374c05402020384103cc3449a5202013ca36c907202011c8369a4f284103ca36c90721e1009c824871688329cc2586120083298e26061200a3219700482760009820eac7b1d03),
(0x32ce10709c045c41e021c2383ed3d00000000,0x29f562998c028b922791c9f60b4a0ac269c1920b259bdc58665ab186e41351e4885897918b47b262ac0c0a010101c1c158a041019e32c8e820832997004827602011103348e57883298e160a120165828693a24460201148341e4f31694286c6c24f284101103348e57800b020eac7b1d03),
(0x811ce01309c045641b024c2983effe30000000,0x35210eca865f58d102d18270560c2639f0040b2446b01a28f59351aaf75a315ce40291e4886c97918dccc152680c0a06064382b0b0a20559d8251a291862299700482760a311d9004826582023ce2749a618a31197004827602023ca26c9c718a21b0e6429648062298e06120b086229cc05920c08c53846289250006209880940ef28a33888159a12006209480940ef30a33882059a1220a33088161e12006209480940cf38a33082061e12202023cc26c9c71a2a49d866956e8020199e42b8e2908103ce2749a618a03c08289921180494580101),
(0x821ce11309c045641b024c2983ee3ec0000000,0x2b06131cf8020545c913cc068a3d40b261b55eeb462b9c58c66b904a879221b25e46374c1982a74aac0406040281c190e0a165828493a22360a2199700282760622997004827602023ca26c9071862298e06120b086229cc05920c0820110e3449e53062298e16121200c538062892500820119e42b8e39062248c57c12039e4049c8124616800b0300101),
(0x2190107884644641b024c399b8e6f80000000,0x4e675562f986809c56a315ce192a3581264fb4940f58345da91894b55ef19953141e2c1b04882540a9a872841d118f60001010140c07088a13088089e4e1880938456852730c121642045c338a101a42245c339c00910d2a4ca90a111a403ba232000c4186d0471f0040005),
(0x2250107884644641b024c399b8daf80000000,0x1d43cab020947eac4054780a1399d556ac5f30cfe908b4e2b518ae70a35a2c169391eb068bca142d46ac22332a6283c6c37340545c3922210747b2e0a05600010100c08050304425204c3282279384204a391811138e2900391830138e188d2081e7610a30483282323b84013505a271f0456bc800006),
(0x20e0115884644641b024c399b8f1ea0000000,0x9cceaac5f30cfd16ad702b9c31446a79a29f60b491ee47aca1a9186abde32c5078d8a42d1b9042a6a1ca10747b000080806050304425200a6389d288462840690c90708e2002e39651688c00300307dcc1902e5b81172c0008),
(0x21a0115884644641b024c399b8e5ea0000000,0x2733aaa97cc33f45ab5c1244eaba288d603453ec169281c8f55935230d57bc6654c5078d8a42d209502a6a1ca1074463d800040403020140e11094a03088189e4e1881938456812730a009a42245c338c0216420c5c33a484a88d5818f7000d0141f314110b96ec85cb0040009),
(0x2290115884644641b024c399b8d6ea0000000,0x2733aaa97cc33f4e2b55ce18a4951ac068a7d82d247b91eb2850ac9aaf78cb15ce0f1b14882680a8b8d52e1ca1074463d800040403020140e1109481308a089e4e18623482079d8428a101a43241c23a486b9692300f5000d0101f0b811c7cc5735cb0040009),
(0x2c10107884644641b024c399b83ef80000000,0x1399d554be619fa2d38ad462b9c28d6034583068bca164d4513dd46c5078b02478410545c6a1c9108c5c000080806040281c2520ca6106079440204a2302279386080b2389c6510628404908d171c62086539a320bc09212d729617b0018824918af880e080b2189c7510c002d08044ad2b00004),
(0x216011588e044640f030c3991ee9ea0000000,0x4e675562f986908b703c53ae1792353cd160b4a2d2747ac564d48c4a566c5958d8a42d1b950ac6a3c8e488841d168560002018100a060384425180e51062693c828c5201891604e1804791431790c1844791410790c08052310ee78ca080f2289a47986180e51063233c800330726dd174078319cf7380008),
(0x2380115884644641b024c399b8c7ea0000000,0x1399d554be6145ab5c0ae70c524a8d68a7d82d247a81eaa16abde32c5078d8a441340b8d439420e88c00010100c0805038442530404389d22c46080a69089170ce30024389d22c4688407534d013969212a2356063dc08046910ee88ca002d0607f22191d23142e7341108),
(0x21a011588e044640f030c3991ee5ea0000000,0x9cceaaa5f30a2dc10292275c2f281a3580d19327d82d247ac564d48c4a58b2b078d8a42d20950ac6a3c8e488841d168502b000100c0a060384425100e51862693c82887201891604e1006791431790c1844791410790c9218b7244d7914080f2289a47986100e51863233c800340726dd01e0c673dd17380008),
(0x2450115884644641b024c399b8baea0000000,0x2733aaad58be619fa2d38ad5738629254f34582d28b23dc8f55935231296abdd8a0f1b14824370a8b8d439220e88c00010100c08050384425204a73022393841848591c1030a2188d2081e7610a804a7544cd1b96003204a35823142e48c117496bc871f72c010c),
(0x2260125884644641b024c399b8d9da0000000,0x1bc54b280a10acc5f053780a1399d556ac5f30cfe908b56b813ae14f34582d2723d60d179424164d58446654c51b1985a3734054d43922210747b2e0a05600010100c08050304425200c3286279384200a391831138e3008538dd20c44204a391810138e3048538dd20404080b2389c6510601350674c2e0456bc800006),
(0x2460115884644641b024c399b8b9ea0000000,0x1399d558be619fd1916ad704913aae46b05a51647b91eb285935252a27bc218a0f1b1485a373c054d439420e88c28158000406040281c22200a33062793842802490cd1708e200a638dd20c4470081434aa346400310407c110b9cc1916ec856b72c000a),
(0x102380107884644641b024c399b8c7f80000000,0x2b05f3080516ad7023580d14fb05a4a07aa8564d46abde111995316352b160da1441340ba3a44420e88c6e2f180fe80010100c0805038a408e460404e39c009148324b168c239020796511a2009d0a32c4e68c208e2723ca0902028a462446e3820310e27165118e21c8c07c5640883115e70402690832c04693d20382011a443ba232800c02c113b3226906d05),
(0x102a80107884644641b024c399b857f80000000,0x3a8795604128fd5880a7f0142af582f9867e0145ab5c08d6027d82d2723d60d179428564d57bca9462c1b4288268413e85d1d1c911092f1d118f65e30188c80203020180e110ac81044a26c9c7308231c20796511881044626c9c73081038e58c9a23020144a493903302021a4271e2518202b8449454330a33c880809260820218e274a251804d02655c8c6dc800005),
(0x2380125884644641b024c399b8c7da0000000,0x1399d554c28b56b8248ae70c511ac09327d82d250391eb1748355ef196283c6c66209a05c6a8e8e5083a230ac000202020140e110948128e460404e38c0090e2748b118c0148243ba2328c0094e274891182029a42245c33a2101d4d3404e59487358902e25902011a443ba232800bc21d3c882e7341105),
(0x229011588e044640f030c3991ed6ea0000000,0x1399d554be61a0271e2e1794524a8d603453ec1694591eb169a85651859b16352b078d8a44134158f239222107446188a0040403020140c0707c4425104e41822693ca20872098b1600e080523106e79ca290520806e61cc388241823233ca00350526c78319cf739d17400008),
(0x102e00107884644641b024c399b81ff80000000,0x55eb05f30cfc028b56a3580d160b4a2ce47ac1a2f2850ac9a8a26ac2146c5160da14683c2085c39220e88c6e3d978c04e280080c0c0707c442b70404534d22a2270404434b232a208047890ad30e408091389d269460805238e26410a290c70820393840808e39632688c08085189d2344e0033081799c1b40004),
(0x2a10115884644641b024c399b85eea0000000,0x1399d554be619fa2d38ad574511ac068b05a51647b91eaa16aca946c50794824820a8b8d439220e88c7b000080806040281c25184c2396249400204409186e3c4a18886281e78c821888638232784a1844691490880e921ae5a48c03d4002d066fd12314117480006),
(0x2a40115884644641b024c399b85bea0000000,0x2733aab17cc33f56b8248ae8a2353cd160b4a2c8f723d650a159461ef195183c6c521ba085c6a1ca125e3a230000404050301c22184c5202079444080833162793840808530dc7944408086389c58c8620026389d289462040638a3270ca880245346832dc1840691490888e70081434aa34a208086909c78946002e0a0b9cd02)]

private def rows18_49 : Rows := [
(0x246011588e044640f030c3991eb9ea0000000,0x1399d558be61a422dc0f192275c2f28a235a2c16945a4e8f58ac9a8a273316560f1b1485a373c1a8f23922210745a140ac000604028180e11094603904189a4f2883288e061a510820148c43b9e32a48629e9235c25800cc109b744c674078739cf0040009),
(0x2b00115884644641b024c399b84fea0000000,0x4e675552f9867e8b56b8248ae70c524a8d68c9982d247a81eaa18c35611199528d8a0f1b148a882171a87244231ec5600010100c0c11094613144081e51206111646040913820192262b8e2902029a42245c718c009062748b138c0148241ba27282021a422c5c71a484a88d5818f706201a440be25382011a441ba272800c42b22314640b9d20440007),
(0x249011588e044640f030c3991eb6ea0000000,0x1399d554be619fa2d38e070bca292546b01a32660b4a2c8f58b4e50b2513998b2b078d8a4123c1a8f239222107446188ac040403020140e11094413906089a4f288228ce161a51024862dca135e448623c8a0799612000cc109b319cf745d01e1ce0040009),
(0x2c10115884644641b024c399b83eea0000000,0x2733aaa97cc33f45a715d1492a35a2c1694591ee47aaca30a26abdd460f29048f0820a8b8d439220e88c6e000080806040281c25204409146e3c4c921ae5a48c03d4002e0260e8f2b411314ac7480008),
(0x258011588e044640f030c3991ea7ea0000000,0x4e675562f9867f4045b81e30292386071492a35809f60c5940b15946144b38d03c6c52209e0ac6a3c911083a230c4500202018100a060382011cc379632202011cc479632184008e27248c57820290e271a51182011cc38c9e520a314826241803a4862dc9135e4504009cc38c9e520a0088c48c8ee1800c4249bbec0003),
(0x2c10125884644641b024c399b83eda0000000,0x1399d558c33f4e2b55ce18a4951ac068b05a527723d62f285928a10a36283ccc123c2082a2e3547472441d118b828158080806040281c251848628a0794401848239a259400204409146e3c4c080b2389c651061848728a123440521cc6a4ab88242086539a320bc00031072b4112b00004),
(0x2e00125884644641b024c399b81fda0000000,0x9cceaab5630ab5c12457386292546b01a2c169391eb179428564a28446546c507998d0820a8b8d51d1ca10744615800040403020180e1848610207944a080522146e89cc08085189d2344e20402316321b8e08091389cb694608085189c7944c521cd6240b896420022316321b8e188049182f894e003009c8c5e02),
(0x1021a0125884644641b024c399b8e5da0000000,0x2af582f98516ad702755ce146b01a2c150391ea90593561119953163436334285a412a0545d1d22210744637178c07f40008080604038c308a072bc1220c2394838864f00c308a0703cb220c2380838964f088131ca080e4e10a020a460c46e3881314e370a500083105e6040b23881300e37165010c238ca07925108a008a462446e38a03088189e4e18e21c8c07c56428402c88189d06188308a0703ca691c02a8818b5069000c0402e045d30040005),
(0x1024a0115884644641b024c399b8b5ea0000000,0xaad5cbe6145ab5c09d5723580c16923dc8f5832c9a92951355ef0862b9e560f1b0b48215170e5083a231ecbc603a1d8000403020182b70081434aa345273541882044c907b16340a468452208e530e2193c028024588d170ce30ce4285e29400208e6281e39442200a6389c39442284c438dc2940038c52305f0590a38872201f1598a2841230dd0510e28032209d1518e28024908d170ce2081238e2f414c200522862e41cc2081230e2f414e20032389d1698a30c3238a0f494870081434aa346430c3220a0f494e003015c95cc0442ec901fc840108),
(0x1024a0125884644641b024c399b8b5da0000000,0x2af582f98516ad702755c8d6034582d2723d60d179424164a26abde10c58d03c6c6685104f015174747244420e88c6e2f180c464740000406050308308a072bc12308131ca080e4e108228e4703c31308200e472bc313081314e370a500083105e6040b23881300e371650108238ca079a510880106453b87130e21c8807c56628402c8c189d0418c308a0703ca491c02850a234d19000d035cc044ec74c0005),
(0x1028a0125884644641b024c399b875da0000000,0x3a987654210fac6880aff0142ae5f30cfd16ad702755ce146b01a29f60b49c8f58345e509059351aaf78446654a37383c6c6616a09f415170e48884978e88c6e3d978c06232000100a060388131ca080e4e108228e4603c313880106263b8722881314e370a5000800c8a26c5c7308230ca079e510880288c189e4e18a0144249390330a00b8449454330613c880815261004e029d33b011c800005),
(0x2c4011588e044640f030c3991e3bea0000000,0x9cceaac5f30cfd16e078c09c2f28a2353cc06945a4e8f58b4e50b28c28967195183c6c521ba08d4791c9125e4618808080604028180e11094612988081e51102019ca47c851302010e443c5e628832882061e513248629e9235c25860090e28c8af3080094e28c9c33000c81c991e00003),
(0x102a20115884644641b024c399b85dea0000000,0x55eb05f30cfd169d57235a52747b920cb26a355ef088cca946c5078d8a42d4142c2a2e970e47446371ecbc6027140000403028c3384828164f0062012462bce1888030ca189e4e1082195e60483138803146271e510882185e6048b13862012460bce58862012460bca7886221cc0796510880308a189e4e1880148c18b9032a0129d493346e9000b433250441f0b8640040007),
(0x102a80115884644641b024c399b857ea0000000,0x1572f98516e057386292546b013ec16923dc8f58328564d57bc2254a362b9c1e36291a104fa0a8b87284978e88c7b2f180683500008080805030442b20411289b271cc70081434aa326220411389d2694c080449186e29e208044918ae38e22040e39632688c204c038dc58c84880245344832dc2002e39632688c2002e195b289cc08087309a5944630c2281c0f2164208c3081e7944a0808e39632688c080449186e396220031389d2694c20031289b271cc200512864e40cc080ae1125150cc2840690c90708e00351407e55c8f267340106),
(0x102c20115884644641b024c399b83dea0000000,0x987a4365102f9176014703292a61d950c843eb1a205c00c0ba9876543210fac68816f00d14be619fa2d5ae04eab9c28d6034582d28b49d1ee47aaca3129513de10a362b9c1e3616a082a2e1ca107446371ecbc6027140000202018100a200a33062793841888539a2193c0200a6189c7944228c4b30630600e284c438dc2940018886281e79442188068942c392428c5230630600e188f2201f1598a2841230dd0510e28032209d151862081219a2f414e200522862e40cc18806910af0c4e20032189b171ca3983218a0f494830c2281c0f2164033211c941f04569c900106),
(0x102e00115884644641b024c399b81fea0000000,0x156ab97cc33f45ab5c0ae70c524ac068b05a51693a3deb0650b5144d57bc2146c5078d8a4680a8b87244231b8f65e300d06a0001020141f110ac8100cc58c84e39c00914d320b289cd5050081249882019644138f130202146272cd139c02050d328b28a2d411407864b702019e242b4c290c308a0703c8590e3148c17c1642881044e2749a51820244e2749a519c00914d2a0d288800c4e2749a518e62c86283d212081038e58c9a23000cc4169c8c1f17b2605),
(0x1022a011588e044640f030c3991ed5ea0000000,0xabd60be6145b81e3024eb85e50346b013ec16923d62d350ac966e68cca98ae78d4ac6c5216904d056350e488842316842243fa01d0e9753ac000206038a131c8080e4e1040398618964f208031ca188e4e1040384c4796511861380c57925010a1300e3712501080304e27165118e3148257c16030e21c8047c561324260e2b21ca878c5248237414038c42c802745413a446162a1186870821c8062c5813840248e18bd061880148c18b9072a42611e8180ab8840191e72c4c19080148258b90730612c8e083d2610a11c8c0839272243615e91048b8061115e7240c090a11c804839273020148c41b9e72800d865d40040003),
(0x10268011588e044640f030c3991e97ea0000000,0x556ae5f30cfd16f181385e5038a4951ac04fb051eb169a8564a259b15cf1a9583c6c41341e21656970e5083a231b842241a0d5d60001010180e128ac2010e272c8c47841011e72c8c38820111e72c8c38820218e2716511820214e271a51182011ca379a32202029dc61346490e21bc809456508402446193d05384008e272c8c478a100dc6140e490a314826241803880088c58c8ee1800d435d426e561900005),
(0x2a10134884644641b024c399b85ecb0000000,0x2733aaa97cc29c56ab91ac060b4a2c8f723d520b26ac2254a3628d8a466340545c6a1c910746e000080806040281c25080c3292079384184c238225940818480918502c4e204409186e3c4a30023292123b8480027534c91b9630072090ee808a3002538dd22404080a690c90708e9218b7244d795430027292121b84002a0b4481102),
(0x2e00134884644641b024c399b81fcb0000000,0x1399d558be619f8055ae089c911ac093305a51693a3dc8f550ac945088ca8ca466342085c6a1c9107446140ac0404030301c250806620a07944a080459106e3c4c08045890ce38e41840439a32140a0806439a32140a9218b7244d795420402316321b8e0804658c902c4e002d08c245e02),
(0x2580154888645840cc33027978a7ab0000000,0x1399d554be619f8055acf89c911ae28227dc70547b09871894a458a36291dca878171e4b08418168040404028180e1109420114c389e4e22000b0e572d438820118e574871202011643898ee2000ac10564691903),
(0x2610154888645840cc330279789eab0000000,0x4e675562f986809c56b3e26ae8a235c5049338de90593a3d84a161c6122a2291dc24683c0545c84181205000010100c0a0603844251046430227938a104673022593881802730a122b8818826391d2044a921ae5a44c33d41802530a123b882086730232784a002f0715b2aca728c9c0006),
(0x2680154888645840cc3302797897ab0000000,0x4e67555ab17cc33fa00068cad67c4e488d824993ee37a4151ec29428586d4488d8a477209a0f02e3c961081b2d0ac04040403844250804430e27938a10403391d2344a08046391d21c4a10472010d1714e1040730e32238a188d2391cf680a0804430e323b8a002f071591a4640004),
(0x2850154888645840cc330279787aab0000000,0x9cceaaa5f30cfd38ad67ab9a11446a79c5047a45a4e8f6134d871848b146c771ba08f25836210363024000040404028180e110946114805341c43860094c2848ee202019642818ee202010e45341c43a484a84d5998f70e293c0468d26282019cc2848ae2000b81c56abf2846727ca91aca40009)]

private def rows18_50 : Rows := [
(0x2910154888645840cc330279786eab0000000,0x1399d556ac5f30cfe809c56b3d5c8d713ce4ce37a4164e8f50309871894a44a4772a2082a2e2c1b1092f18120000202018100a0603844251802530a123b880806590a063b8818826391d2880a921ae5a44c33d41802730a122b8828866392320bc00806730a122b88003107159d5ca51ac9f2aca00008),
(0x2c10154888645840cc330279783eab0000000,0x4e67555ab17cc33fa02715acf57342292546b89e7049338de90593a3d851848a8946523b9e10415174b8d884181205000010100c0a0603844251046430227938a18826291d2044e921ae5a44c33d41802730a122b882086538232784c0806730a122b8800330615b2a75727ca7284680008),
(0x414c030708c6449c14c2b036138f8b00000000,0x53eb05331d7c028b4e2b57ccf9227a088e8b309a70659396529159b5632c573c245840740486e2e17a11d71e180a80406040402c190e0aca43982080e51102021cc28a1651820215713484c3820148a4445233a421bdc8224e6682019506228e29020309482246c9000c41d8c01),
(0x102890154888645840cc3302797876ab0000000,0x2438c9b2d0172ac0f0a3819248f1226d4a407bc22a28e0630a48c3b1902d5c0a738a38070a832f0c6054baced0228e01ac55eb05f30a715acf57342292546b89e7044fb8de90547b09a6c36a462529159a8d8a36291dc244141054f2583606cb46e1e0f4683500008080604028a33848281a4f00413146089e4e208228cc179e510062299e703424904130ca471e5100a43c8417c5633020348657414238c2248208b905188229cc178e510041011c62c4e390a300a0723cc190e3048a283d2120603c8228392530a300a470bcd02010d43b2b159d7465d60040007),
(0x264015488e044640f030c3991e9bab0000000,0x1399d556ac5f30805c0f18144e488d6030562a1592446c771b9e0ac791ca107446010100c08050301c220804478cd12c8e08052290ee78cc08052214ee78cc0808538dc69444188f2011e6584a83e23681875b8200250616c9902),
(0x523031508c6449c14c2b036138eac80000000,0x2af5831d6d38be67a317ed046bce092671bd20aa06134d20e58c2cdef2a62c2458527c8486e181796036302d0f498dd1f81010000101862219f1038279062314e4706510062390a179a320062215e7334119020218a261e4818c3394828065101002052b128b261000914b2a4526000c022ac01),
(0x2a801a48858441c18c2703e1a6575b0000000,0x9cceaab562f98402be67a353eb07241a2f2848285aaa33320482681c1a85e1b370080806040281c250808330a07944a0808230e27940a20411189f281cc08087309e5944608043898b03c882040638a1278ca2040638e32788a08062818b13c88080f2209e5598618887315a1938008086289f281c683e24601a672c200240c00),
(0x561031508c6449c14c2b036138ea8a0000000,0x157ac14cc73e4e2f99eae5fb411a9e71499c6f482a3da6907b46122f78cb9e12363bb182437170bcb0840d8c0b43d6e8d4080800018180e128ac613948281a510061388c589250008219cc08a1e128a230c8071e480862215e70b4119061390c588a5002402052b2a8e86082048234452538800c8a25a187324022d280a8e260800c8c25a1872a033b4c58b9e19100230a64a9629000cc340a0200103),
(0x102a8015488e044640f030c3991e57ab0000000,0x4798a651230e9d988116f800eab582f9867e01703c6051392235809f60a3d62a1592458a36291de144134209f456351e63a44424bc7431108904e2a01018100c0707c4a280804f28e30910e0806579c9230a038c4f282505902208d200e27404a38cb01024f4902290d2009c7504601320616e550040004),
(0x2e001d0889845840f030c279661f2f0000000,0x1399d556ac5f30d000205a3381e30289c915ed18ac9984a148acd2477409a0f082219e5083a188a056020303820110c389e4e2820118a371e502020111c32c8f03020115c3248f130202146279e5130622142061e5130009c19530040003),
(0x558031588e044640f030c3990eeaa20000000,0xaad5ab0532fd01170292385e5034f301a2b060b4a0aa069b525291734658a3609150d444420e88c3112130540002018040e128ac2011cc3796322020112271c8cf2820298e27125118e21bca0945660862214c061e4808402486143d26382011cc479632184008e27248c578801482543923308008a462a0ee1840190e141a4f2800b82c9bbec78318647500007),
(0x5d0031588e044640f030c3981eea2a0000000,0x556af582997d169c703c6052470bca06c068c9982d25034e52917346524b473c26348109150d4841d1186224783ac0004070080c0c128ac612984081e512020112233c8cf282011ca379a5120622c4e063e440840248a144526182010cc479e322880148254392730623bca09456408622902061e5130403906141a4f2800c42afb935d43180005),
(0x8113033408d844e417028c31926cbc80000000,0x55eb05331cfc028b703c6268d932c182d250309a6a1592cdaac584cac5866630dca8381c911083a231ec080a0101818160f8a056253841020db2794c188e4315619440188a69440c09d428408389d26988080464146e39240809238d10788c080864146e38a4080a46a0cf13a4002f08c21af43c0004),
(0x8191033408d844e417028c31926cb4a0000000,0x157ac14cc73d9f22dc0f189b85e50392a353caf932c182d250309a690592cdaaf749315cf1a078d9f2372a0e0f23922161083a231686a04050000c0c070583e28158946131ca28125100201920713ca690203c0836c9e53061308e089650208238ca059a4808a03c822419a4190411d8b2bc0990a00c8e2721a620e00c0836c9e53000ec25b043c0003),
(0xc58031588e044640f030c1190eeaea0000000,0xa955aae592fcfc229c78c09c2f246b4560d282b09a6f55935188e67bb15cf2b07948d4ea1c96074462d084fa331fcb0000404008140e128ac20298e271251182010e27248c57a20089a82a4ee784100e27248c57862214e66064b004008e27248c57a206be48088ee48623902059a4f28829016341d2c3000c82478191d403),
(0xcc4031588e044640f030c19816eaea0000000,0x151aad5cae5fae04538f181385e50346abda3046949d1ed35935252e67bad1cf09078d870561d118b421191f448643b3680004040080c0a110ac20194e289a4f20203c8646c5e6282021a25148e3702019ca479a511061115e7240c0908228ce66064a0220091a81a4af708101a25148e37020111e32c4c79080909c1419312a4078a283906d4880089c51c8f130a131c8080e4e114292c8c324e542422018833cea4800cc3c7801),
(0xc1500307084644641b024c399b8f8a80000000,0x1469f56b594cbe0145ab5c0f146b05a50547b91a8f648b55ce2c291ddae2e420e88c2a0101020214c251dc8182011a232490728203c4c269644186221ca07c6460820214c271e48182021ca2945a61820208e3446462800841c6d01),
(0x5610354888645840cc33027938ab8a0000000,0x29f55ab55ca65f9fa2d9f1392a353ce282499c6f482b0920c36a41e30a2628d8ccf91b9e0b06c420c0903d390d4080805018180e128ac6221ca079a3208a00c0435498639e2248e343525884119cc08964e204030ca471e4808a00c08354986388219627048c178a00c0c36494438a43c8407a16330403106141e4e2800c02856ac5d77580005),
(0x5c10354888645840cc33027878ab2a0000000,0xaad5eb0532fcfe90cf89b424a8d4f38a4ce37a4151ec29430da8a2492d2131a07a05aef91b9e106583621060481ea200808070080c0a128ac62214e079a320862201e50c8d139e220d323b4a88841198a471e51006120245140d13883101e50c8d13882199e50c81138e034823441422840192460a0ae38a43bc229456018403106141e4e2800c82c567551a75c0005),
(0x21c1031588e044640f030c3991eea2a0000000,0x556b05f30a71e30270bca068d603464cc16923d64d448ace329262c686c77408dcd4791c911083a7ec3842241aba9d604040000c0c070a040384c4796481861380c57925010a1300e3712501080304e2716481841194e089a4f2062290e660632004119ca479a5100623c8247c5602883288e66063200812986271e510182891691a0af9080148c14392728e604823441a22840192470a0af308028a460a06e38403906141a4f2800c441836080003),
(0x9910354888645840cc33027178ab2a0000000,0x155ab560a65f9fab57ccf78c4d5cd046b89e72671bd20aa061ca6549273c68ee370a8b8d81b18120423c1f800080c01018442b188a7305e4944010064918282b8e188277188d2824080d2195d0508e18824898123b8a308920050e49c6208a091c680bcc2080341c2f29a430032111c850ce100c418507938a002d0a159d5c01d6cadd74640008),
(0xc610354888645840cc33007138abab0000000,0x152aad5cb25f9fd6c22be67bc5a1254f389c6f482b0a510773315cf2b1b1dc5c6a3d210365a370f0fa4c32428080806018140e128ade2244e343525904119cc08964e206201dc6234a19041190c089e4e288219627048c17a226be48190ee48a00c0c36494438a03906159a501242311a803cae4800bc26b175dd6cac0005),
(0xc910354888645840cc33027058abab0000000,0x151aad5aae572f986b81167bc55cd092a35c4f371bd20a8f58b0d44e65a39cee2e2b1e4306c0d8c0b43c250f4c03502020180001018442b188a7305e4944010464898083b8a188277188d2824080b221a0a60ce0808539983928418824898123b8a30a44705004c46908c46a0af3c52080c418947938a908c46a00f3b92200b218987584c00310b159d5c01d6cad1906),
(0x2158170081e449c14c2b0361e0ea8f0000000,0x9d55cc73d4e2b57ccf572fda1254f2bde6e37a49d1ea069bda52917bb9e132b29198ee122a0545d2e0c0bc365a1a8080c08050301c253844391411810c10061315478488188e5081a69408080e418966940a1006139146848a188aa381d06982290c7185e292000804331147848a080923899059860030091eea86400104)]

private def rows18_51 : Rows := [
(0x21c8170081e449c14c2b0361e0e38f0000000,0x9d55cc73d008155abe67a791ea069a41ed2948bddcf0929198ee412a054712e0c160365a150080c08050301c25104603154784880806231147848a1046039146848a080f02896a8906188e5081a6940808092389905986721ec6c8ca89520028078cfa802),
(0x2458170081e449c14c2b0361e0ba8f0000000,0x2755731cf538ad67ab97ed092a795ef371bd24e8f69ca1209151316132b291dc24780a8e25c181786c603501020140c0808a389905986188e5081a69408080e418966940a10061399458488188aa381d06982100613154784880804331147848a80022628e91ae4002a08160012d10604),
(0x50b0315884644641b024c399a8eae00000000,0x155ac17cc29c70231c31446b01a28e60b4a0b1647bd650b294b55ef08628b06c401b90c88841d1189860020181000050403e22208c538e2193c02040e39512688c2002e39512688c788864c86c3a2208086189c7920a3086f29251604e3886f29251584c0808e39512688c08085189c7920c1844f29890400e08047410ad30e420028389d269464002453469149c002d0d07d6902),
(0x5290315884644641b024c399a8eac20000000,0xaad5eb05f30a71c0ae70c951ac09323960c1694162ca0724a120d48c355ef0862900cc121b8b88644420e88c7b26181b00403020000e128ac81308a089e4e188128a460446e39e2219321b0e888c110e27040a490e21bc249456530802846271e48306201a442bc2838a30482644142388018645138e83062019050b0e49080288c141e4e1800c82c1fc9811c900005),
(0x5a10315884644641b024c398b8ea4a0000000,0x155abd60a65f9fb815ce192a353cc068c9982d247b91eb2848461aaf7842498b098d0d82437418e5083a231ecc0881ac64080807000040606094502b184c239624940020409309b171c6700814b4aa3224204c5189c79440188ef09251594c2081208d11494c20041914ee1a0c08092189c7694c200a73050393840035096fc2e44b2504),
(0xc0b0315884644641b024c381a8eaea0000000,0xa955aae592fcfc228b702fdc2f246c9960d282a81eb065935252d57bc218ae795948866a0c0bd083a371ec42323f0fc0004040080c0a184e51020692c8788864c46c3a24208c538e2193c01844591c1022cc188e4081e692ca080f22156e688c70244534a93050900826a0cb3b9220242705064b4a184e031564940408092389cb694600300bc98640441f3b00006),
(0xc0e0315884644641b024c389a0eaea0000000,0x151aad60ae5fae04538ad704917ef246b4560d282a3dc8f55935252d584315cf2b078d8a438218bd083a231ecbc7d908f4547600010100203028442b184a61020792882002e39511688c30ce2285e49400080a6189c79288080a3311479384200a2898321b8e20242715014c4c200f10964e688c08044514ce38e408092289aa71c600350a191697301104),
(0xc290315884644641b024c291a8eaea0000000,0x2a556abd60b25f9f84538e0573864a8d932c1a50547b91eb0661b51ecf784315cf2b079485c430c0e4744637084e2603f0fd1400020200406050384a2b788864c46c3a24204c72822393843044389c102924188e53116193c0188e4281e692c270244534a93050900826a0cb3b9220242705054b4c20242705064b4a080837144a39a428c1209970508e188065942c21e4900826a0ab1b9200360d07c11c900004),
(0x21581d0081e449c14c2b0361e0ea2f0000000,0x9d55cc73d4e2b57ccf573413caf71bd24e8f50309caf683ca65492291dc24540a8e25c181786c6035000080c08050301c25184a61022794080806239146848a08043395468488188a6081c794081006129147848c0804329147848c188b0301aa71c2188b0381ca69820804339146848a0804331207548a080922897061c65a1ed624ea8924002c0c006e702),
(0x21c81d0081e449c14c2b0361e0e32f0000000,0x4eaae659ed000205a2af99e9e50309a6f683ca52292629488254170e030580d968e02a01018100a06038202986289e5020a100ce6848512020188e451a12282011203348ea2841180a451e1230622982071e50206229c2069a502020248a25c1871862829cd04825480094240001),
(0x21c1035488e044640f030c3991eab2a0000000,0x53eab572997ebd4745c0a26e17940e4a8d603464cc16923d62d359289669262c681e36850de166a3cc7488841d3f46221123ac080800018180e0e094502b0804391c90315e0804391cb0311e080a438dc694041840579c9230a0104643822693ca100e3311e5920210467291e69440188f2091f1580a204a6189c79440200227186839644a24d2196e789418827291f2044c1802579c9230a0200a2918281b8e00370e16f1cabc0004)]

end OMA.Extension1182F

open OMA.Extension1182F

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · refine transfer (k := 18) (by decide) (parents rows18_0 ++ (parents rows18_1 ++ (parents rows18_2 ++ (parents rows18_3 ++ (parents rows18_4 ++ (parents rows18_5 ++ (parents rows18_6 ++ (parents rows18_7 ++ (parents rows18_8 ++ (parents rows18_9 ++ (parents rows18_10 ++ (parents rows18_11 ++ (parents rows18_12 ++ (parents rows18_13 ++ (parents rows18_14 ++ (parents rows18_15 ++ (parents rows18_16 ++ (parents rows18_17 ++ (parents rows18_18 ++ (parents rows18_19 ++ (parents rows18_20 ++ (parents rows18_21 ++ (parents rows18_22 ++ (parents rows18_23 ++ (parents rows18_24 ++ (parents rows18_25 ++ (parents rows18_26 ++ (parents rows18_27 ++ (parents rows18_28 ++ (parents rows18_29 ++ (parents rows18_30 ++ (parents rows18_31 ++ (parents rows18_32 ++ (parents rows18_33 ++ (parents rows18_34 ++ (parents rows18_35 ++ (parents rows18_36 ++ (parents rows18_37 ++ (parents rows18_38 ++ (parents rows18_39 ++ (parents rows18_40 ++ (parents rows18_41 ++ (parents rows18_42 ++ (parents rows18_43 ++ (parents rows18_44 ++ (parents rows18_45 ++ (parents rows18_46 ++ (parents rows18_47 ++ (parents rows18_48 ++ (parents rows18_49 ++ (parents rows18_50 ++ (parents rows18_51)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) ?_
    exact st_append (verify (by decide) (by decide) rows18_0 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_1 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_2 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_3 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_4 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_5 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_6 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_7 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_8 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_9 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_10 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_11 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_12 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_13 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_14 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_15 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_16 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_17 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_18 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_19 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_20 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_21 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_22 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_23 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_24 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_25 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_26 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_27 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_28 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_29 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_30 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_31 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_32 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_33 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_34 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_35 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_36 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_37 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_38 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_39 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_40 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_41 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_42 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_43 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_44 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_45 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_46 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_47 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_48 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_49 (by decide +kernel)) (
      st_append (verify (by decide) (by decide) rows18_50 (by decide +kernel)) (
      (verify (by decide) (by decide) rows18_51 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact absurd ht List.not_mem_nil
